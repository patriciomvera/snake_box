import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s17372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157559254988521498) (lf 57349) (lf 57349)) (node (lf 11879702673) (lf 9002749782979330211866) (lf 11879702673) (lf 11879702673)) (lf 14832738461) (lf 3219847)) (node (node (lf 95118293082253) (lf 74774038626312) (lf 95118293082253) (lf 95118293082253)) (node (lf 11584834534455804051482) (lf 945846089083928612) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 140753663295664) (lf 8855274910680699322396)) (node (node (lf 30238650343447) (lf 801717706868277260) (lf 30238650343447) (lf 30238650343447)) (node (lf 1468220762355195910) (lf 945864780781600838) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 140754602934462) (lf 9298086853637220974644)) (node (node (lf 3557072901) (lf 1098956382189502478) (lf 3557072901) (lf 3557072901)) (lf 14564368595) (lf 3326259) (lf 88519813021704))) (node (node (node (lf 4764803079) (lf 1157560355305472038) (lf 4764803079) (lf 4764803079)) (node (lf 102266796662930) (lf 9076599809669085937690) (lf 102266796662930) (lf 102266796662930)) (lf 17114587295) (lf 6862891436130552741904)) (node (node (lf 96216999387271) (lf 747672312316477448) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685107381) (lf 9002812839971183280166) (lf 12685107381) (lf 12685107381)) (lf 1135043461982617780) (lf 8043564129339985739806)) (node (node (lf 50031738724379) (lf 738668406630432782) (lf 50031738724379) (lf 50031738724379)) (node (lf 1777865) (lf 134148204101706) (lf 1777865) (lf 1777865)) (lf 3285391) (lf 9371864826031473524794)) (node (node (lf 100067236438150) (lf 945846087204503574) (lf 100067236438150) (lf 100067236438150)) (lf 65426780905495) (lf 3260743) (lf 945844441829752844))) (node (node (node (lf 40134925950981) (lf 141301337702474) (lf 40134925950981) (lf 40134925950981)) (node (lf 1499191) (lf 1107970178648211482) (lf 1499191) (lf 1499191)) (lf 1777825) (lf 5829873772398985314328)) (node (node (lf 114908697043081) (lf 9002956938666584981512) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819325087) (lf 91266847965222) (lf 12819325087) (lf 12819325087)) (lf 113643749955258445950812216) (lf 9371864810638310735902)) (node (node (lf 12684861581) (lf 738668411462385678) (lf 12684861581) (lf 12684861581)) (node (lf 61028197556239) (lf 8188182636) (lf 61028197556239) (lf 61028197556239)) (lf 3244303) (lf 8043708269816829296716)) (node (node (lf 6789194545579406164104) (lf 97863783038998) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564384969) (lf 3391829) (lf 88520216494094))) (node (node (node (lf 900812294115631238) (lf 135250735743094) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3825655833) (lf 9076599815166644076580) (lf 3825655833) (lf 3825655833)) (lf 8389533805) (lf 7379409283991684235292)) (node (node (lf 14161436819) (lf 76973061881868) (lf 14161436819) (lf 14161436819)) (node (lf 1548449) (lf 97864722759730) (lf 1548449) (lf 1548449)) (lf 68727329366109) (lf 8043618180232095678508)) (node (node (lf 855771900802187406) (lf 891790798793261070) (lf 855771900802187406) (lf 855771900802187406)) (lf 16174948557) (lf 3440925) (lf 9372081009808703979598)) (node (node (lf 61026049777679) (lf 7382859798) (lf 61026049777679) (lf 61026049777679)) (lf 999920078253867162) (lf 3441009) (lf 17247862806)))) (node (node (node (node (lf 155655) (lf 1157533966891794468) (lf 155655) (lf 155655)) (node (lf 16174686381) (lf 7305658335394219212826) (lf 16174686381) (lf 16174686381)) (lf 6376087583) (lf 3342715)) (node (node (lf 112160656195725) (lf 693629114372014088) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685107355) (lf 90167336337444) (lf 12685107355) (lf 12685107355)) (lf 68727597867061) (lf 8043681221830785957916)) (node (node (lf 84023517438318590189256710) (lf 76973062307852) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 118210990497927) (lf 1098987168515063878) (lf 118210990497927) (lf 118210990497927)) (lf 1056889) (lf 7896134305132256542774)) (node (node (lf 12081004709) (lf 1098956382592204814) (lf 12081004709) (lf 12081004709)) (lf 16443416787) (lf 3359035) (lf 801729253485199368))) (node (node (node (lf 2617434119) (lf 141299190431794) (lf 2617434119) (lf 2617434119)) (node (lf 64324987412517) (lf 891797395863027738) (lf 64324987412517) (lf 64324987412517)) (lf 729121) (lf 8043492064049366286352)) (node (node (lf 927837190414786694) (lf 801715507845021704) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16980091061) (lf 9076689888258703278118) (lf 16980091061) (lf 16980091061)) (lf 66528440148023) (lf 7379535385880762466334)) (node (node (lf 50031738707979) (lf 78072707727374) (lf 50031738707979) (lf 50031738707979)) (node (lf 1486230763086635018) (lf 8188182602) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 3350935) (lf 9371873833230728282170)) (node (node (lf 97318121824421) (lf 1107975676205760534) (lf 97318121824421) (lf 97318121824421)) (lf 9076798002144061571270) (lf 3195211) (lf 88520215674894))) (node (node (node (lf 79790579942186610048679940) (lf 17247977546) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 65424633159703) (lf 6567788577942053109796) (lf 65424633159703) (lf 65424633159703)) (lf 958573) (lf 6862900447727854010392)) (node (node (lf 1204243) (lf 74774978854920) (lf 1204243) (lf 1204243)) (node (lf 12819226783) (lf 1098969576329035814) (lf 12819226783) (lf 12819226783)) (lf 16712130777) (lf 8043744273325080887326)) (node (node (lf 34636696870935) (lf 747675608435441678) (lf 34636696870935) (lf 34636696870935)) (lf 114363102445710) (lf 3490065) (lf 9372081008709192351820)) (node (node (lf 12483674284) (lf 945864778902454294) (lf 12483674284) (lf 12483674284)) (lf 14564270233) (lf 3408225) (lf 90170758299670))) (node (node (node (lf 1812045835) (lf 6567680476157833232392) (lf 1812045835) (lf 1812045835)) (node (lf 3825541145) (lf 891802893421166628) (lf 3825541145) (lf 3825541145)) (lf 8389501005) (lf 8043492070646436053020)) (node (node (lf 12147990675) (lf 9002704739286475030540) (lf 12147990675) (lf 12147990675)) (node (lf 2105529) (lf 945853786470629426) (lf 2105529) (lf 2105529)) (lf 114852675792889672121417788) (lf 9372026947921477763116)) (node (node (lf 1318945) (lf 78072708153358) (lf 1318945) (lf 1318945)) (lf 1728595) (lf 3522847) (lf 9372026971011221946454)) (node (node (lf 11745419407) (lf 134148204118038) (lf 11745419407) (lf 11745419407)) (lf 8389369947) (lf 3539313) (lf 141303619682326)))) (node (node (node (node (lf 1196166) (lf 141298250907684) (lf 1196166) (lf 1196166)) (node (lf 32439284441139) (lf 747682207921127450) (lf 32439284441139) (lf 32439284441139)) (lf 14967070927) (lf 3506557)) (node (node (lf 25840603766799) (lf 7305649318299359805448) (lf 25840603766799) (lf 25840603766799)) (node (lf 855787295844221082) (lf 90168141660196) (lf 855787295844221082) (lf 855787295844221082)) (lf 7852433461) (lf 9150566931048665137180)) (node (node (lf 31337759301641) (lf 9076743917160580661260) (lf 31337759301641) (lf 31337759301641)) (node (lf 117661167575174) (lf 108859839332422) (lf 117661167575174) (lf 117661167575174)) (lf 2105593) (lf 9371900852629469298742)) (node (node (lf 1324087980348203014) (lf 801725399422943254) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1810645) (lf 3408193) (lf 1157559253780561928))) (node (node (node (lf 11208302727) (lf 141300532330566) (lf 11208302727) (lf 11208302727)) (node (lf 12148170917) (lf 84669777920026) (lf 12148170917) (lf 12148170917)) (lf 1827025) (lf 9371765723749927010320)) (node (node (lf 9346855575561) (lf 9002902895471056437256) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341815) (lf 1098969576328740902) (lf 4228341815) (lf 4228341815)) (lf 140204444672183) (lf 7896044219945569435678)) (node (node (lf 981871590655615122) (lf 693632412906897422) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 59928551710733) (lf 1108000964973789266) (lf 59928551710733) (lf 59928551710733)) (lf 3514795) (lf 9371909862027747311674)) (node (node (lf 11879653543) (lf 91264431472662) (lf 11879653543) (lf 11879653543)) (lf 1108007568621101254) (lf 3342667) (lf 891801246435426318))) (node (node (node (lf 84122371432583) (lf 115459526443090) (lf 84122371432583) (lf 84122371432583)) (node (lf 135801968418983) (lf 747687705345048612) (lf 135801968418983) (lf 135801968418983)) (lf 16712081577) (lf 8043618169236979400728)) (node (node (lf 3422773267) (lf 1107960283312078856) (lf 3422773267) (lf 3422773267)) (node (lf 499761) (lf 891810590002561074) (lf 499761) (lf 499761)) (lf 69827377979451) (lf 9371927861033094037534)) (node (node (lf 34636696838159) (lf 9076545759876487626766) (lf 34636696838159) (lf 34636696838159)) (lf 5436465169) (lf 3408153) (lf 9298122896727891165262)) (node (node (lf 12684992677) (lf 7248363542) (lf 12684992677) (lf 12684992677)) (lf 67626341195851) (lf 3514795) (lf 141299189956630))) (node (node (node (lf 5033385995) (lf 639585921259388936) (lf 5033385995) (lf 5033385995)) (node (lf 12416639145) (lf 891802894360690724) (lf 12416639145) (lf 12416639145)) (lf 62129856700463) (lf 9371657643955939688476)) (node (node (lf 14295474329) (lf 738667312890281996) (lf 14295474329) (lf 14295474329)) (node (lf 9445588753034933305504) (lf 1098976173398802482) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1153060609204125884) (lf 7896134300734210031662)) (node (node (lf 270353) (lf 945833994321805326) (lf 270353) (lf 270353)) (lf 1522266157846519826) (lf 3309863) (lf 9372081028500401651824)) (node (node (lf 3288719401) (lf 134148606820374) (lf 3288719401) (lf 3288719401)) (lf 8389369933) (lf 3309943) (lf 738678859909857306)))) (node (node (node (node (lf 1105927) (lf 1157540564095877158) (lf 1105927) (lf 1105927)) (node (lf 102816619602099) (lf 801725401033752602) (lf 102816619602099) (lf 102816619602099)) (lf 17114587351) (lf 3506559)) (node (node (lf 43433863667727) (lf 6567788562548890320904) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074909) (lf 801731998103519270) (lf 4094074909) (lf 4094074909)) (lf 138555110105300) (lf 6862945487022662680606)) (node (node (lf 972878685320454280) (lf 76974002110476) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 13490512009) (lf 1098993765584617546) (lf 13490512009) (lf 13490512009)) (lf 3219847) (lf 9372026953419035902006)) (node (node (lf 100617059360903) (lf 747687700647411734) (lf 100617059360903) (lf 100617059360903)) (lf 52232641470535) (lf 3522881) (lf 738678858970333196))) (node (node (node (lf 13356032135) (lf 1157559257941311558) (lf 13356032135) (lf 13356032135)) (node (lf 16443187381) (lf 9002956948562189631514) (lf 16443187381) (lf 16443187381)) (lf 2105565) (lf 8043708236831480463376)) (node (node (lf 82209907429036952849072136) (lf 74774173270024) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228243487) (lf 945847188595556390) (lf 4228243487) (lf 4228243487)) (lf 1144050661371592886) (lf 9297996769550045495326)) (node (node (lf 1286173) (lf 6125057700878335901710) (lf 1286173) (lf 1286173)) (node (lf 120960239378572) (lf 115456909099090) (lf 120960239378572) (lf 120960239378572)) (lf 3211529) (lf 9371927876426256826426)) (node (node (lf 11879653541) (lf 1098969576328445974) (lf 11879653541) (lf 11879653541)) (lf 5973385241) (lf 3227987) (lf 945844441963970574))) (node (node (node (lf 110511187370119) (lf 10805526636) (lf 110511187370119) (lf 110511187370119)) (node (lf 1107989974287311026) (lf 7305712384087305895972) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 16644964520) (lf 6346391615862070296604)) (node (node (lf 1466515) (lf 9002650696090946486284) (lf 1466515) (lf 1466515)) (node (lf 1564849) (lf 97863783235634) (lf 1564849) (lf 1564849)) (lf 1702428837122097210) (lf 9371765736944066543656)) (node (node (lf 86441664369572614550765582) (lf 801718806245687310) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14027448525) (lf 3522841) (lf 9298140911126400680014)) (node (node (lf 103915460010125) (lf 115455969345558) (lf 103915460010125) (lf 103915460010125)) (lf 67626072629275) (lf 3285391) (lf 17247584278))) (node (node (node (lf 42333143965709) (lf 738665108095549448) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622837) (lf 1098968476817113124) (lf 16711622837) (lf 16711622837)) (lf 1648386740299874350) (lf 7896026204447548293148)) (node (node (lf 116558702772370) (lf 9002758782482003574796) (lf 116558702772370) (lf 116558702772370)) (node (lf 1736908) (lf 108858899513414) (lf 1736908) (lf 1736908)) (lf 69827243663423) (lf 9372080992216517935150)) (node (node (lf 1319057) (lf 78072708431886) (lf 1319057) (lf 1319057)) (lf 119861130453138) (lf 3506473) (lf 725156514947497992)) (node (node (lf 3288670225) (lf 738675006250450970) (lf 3288670225) (lf 3288670225)) (lf 16980353243) (lf 3506553) (lf 1157540563290570778))))) (node (node (node (node (node (lf 90117) (lf 88521021800474) (lf 90117) (lf 90117)) (node (lf 16174686383) (lf 9076536759274302636058) (lf 16174686383) (lf 16174686383)) (lf 16980353181) (lf 3244411)) (node (node (lf 112711552868493) (lf 74774172844040) (lf 112711552868493) (lf 112711552868493)) (node (lf 11585104751533025091634) (lf 9002956954059747770404) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 2007157) (lf 9150422815860589019164)) (node (node (lf 47830836387863) (lf 801717707673583628) (lf 47830836387863) (lf 47830836387863)) (node (lf 1468220762757849094) (lf 9002956972751445442630) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 2105473) (lf 9372026952319524274228)) (node (node (lf 99517413531813) (lf 1107963581578461198) (lf 99517413531813) (lf 99517413531813)) (lf 14832804051) (lf 3391797) (lf 141296371154952))) (node (node (node (lf 1543626759) (lf 141298385240102) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 801725404254978074) (lf 1482805) (lf 1482805)) (lf 778329) (lf 8043483056850111528976)) (node (node (lf 113809185431687) (lf 9002758780282980319240) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685107373) (lf 7748524314949199642662) (lf 12685107373) (lf 12685107373)) (lf 2023543) (lf 6862999530218191224862)) (node (node (lf 32437673615371) (lf 747675606019391502) (lf 32437673615371) (lf 32437673615371)) (node (lf 1646729) (lf 135247849947210) (lf 1646729) (lf 1646729)) (lf 3293443) (lf 7896134307331279798330)) (node (node (lf 1384489) (lf 90167201529878) (lf 1384489) (lf 1384489)) (lf 135804653068499) (lf 3293511) (lf 1157540562351046668))) (node (node (node (lf 22541666230281) (lf 17247879242) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239992635415) (lf 84670583504922) (lf 30239992635415) (lf 30239992635415)) (lf 2105553) (lf 6862891440528599253016)) (node (node (lf 7674638256168252850316) (lf 9076743914961557405704) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292335) (lf 1098969576329019430) (lf 12819292335) (lf 12819292335)) (lf 13872528070710259286072) (lf 8043708244528061857822)) (node (node (lf 8117414157133615939724) (lf 738668411596603406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 61028197523471) (lf 134148606820460) (lf 61028197523471) (lf 61028197523471)) (lf 3408145) (lf 9371900864724097204300)) (node (node (lf 12550791341) (lf 97863917256726) (lf 12550791341) (lf 12550791341)) (lf 16711885015) (lf 3424597) (lf 141296774627342))) (node (node (node (lf 900812294652502150) (lf 141303753949302) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3825639465) (lf 801730901813116964) (lf 3825639465) (lf 3825639465)) (lf 68727060930637) (lf 7526983236581629083676)) (node (node (lf 10537345171) (lf 1098955282677153804) (lf 10537345171) (lf 10537345171)) (node (lf 2105533) (lf 945853785531105330) (lf 2105533) (lf 2105533)) (lf 68727329366077) (lf 7600977387255553949740)) (node (node (lf 999903581619609754) (lf 9002902898769591320590) (lf 999903581619609754) (lf 999903581619609754)) (lf 14027432081) (lf 3490077) (lf 9372026969911710318676)) (node (node (lf 11879702695) (lf 134148204101654) (lf 11879702695) (lf 11879702695)) (lf 122060556427418) (lf 3457393) (lf 10805428246)))) (node (node (node (node (lf 155659) (lf 945846087204503585) (lf 155659) (lf 155659)) (node (lf 11879653521) (lf 747682205505208346) (lf 11879653521) (lf 11879653521)) (lf 8523604055) (lf 3391869)) (node (node (lf 112161730035853) (lf 693629116653715464) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819325107) (lf 90168141643812) (lf 12819325107) (lf 12819325107)) (lf 8389566549) (lf 7600977378459460927516)) (node (node (lf 84023517546404981246148614) (lf 1098955282677579788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 118211393151111) (lf 1107994367904022598) (lf 118211393151111) (lf 118211393151111)) (lf 1056881) (lf 8855364996966898057270)) (node (node (lf 1368103) (lf 1107963581846962190) (lf 1368103) (lf 1368103)) (lf 16443449557) (lf 3506491) (lf 891801246032773128))) (node (node (node (lf 4764917767) (lf 141299190448178) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950966136882) (lf 891797396802551834) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 106390194915959185433296928) (lf 7600842263873569800208)) (node (node (lf 927837191354318991) (lf 7748524298456525225992) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12684992669) (lf 945847186716442662) (lf 12684992669) (lf 12684992669)) (lf 69826975031351) (lf 7527109338470707314718)) (node (node (lf 85232590957988797898440714) (lf 1098956382188781582) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1486237360156401674) (lf 134148606820426) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 3416479) (lf 8043735281518988918842)) (node (node (lf 101716168335525) (lf 90168141053974) (lf 101716168335525) (lf 101716168335525)) (lf 999917878962176198) (lf 3244363) (lf 141296773808142))) (node (node (node (lf 79791760533807327459983364) (lf 141301337931858) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 93696104730989123407757334) (lf 7305658340891777351716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 892965) (lf 8043492068447412797464)) (node (node (lf 1812127763) (lf 1098953083654619144) (lf 1812127763) (lf 1812127763)) (node (lf 17114325167) (lf 9076897053841562697766) (lf 17114325167) (lf 17114325167)) (lf 16712130745) (lf 8855419026968287068190)) (node (node (lf 52228882915351) (lf 7748380186566983991310) (lf 52228882915351) (lf 52228882915351)) (lf 122059751022734) (lf 3211543) (lf 8043744299713359953998)) (node (node (lf 1417261) (lf 108858899480598) (lf 1417261) (lf 1417261)) (lf 16711884953) (lf 3440993) (lf 141298250317846))) (node (node (node (lf 5033271307) (lf 639585918843469832) (lf 5033271307) (lf 5033271307)) (node (lf 8120639529) (lf 891802893555384356) (lf 8120639529) (lf 8120639529)) (lf 68726792233005) (lf 8855148809891132719132)) (node (node (lf 14295474323) (lf 6125057699778824273932) (lf 14295474323) (lf 14295474323)) (node (lf 1450145) (lf 97863917731890) (lf 1450145) (lf 1450145)) (lf 114852675792886373586534460) (lf 9372080991117006307372)) (node (node (lf 270367) (lf 1098956382189207566) (lf 270367) (lf 270367)) (lf 50033618231379) (lf 3211559) (lf 9372081014206750490710)) (node (node (lf 12819226767) (lf 135247849963542) (lf 12819226767) (lf 12819226767)) (lf 6241869853) (lf 3211639) (lf 135250735710230)))) (node (node (node (node (lf 872488965) (lf 141298250924068) (lf 872488965) (lf 872488965)) (node (lf 1378131176279400466) (lf 9002758790178584969242) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 17114587355) (lf 3539325)) (node (node (lf 43432789811215) (lf 738665110645800968) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124085) (lf 1098968477220110372) (lf 4094124085) (lf 4094124085)) (lf 139104933028053) (lf 9298140883638609985564)) (node (node (lf 10330573028833030774806) (lf 945832895749701644) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 117661570228358) (lf 1098987168917782598) (lf 117661570228358) (lf 117661570228358)) (lf 2105585) (lf 8043744286519220420662)) (node (node (lf 100617059377319) (lf 84667361607702) (lf 100617059377319) (lf 100617059377319)) (lf 2007253) (lf 3440961) (lf 88519813840904))) (node (node (node (lf 13355786375) (lf 1157540566243360838) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573477) (lf 1098962979258974234) (lf 134702322573477) (lf 134702322573477)) (lf 2105567) (lf 8043618164838932889616)) (node (node (lf 82208726765350394861289480) (lf 9076689871766028861448) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341791) (lf 1107976775717699622) (lf 4228341791) (lf 4228341791)) (lf 136905775308983) (lf 8043618172535514284062)) (node (node (lf 981886983952629915) (lf 693632415188598798) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12249124504285802504204) (lf 115456909082706) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 3547567) (lf 8855419042361449857082)) (node (node (lf 12416524455) (lf 945847186716147734) (lf 12416524455) (lf 12416524455)) (lf 1108007568553951430) (lf 3391821) (lf 1157533965415399438))) (node (node (node (lf 92918464454791) (lf 141301338030162) (lf 92918464454791) (lf 92918464454791)) (node (lf 135802505322663) (lf 747687705479266340) (lf 135802505322663) (lf 135802505322663)) (lf 16174882985) (lf 9371864807339775852568)) (node (node (lf 5570256915) (lf 5682236762817187397644) (lf 5570256915) (lf 5570256915)) (node (lf 96718788214909369626001440) (lf 891810590136778802) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727731871803) (lf 9372026940224896368670)) (node (node (lf 52228882882575) (lf 7305712371992677990414) (lf 52228882882575) (lf 52228882882575)) (lf 7583965261) (lf 3424537) (lf 9371909873022863589454)) (node (node (lf 11611185293) (lf 7382581270) (lf 11611185293) (lf 11611185293)) (lf 67626072694859) (lf 3539297) (lf 108862456250390))) (node (node (node (lf 1155085) (lf 9002650693891923230728) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 945846087204814884) (lf 16711622839) (lf 16711622839)) (lf 69826438094895) (lf 6862945485923151052828)) (node (node (lf 14295670937) (lf 7305658327697637818380) (lf 14295670937) (lf 14295670937)) (node (lf 14295867593) (lf 97864723054642) (lf 14295867593) (lf 14295867593)) (lf 2089087) (lf 8043708253324154880046)) (node (node (lf 1319071) (lf 945833994456023054) (lf 1319071) (lf 1319071)) (lf 118211795902611) (lf 3326247) (lf 9372081032898448162936)) (node (node (lf 3288719377) (lf 6125057707475405668378) (lf 3288719377) (lf 3288719377)) (lf 8389369885) (lf 3408249) (lf 88521021407258)))) (node (node (node (node (lf 1006706695) (lf 141298385125414) (lf 1006706695) (lf 1006706695)) (node (lf 102816485367955) (lf 801725403315453978) (lf 102816485367955) (lf 102816485367955)) (lf 14967038111) (lf 3539327)) (node (node (lf 81605370651179753903570950) (lf 7305658325498614562824) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8389107765) (lf 7748434242956652068902) (lf 8389107765) (lf 8389107765)) (lf 138555110105268) (lf 8043537107742221467678)) (node (node (lf 1269787) (lf 1098955282677874700) (lf 1269787) (lf 1269787)) (node (lf 14027399367) (lf 1108000964973576266) (lf 14027399367) (lf 14027399367)) (lf 3227907) (lf 9372062982216054931510)) (node (node (lf 100067236446375) (lf 801730896981164054) (lf 100067236446375) (lf 100067236446375)) (lf 65426781003847) (lf 3547567) (lf 747686058225090572))) (node (node (node (lf 891803995215036551) (lf 1157560357452955718) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12685058213) (lf 945840592331096090) (lf 12685058213) (lf 12685058213)) (lf 1810593) (lf 9371873810140984098832)) (node (node (lf 82209907429036952849055752) (lf 1098953083654324232) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341855) (lf 9002956955159259398182) (lf 8523341855) (lf 8523341855)) (lf 136356019486902) (lf 9371783745845017919518)) (node (node (lf 10478164998020239958042) (lf 7305649321597894688782) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1695823) (lf 1098993765987549266) (lf 1695823) (lf 1695823)) (lf 3178765) (lf 9372026955618059157562)) (node (node (lf 101716168319113) (lf 1107976775717404694) (lf 101716168319113) (lf 101716168319113)) (lf 5973286937) (lf 3277139) (lf 141296774512654))) (node (node (node (lf 110512261243017) (lf 141303619682414) (lf 110512261243017) (lf 110512261243017)) (node (lf 1107986675685277862) (lf 801730898591891492) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16107765928) (lf 6641539521041959993372)) (node (node (lf 1728659) (lf 738667307118805004) (lf 1728659) (lf 1728659)) (node (lf 1564833) (lf 97863917453362) (lf 1564833) (lf 1564833)) (lf 1702429936633724986) (lf 8043618178033072422952)) (node (node (lf 105014032031887) (lf 801718806379905038) (lf 105014032031887) (lf 105014032031887)) (lf 14027448521) (lf 3244315) (lf 9371927887421373104206)) (node (node (lf 846773498580074636) (lf 115456103563286) (lf 846773498580074636) (lf 846773498580074636)) (lf 122610245066907) (lf 3309935) (lf 115459526115350))) (node (node (node (lf 42334217707533) (lf 747672307484508168) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622809) (lf 1107975676206071844) (lf 16711622809) (lf 16711622809)) (lf 1974385) (lf 9371765730346996776988)) (node (node (lf 116560313385106) (lf 801717704452358156) (lf 116560313385106) (lf 116560313385106)) (node (lf 1630279) (lf 1098987168514785350) (lf 1630279) (lf 1630279)) (lf 69826975227999) (lf 9371765743541136310324)) (node (node (lf 1351717) (lf 1098956382189486094) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3195187) (lf 1157502079175065608)) (node (node (lf 7583703057) (lf 7748371185964799000602) (lf 7583703057) (lf 7583703057)) (lf 14832853149) (lf 3539321) (lf 88521021685786))))) (node (node (node (node (node (lf 155653) (lf 141297579933722) (lf 155653) (lf 155653)) (node (lf 11879686313) (lf 738675009471676442) (lf 11879686313) (lf 11879686313)) (lf 6376087639) (lf 3277179)) (node (node (lf 112711552966797) (lf 1098953083653898248) (lf 112711552966797) (lf 112711552966797)) (node (lf 11585104751533025091610) (lf 9076743930354720194596) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8389599349) (lf 9297996768450533867548)) (node (node (lf 47832447000599) (lf 891789699281633292) (lf 47832447000599) (lf 47832447000599)) (node (lf 118211393167559) (lf 945864781586907206) (lf 118211393167559) (lf 118211393167559)) (lf 1056895) (lf 8043618185729653817398)) (node (node (lf 11544101029) (lf 78073513754638) (lf 11544101029) (lf 11544101029)) (lf 16443416787) (lf 3424565) (lf 738678858701897736))) (node (node (node (lf 2617368583) (lf 1157533967831318578) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579237) (lf 891797393581326362) (lf 31339638579237) (lf 31339638579237)) (lf 761945) (lf 6862900443329807499280)) (node (node (lf 783713206245908614) (lf 9076545756577952743432) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685058221) (lf 891803992932794406) (lf 12685058221) (lf 12685058221)) (lf 69827109511255) (lf 8043591150937750011934)) (node (node (lf 50029859659787) (lf 891790796242731022) (lf 50029859659787) (lf 50029859659787)) (node (lf 50033081278475) (lf 8188166218) (lf 50033081278475) (lf 50033081278475)) (lf 3318163) (lf 8043708259921224646714)) (node (node (lf 22542605918217) (lf 90167335747606) (lf 22542605918217) (lf 22542605918217)) (lf 135804116164807) (lf 3342663) (lf 141296640294924))) (node (node (node (lf 40133852274697) (lf 141303753916490) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258023) (lf 1098962979259269146) (lf 65424633258023) (lf 65424633258023)) (lf 1712289) (lf 7895909108658213191704)) (node (node (lf 7674638256168252850312) (lf 74774173548552) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292319) (lf 1107976775717978150) (lf 12819292319) (lf 12819292319)) (lf 13872528070710125068344) (lf 9371873817837565493278)) (node (node (lf 1302559) (lf 9002749776382260445198) (lf 1302559) (lf 1302559)) (node (lf 122059751022790) (lf 134148606820462) (lf 122059751022790) (lf 122059751022790)) (lf 3440913) (lf 9372026965513663807564)) (node (node (lf 1532077) (lf 1098976173398310934) (lf 1532077) (lf 1532077)) (lf 14564368537) (lf 3318163) (lf 88521021014038))) (node (node (node (lf 900812294652559497) (lf 639585915353808904) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825639449) (lf 891802891139465252) (lf 3825639449) (lf 3825639449)) (lf 68727060930605) (lf 7822131141761518780444)) (node (node (lf 12147957907) (lf 76974001405964) (lf 12147957907) (lf 12147957907)) (node (lf 1515697) (lf 945853785665323058) (lf 1515697) (lf 1515697)) (lf 68727329235005) (lf 9371864818334892130348)) (node (node (lf 8191210140627843104910) (lf 945833992576909326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 16174948553) (lf 3359007) (lf 9298140915524447191126)) (node (node (lf 11879702671) (lf 135247849947158) (lf 11879702671) (lf 11879702671)) (lf 120960977617050) (lf 3482023) (lf 17247879190)))) (node (node (node (node (lf 1161938600137375748) (lf 945846092506480676) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16174686377) (lf 7748380193164053757978) (lf 16174686377) (lf 16174686377)) (lf 8523603999) (lf 3416479)) (node (node (lf 918828892453732493) (lf 693629117593239560) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325083) (lf 1098968476817408036) (lf 12819325083) (lf 12819325083)) (lf 8389566517) (lf 9371864809538799108124)) (node (node (lf 84023517546408279781031942) (lf 945832894810177548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117661570236615) (lf 108859839316038) (lf 117661570236615) (lf 117661570236615)) (lf 2105599) (lf 9150512902146787754038)) (node (node (lf 1324083581899038726) (lf 738675003700232214) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 1777877) (lf 3350935) (lf 945844441561317384))) (node (node (node (lf 4765048839) (lf 1157559256599134258) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950966136868) (lf 945840589646675994) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1827037) (lf 8043564121643404345360)) (node (node (lf 927837191354310790) (lf 891787500258377736) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16980091053) (lf 91266713468966) (lf 16980091053) (lf 16980091053)) (lf 1684415537855774774) (lf 7600896314765679738910)) (node (node (lf 85232590957989897410068490) (lf 1107963581577740302) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1486237360290619402) (lf 115456103776338) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3449251) (lf 8043744288718243676218)) (node (node (lf 92919941079177) (lf 801731996492808214) (lf 92919941079177) (lf 92919941079177)) (lf 1108007568621101266) (lf 3260747) (lf 725164211931660302))) (node (node (node (lf 79791760605864921497911300) (lf 1157559258746617938) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669491) (lf 747687703063347236) (lf 135802102669491) (lf 135802102669491)) (lf 958501) (lf 7600842268271616311320)) (node (node (lf 3422740499) (lf 74774978871304) (lf 3422740499) (lf 3422740499)) (node (lf 17114325151) (lf 1098969576731738150) (lf 17114325151) (lf 17114325151)) (lf 9445854497302812229816) (lf 9150566932148176764958)) (node (node (lf 34636696870927) (lf 747675610717143054) (lf 34636696870927) (lf 34636696870927)) (lf 999913480378695822) (lf 3277079) (lf 8855401038958056620110)) (node (node (lf 59926403915789) (lf 1098987168514752534) (lf 59926403915789) (lf 59926403915789)) (lf 1794139) (lf 3473761) (lf 91270269943830))) (node (node (node (lf 1812062219) (lf 7748272096877392019464) (lf 1812062219) (lf 1812062219)) (node (lf 8120639513) (lf 9002902910864219226148) (lf 8120639513) (lf 8120639513)) (lf 69826572574799) (lf 9150296715071022415900)) (node (node (lf 14295670931) (lf 7305649320498383061004) (lf 14295670931) (lf 14295670931)) (node (lf 2105521) (lf 1098976173398786098) (lf 2105521) (lf 2105521)) (lf 140754468896956) (lf 9371765740242601426990)) (node (node (lf 270365) (lf 1107963581578166286) (lf 270365) (lf 270365)) (lf 1522263958689046546) (lf 3227943) (lf 9372026973210245202010)) (node (node (lf 105015105872015) (lf 8188182550) (lf 105015105872015) (lf 105015105872015)) (lf 8389369941) (lf 3252619) (lf 141303753916438)))) (node (node (node (node (lf 2483101701) (lf 1157533967026012198) (lf 2483101701) (lf 2483101701)) (node (lf 1378133375302656018) (lf 9076545766473557393434) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 14967070879) (lf 3359103)) (node (node (lf 43433863553039) (lf 7748371176069194350600) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 1107975676474867748) (lf 4094124061) (lf 4094124061)) (lf 139104933028021) (lf 9371927859933582409756)) (node (node (lf 84628054252200188107210760) (lf 76973196804108) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1646665) (lf 115455969345610) (lf 1646665) (lf 1646665)) (lf 3162371) (lf 9298122883533751631926)) (node (node (lf 96218610196615) (lf 84669643309078) (lf 96218610196615) (lf 96218610196615)) (lf 1761367) (lf 3473729) (lf 725157614727577612))) (node (node (node (lf 11208351879) (lf 141300532609094) (lf 11208351879) (lf 11208351879)) (node (lf 16443154611) (lf 1107970178647932954) (lf 16443154611) (lf 16443154611)) (lf 1826977) (lf 7600977371862391160848)) (node (node (lf 82209907356971112272592904) (lf 945830694042025992) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8523341883) (lf 91267652993062) (lf 8523341883) (lf 8523341883)) (lf 139654621749462) (lf 8855274911780210950174)) (node (node (lf 981886983818403986) (lf 693632415322816526) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14027432077) (lf 1098993765584846930) (lf 14027432077) (lf 14027432077)) (lf 3383707) (lf 9150566947541339553850)) (node (node (lf 11342766217) (lf 91266713174038) (lf 11342766217) (lf 11342766217)) (lf 5973401625) (lf 3457357) (lf 88520216100878))) (node (node (node (lf 110510650499207) (lf 17247879276) (lf 110510650499207) (lf 110510650499207)) (node (lf 855785096552530086) (lf 9002758795676143108132) (lf 855785096552530086) (lf 855785096552530086)) (lf 16711753897) (lf 9372026936926361485336)) (node (node (lf 5570453523) (lf 639588117866725388) (lf 5570453523) (lf 5570453523)) (node (lf 1564861) (lf 9002902918560800620594) (lf 1564861) (lf 1564861)) (lf 69827243499579) (lf 9372080983420424912926)) (node (node (lf 86441664234464075638292494) (lf 801718803963985934) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 5436416017) (lf 3473689) (lf 8855419053356566134862)) (node (node (lf 12684992653) (lf 134148203823126) (lf 12684992653) (lf 12684992653)) (lf 50033349713947) (lf 3211631) (lf 141300532297750))) (node (node (node (lf 15944059559941) (lf 9076437670186895654920) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416622761) (lf 90167201841188) (lf 12416622761) (lf 12416622761)) (lf 1648386740367253550) (lf 8043537106642709839900)) (node (node (lf 14295670941) (lf 7748380185467472363532) (lf 14295670941) (lf 14295670941)) (node (lf 1671368) (lf 1098976173801504818) (lf 1671368) (lf 1671368)) (lf 69827243729007) (lf 9371909855430677545006)) (node (node (lf 1319069) (lf 9002956941965119864846) (lf 1319069) (lf 1319069)) (lf 117661972979858) (lf 3424553) (lf 17247862817)) (node (node (lf 3288702993) (lf 6567779565245240213530) (lf 3288702993) (lf 3288702993)) (lf 14832853205) (lf 3424633) (lf 141297579540506)))) (node (node (node (node (lf 1543577607) (lf 141298385141798) (lf 1543577607) (lf 1543577607)) (node (lf 100067639189650) (lf 801725403449671706) (lf 100067639189650) (lf 100067639189650)) (lf 17114587343) (lf 7895891089861657165840)) (node (node (lf 81605370723237347941498886) (lf 7748380183268449107976) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8389107757) (lf 801732000385220646) (lf 8389107757) (lf 8389107757)) (lf 136355885252788) (lf 6862963501421172195358)) (node (node (lf 32437673631771) (lf 76974002126860) (lf 32437673631771) (lf 32437673631771)) (node (lf 13490512009) (lf 115456908869706) (lf 13490512009) (lf 13490512009)) (lf 3252619) (lf 9372080996614564446262)) (node (node (lf 95668787273862) (lf 891802890870751254) (lf 95668787273862) (lf 95668787273862)) (lf 47834326425623) (lf 3211591) (lf 801729253753634828))) (node (node (node (lf 1122313) (lf 141300532723782) (lf 1122313) (lf 1122313)) (node (lf 16443154597) (lf 84669778198554) (lf 16443154597) (lf 16443154597)) (lf 1777873) (lf 9372026932528314974224)) (node (node (lf 79724190736521) (lf 945830695786921992) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325111) (lf 9076743931454231822374) (lf 12819325111) (lf 12819325111)) (lf 139654554370230) (lf 8043681222930297585694)) (node (node (lf 10478164998020239958028) (lf 738668409180684302) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 61028197556295) (lf 1108000965242306642) (lf 61028197556295) (lf 61028197556295)) (lf 3244301) (lf 9372026963314640552008)) (node (node (lf 12416524453) (lf 891810587452260374) (lf 12416524453) (lf 12416524453)) (lf 8120901657) (lf 3293523) (lf 141296774529038))) (node (node (node (lf 756688309946753158) (lf 141303753916526) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1107989974287311014) (lf 7748434241857140441124) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16644636840) (lf 6715326497336932417564)) (node (node (lf 12013756563) (lf 747674506507763724) (lf 12013756563) (lf 12013756563)) (node (lf 2105535) (lf 1098976173398507570) (lf 2105535) (lf 2105535)) (lf 2072701) (lf 9371864816135868874792)) (node (node (lf 122606218076303) (lf 9002812826777043746830) (lf 122606218076303) (lf 122606218076303)) (lf 16174948559) (lf 3277083) (lf 9372026966613175435342)) (node (node (lf 1433647) (lf 1098993765584617494) (lf 1433647) (lf 1433647)) (lf 122060556427474) (lf 3375473) (lf 141301337702422))) (node (node (node (lf 81000833945388945089052676) (lf 801715503818260488) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1531963) (lf 90168141365284) (lf 1531963) (lf 1531963)) (lf 13577380161132323012656) (lf 7379535384781250838556)) (node (node (lf 116560313417874) (lf 7748434228663000907788) (lf 116560313417874) (lf 116560313417874)) (node (lf 1468220762757857351) (lf 108859839037510) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 115457138711704186634616894) (lf 8043618184630142189620)) (node (node (lf 3557105701) (lf 1107963581578444814) (lf 3557105701) (lf 3557105701)) (lf 12544308438262711230546) (lf 3277107) (lf 725157614459142152)) (node (node (lf 11879702701) (lf 738675008532152346) (lf 11879702701) (lf 11879702701)) (lf 14832804045) (lf 3187075) (lf 141297579819034))))) (node (node (node (node (node (lf 90119) (lf 891802896977936420) (lf 90119) (lf 90119)) (node (lf 11879686289) (lf 6567788572444494970906) (lf 11879686289) (lf 11879686289)) (lf 8523604059) (lf 3309947)) (node (node (lf 94568470151309) (lf 6125012661583527231496) (lf 94568470151309) (lf 94568470151309)) (node (lf 12685107379) (lf 945846089889234980) (lf 12685107379) (lf 12685107379)) (lf 68727597867093) (lf 9371783744745506291740)) (node (node (lf 47832447049751) (lf 9002902897670079692812) (lf 47832447049751) (lf 47832447049751)) (node (lf 113812943986823) (lf 108859034009670) (lf 113812943986823) (lf 113812943986823)) (lf 1056893) (lf 9371864823832450269238)) (node (node (lf 12080971941) (lf 9076897040647423164430) (lf 12080971941) (lf 12080971941)) (lf 1745107) (lf 3506487) (lf 747686057956655112))) (node (node (node (lf 4764852231) (lf 141299190153266) (lf 4764852231) (lf 4764852231)) (node (lf 33538661834789) (lf 7748524308352129875994) (lf 33538661834789) (lf 33538661834789)) (lf 1056857) (lf 7895918111459421437968)) (node (node (lf 927828394321764486) (lf 801715507710803976) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685058205) (lf 9002902911963730853926) (lf 12685058205) (lf 12685058205)) (lf 69827109511223) (lf 8043600158137004769310)) (node (node (lf 50031738740763) (lf 78072573509646) (lf 50031738740763) (lf 50031738740763)) (node (lf 1486237360290627659) (lf 134148204118090) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 3326211) (lf 9298086856935755857978)) (node (node (lf 10920724719606218129416) (lf 1098968476816801814) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 135804653068487) (lf 3162443) (lf 1157559254048997388))) (node (node (node (lf 40134926082057) (lf 10805526602) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258007) (lf 1098962979661971482) (lf 65424633258007) (lf 65424633258007)) (lf 9445732885817342951584) (lf 8043483061248158040088)) (node (node (lf 7674638256168252833928) (lf 1098953083654602760) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325175) (lf 91267653271590) (lf 17114325175) (lf 17114325175)) (lf 16712130805) (lf 8043735266125826129950)) (node (node (lf 17044242358287) (lf 738668412401909774) (lf 17044242358287) (lf 17044242358287)) (lf 999913480378695822) (lf 3457297) (lf 9372062994310682837068)) (node (node (lf 1532079) (lf 97864722563094) (lf 1532079) (lf 1532079)) (lf 16711885001) (lf 3375457) (lf 141297579147286))) (node (node (node (lf 1006739467) (lf 6124958618387998687240) (lf 1006739467) (lf 1006739467)) (node (lf 8120639541) (lf 7748524313849688014884) (lf 8120639541) (lf 8120639541)) (lf 62129722466349) (lf 7895918118056491204636)) (node (node (lf 14295441555) (lf 693631315676971020) (lf 14295441555) (lf 14295441555)) (node (lf 1515681) (lf 9002956961756329164850) (lf 1515681) (lf 1515681)) (lf 114852675792889672658288700) (lf 9298140892434703007788)) (node (node (lf 999903581619609742) (lf 78072573935630) (lf 999903581619609742) (lf 999903581619609742)) (lf 14027399313) (lf 3490079) (lf 9371927891819419615318)) (node (node (lf 12819226791) (lf 8188166166) (lf 12819226791) (lf 12819226791)) (lf 122060489244826) (lf 3506545) (lf 134151224066070)))) (node (node (node (node (lf 1204359) (lf 945846090358997028) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 747682207786909722) (lf 1466419) (lf 1466419)) (lf 14967070935) (lf 3473789)) (node (node (lf 1171471) (lf 6125057697579801018376) (lf 1171471) (lf 1171471)) (node (lf 12550824091) (lf 1107975676206366756) (lf 12550824091) (lf 12550824091)) (lf 68727329169461) (lf 8855419025868775440412)) (node (node (lf 1253401) (lf 9002956940865608237068) (lf 1253401) (lf 1253401)) (node (lf 113263121064070) (lf 1098987168515080262) (lf 113263121064070) (lf 113263121064070)) (lf 2105597) (lf 9371873831031705026614)) (node (node (lf 1324087979945549830) (lf 747682203089190934) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 16443482325) (lf 3375425) (lf 141296371859464))) (node (node (node (lf 9597689991) (lf 141299190546482) (lf 9597689991) (lf 9597689991)) (node (lf 12416622771) (lf 84669643702298) (lf 12416622771) (lf 12416622771)) (lf 1827033) (lf 7896026197850478526480)) (node (node (lf 1187857) (lf 891787500392595464) (lf 1187857) (lf 1187857)) (node (lf 16980091037) (lf 91266847686694) (lf 16980091037) (lf 16980091037)) (lf 140204444672215) (lf 7822257243650597011486)) (node (node (lf 837756402579759250) (lf 78073513033742) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1679437) (lf 1098993765584830546) (lf 1679437) (lf 1679437)) (lf 3482023) (lf 9298122885732774887482)) (node (node (lf 11342766245) (lf 891803990382395414) (lf 11342766245) (lf 11342766245)) (lf 1108004270019068102) (lf 3293515) (lf 738678859104550926))) (node (node (node (lf 79791760605869319544422404) (lf 1157560358258262098) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135802102669479) (lf 7748380198661611896868) (lf 135802102669479) (lf 135802102669479)) (lf 16712081609) (lf 9371765728147973521432)) (node (node (lf 5570224147) (lf 1098953084057321480) (lf 5570224147) (lf 5570224147)) (node (lf 516153) (lf 891810587720859698) (lf 516153) (lf 516153)) (lf 69827377979483) (lf 9298140884738121613342)) (node (node (lf 52231030431771) (lf 9002758783581515202574) (lf 52231030431771) (lf 52231030431771)) (lf 122059683840142) (lf 3326231) (lf 9150548944137946316878)) (node (node (lf 11879686309) (lf 115454224449558) (lf 11879686309) (lf 11879686309)) (lf 52232909905995) (lf 3490145) (lf 141298384551958))) (node (node (node (lf 5033287691) (lf 639585921125171208) (lf 5033287691) (lf 5033287691)) (node (lf 12416639157) (lf 9076689887159191650340) (lf 12416639157) (lf 12416639157)) (lf 69826572574767) (lf 9297870667660967264284)) (node (node (lf 12147990681) (lf 738667312084975628) (lf 12147990681) (lf 12147990681)) (node (lf 2105505) (lf 97864723038258) (lf 2105505) (lf 2105505)) (lf 140754468700348) (lf 7600977388355065577518)) (node (node (lf 270361) (lf 78073513459726) (lf 270361) (lf 270361)) (lf 1522266157712302098) (lf 3260711) (lf 9372063014101892137072)) (node (node (lf 855780697969049742) (lf 1108019656671526934) (lf 855780697969049742) (lf 855780697969049742)) (lf 6241820701) (lf 3277175) (lf 10805526550)))) (node (node (node (node (lf 2483134469) (lf 141298384846886) (lf 2483134469) (lf 2483134469)) (node (lf 1378133375436873746) (lf 747682208726433818) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 14967038159) (lf 3383707)) (node (node (lf 43432789794827) (lf 738665113061720072) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107771) (lf 7305712385186817523750) (lf 8389107771) (lf 8389107771)) (lf 136905641074869) (lf 9372026939125384740892)) (node (node (lf 10330573028833030774792) (lf 1098955282677858316) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1646791) (lf 115456103563338) (lf 1646791) (lf 1646791)) (lf 3195139) (lf 9371909859828724056118)) (node (node (lf 100616656707719) (lf 1098962979258581014) (lf 100616656707719) (lf 100616656707719)) (lf 48934106587207) (lf 3506497) (lf 88520081457164))) (node (node (node (lf 13355835527) (lf 141300532625478) (lf 13355835527) (lf 13355835527)) (node (lf 12416622757) (lf 945840591391571994) (lf 12416622757) (lf 12416622757)) (lf 1810649) (lf 9371864802941729341456)) (node (node (lf 82209907429036952849072140) (lf 74774039052296) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228309023) (lf 945847188461338662) (lf 4228309023) (lf 4228309023)) (lf 139654621749430) (lf 9150422816960100646942)) (node (node (lf 981886983952621714) (lf 9002704740385986658318) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14832738445) (lf 1108000964973805650) (lf 14832738445) (lf 14832738445)) (lf 3178761) (lf 9298140900131284402234)) (node (node (lf 97318121808009) (lf 91266847391766) (lf 97318121808009) (lf 97318121808009)) (lf 8120901717) (lf 3195219) (lf 141296774234126))) (node (node (node (lf 92919001325703) (lf 141303619682412) (lf 92919001325703) (lf 92919001325703)) (node (lf 9076653869361651925158) (lf 747687706284572708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16644964552) (lf 9372080980121890029592)) (node (node (lf 1269907) (lf 639588120148426764) (lf 1269907) (lf 1269907)) (node (lf 1564857) (lf 945853783786209330) (lf 1564857) (lf 1564857)) (lf 1702429936701104218) (lf 7600842277067709333544)) (node (node (lf 86441664369572614550798350) (lf 7748434229762512535566) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7583965201) (lf 3490073) (lf 9150566958536455831630)) (node (node (lf 97318390243469) (lf 135247849668630) (lf 97318390243469) (lf 97318390243469)) (lf 67626072694811) (lf 3244399) (lf 10805133334))) (node (node (node (lf 24740957921293) (lf 639585922064695304) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622745) (lf 90167336058916) (lf 12416622745) (lf 12416622745)) (lf 1648379043718479918) (lf 8043555121041219354652)) (node (node (lf 98966516727954) (lf 747674511205515276) (lf 98966516727954) (lf 98966516727954)) (node (lf 1736904) (lf 945864778902487110) (lf 1736904) (lf 1736904)) (lf 69827243663455) (lf 9372026949020989390894)) (node (node (lf 1319065) (lf 945833995261329422) (lf 1319065) (lf 1319065)) (lf 119860996235410) (lf 3457321) (lf 10805583994)) (node (node (lf 7583703085) (lf 7305649328194964455450) (lf 7583703085) (lf 7583703085)) (lf 14832853197) (lf 3449251) (lf 945844442769276954)))) (node (node (node (node (lf 2617319431) (lf 1157559255793827878) (lf 2617319431) (lf 2617319431)) (node (lf 102266662445202) (lf 9002812833374113513498) (lf 102266662445202) (lf 102266662445202)) (lf 14966972575) (lf 5829873768000938803216)) (node (node (lf 81605370723245044522893318) (lf 747672312182259720) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8389107741) (lf 801732000519438374) (lf 8389107741) (lf 8389107741)) (lf 138554908508340) (lf 8043555122140730982430)) (node (node (lf 50029859676187) (lf 1098955283080577036) (lf 50029859676187) (lf 50029859676187)) (node (lf 1712329) (lf 7382859850) (lf 1712329) (lf 1712329)) (lf 3260675) (lf 8043681238323460374586)) (node (node (lf 100066833784966) (lf 90164919828502) (lf 100066833784966) (lf 100066833784966)) (lf 65426781003799) (lf 3227975) (lf 891801246301208588))) (node (node (node (lf 40133852209157) (lf 115459526115402) (lf 40133852209157) (lf 40133852209157)) (node (lf 9002857885867424759972) (lf 1098962979259252762) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2105561) (lf 9372080975723843518480)) (node (node (lf 97316511015053) (lf 945830695921139720) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819325103) (lf 945847189400862758) (lf 12819325103) (lf 12819325103)) (lf 13872528070710259515480) (lf 7600977379558972555294)) (node (node (lf 10537361549) (lf 7748371179367729233934) (lf 10537361549) (lf 10537361549)) (node (lf 43435743043599) (lf 134148204118124) (lf 43435743043599) (lf 43435743043599)) (lf 3211535) (lf 9372081006510169096264)) (node (node (lf 11342749833) (lf 97861501337622) (lf 11342749833) (lf 11342749833)) (lf 14564384981) (lf 3342675) (lf 1157559254183215118))) (node (node (node (lf 900803498022609030) (lf 17247977582) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1107989974220161190) (lf 801730901007810596) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 136355549610152) (lf 6862900449926877265948)) (node (node (lf 14161240211) (lf 945832893064855564) (lf 14161240211) (lf 14161240211)) (node (lf 1548465) (lf 1107983372787466290) (lf 1548465) (lf 1548465)) (lf 68727732084845) (lf 9372026945722454507560)) (node (node (lf 122608365592719) (lf 7748524301755060109326) (lf 122608365592719) (lf 122608365592719)) (lf 14027432137) (lf 3391773) (lf 9372062995410194464846)) (node (node (lf 61027123585063) (lf 115456908869654) (lf 61027123585063) (lf 61027123585063)) (lf 999920078253867162) (lf 3408241) (lf 10805411862))) (node (node (node (lf 81000834017446539126980612) (lf 891787497707847688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 67623924949019) (lf 945846088949710884) (lf 67623924949019) (lf 67623924949019)) (lf 13577380161132188794928) (lf 8043618171436002656284)) (node (node (lf 116560313417880) (lf 801717706734059532) (lf 116560313417880) (lf 116560313417880)) (node (lf 1468216364308684806) (lf 945864780647383110) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 1153061708849987774) (lf 9371864822732938641460)) (node (node (lf 2751766533) (lf 78073513738254) (lf 2751766533) (lf 2751766533)) (lf 1531287651155116117) (lf 3309875) (lf 1157503178686709768)) (node (node (lf 11879702697) (lf 738675008666370074) (lf 11879702697) (lf 11879702697)) (lf 16980353229) (lf 3195259) (lf 1098966830100152346))))))
set_option maxRecDepth 524288 in
private def p17372 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14443a3850f0e9210cc17482e305ba1f845e481670ca61b041de826d02a60544262842b09ca0b4a046c08d00e61444287803d06662d5442b408d8102143428787490a261d14281843908660bbc17682e305ba076c37281f708ca0a743ba814d0c6e02341ab868d08fe050c5f385dd0bce046c00885350a6216242a485b3007a00bc2a180b90fc2059c107828f0d821c840a882808b670204289850d0e8a143c3a482e305da076c3728465029a18dc046868d17ce00443d2881105d21e3c05887bb006a16460e0881b034a1b722a1c82905d20b74018881b04aa1f840b2c2430141053604085130a1a1d14287874905c60bb40ed86e508ca110c21982ef05ba031c061802f00222f9c34680d701b21ff40b186c1023a2f9439040b783d20672040c64f0b66143428887470a1e1d240408489090e1bfc3a1818301ea022a040c5b300e605ec288850d0e8e143c3a480b70c6e0204346808b07e60a7c0c186ff04ce05b45e340818b66143428787490a261d1404086e508ca2e9c42b40b78a1a143c3a485130e8a02dc0c186e508ca08f442b40b78a2614343a2835703f605c42d9807302f614443a3850f0e92140c37f829b04ce177c329822d0b061614295852d0a8616442b080b705a605345f4868c829b023c288850f0a1a0bbc09f80f102ca1284360814d1001177e288850d0e8e0ef4133850f0e920a6c289874506ae07ec0b885b300e605ec281843305de0b7411685830a56150c2a88591016e044c169808f02a2059c36045b38a2214343a3850f0e92144c3a285b30dfe18c432781830bbe1b94346846510ae03d424387428c9f144c28884588c6314342d9823d0dfd177e28685b30dfe143c3a485130e8a110c17782ed030606fc37280c7011a18da2dac5130a2206bc22c45b38a2214343a3850f0e92088c24485b30936215a2d9c50d0a1e1d2428984610e890d4e12280a08667144428687470a1e1d2424484870dfe1d0c07a80f30d1a194c0b683f3053e04f41de826d022e0b462af860d0aa1028e29785e2811b04e40e5846500ee02343d240a18a26144422b864f05f2143428987190c9e1c1c1a9850f0e3a118c1f885110e36140c16880a10c6207ec23f85df0a5616cc19980790cf603d41c986fb0912215a050c50d0a261c64287871d0c9e1c1c23186d9007a110c17782ed018a028405186ed0e1e11c442a42d18a1a144c38c864f0e0e0d4c287871d08c60fc4288871b0a061c4403983330b6616d4295852f0bbe183c23f82d109d6122437d8bf181da0042388c50d0c9e1c1c36c803d08860bbc17680c717e218c2327c50d0a1e1c7432785110e36140c1798711090e0edc1f685c1898a17cc29585c106fd2fc628685130e32143c38e84630f4a01e433d8bef97ce004236ccbef17e1193e28685110e3610fc174826d0db22ef43274bf18a1a144438d87110a1e1c74243832309321e4236cc26b04da1b6402d864e97df143428987190a1e1c74179870708c60c8c3c74bed87b221025f5c1fb06ae11fa5e8c60d0c150df624383b707da13141be8bd10be51566299855897d30fcc09e4be788720bbc17180d702852f9617182dd05212f8e0378328973720f419e885e96f303545bc45fd86e216ee00685bb0bb2147a29bc0d70021013e006804f0a2a17f429b45738ae62e6c1804be181be00425efc3d306dd059616e843302c92f7621584fd0c2a171a5edc59d06012f662c882d297af035c07b4bd58a66174a5e9c2f9010b05d4200808502852f4630685c08b9f14c42e7842a8c2b185c30a454b8c02152a5e7ca8707aa29f25e6c12d0b72156e2f6855a97970e4c11f4bc982ee2ef421f82f0978f04f411685610bee16125e2c183054a08fa0b0c17302c12f0e2248adc878b03dc1e280fc95272a4c2248a8a978329e42248a74878b0f145de4bbf846203da1e4c177079204625dec177023114fe29f86010b512eee2d585b8977317143034bb78ad616a25dacb8906e115062f685408a33167428c85a906512ece30b8588976318342af4baf85a6178c2f285948a430014001812d0aba14842d6832c975b16e4301c5ed0c050c3618b830c9757074c0434ba981b200425d3c23d03112e962b7854d8bb215325c5c3d717152e8e2e285a297430034291c5250a452e7e5ac82fe8a5314a42b94b9d8ae60c0c5cdc5290b492e66300853e972f00b4289851108ae116418a81a305fe06345cac5a30b8a15c25c9c37b05f12e462ce85190b520cb25c7c371171b2e241814b8b87360c0c5a38b898b3a18042db45ab8bda16aa5c3c245042d2e1618b83108e1711cc237870a970708545bb836e970317142de407b80f61e925bfc5d90b752df618b845696f700b40c74b7986e2085c5bbc5bd0b8a15fa5bac02503c206425b8c24516e12dce288850d05d20b7412a84b696e3090c3f64b6f81b62dba5b2c32f16c914ee2fe853a96df0e1c07e4b578a22143c5ab457d8bb215f25b6c32b16d700342d585ed0a352da602a80c496cf02f401780a896cb0e1c17c475f89521d7a119c5110a1e08cc24d4b638b8a16ba5b0c07106592d7e01b801096bb0cf45adc32d06062d665a785a896af0e1424c4b55846a126a5a9c02f00212d46289851105da0ba422b8459064607025a7c6010b392d361d584b4969700a401687d48ad718042b54b49867a0c0a5a3c0d306e1) (q (ReplayFast.packedGroup 6 0x39438184890f221e9c05887bf00aa143428980b50d2e05445f3801105f20e1c01b85b280f7020402a85130a1a1ba4078807a816b0154287850d0a261dc4288876f08860bbc17682e905c60b7405a80c7179218f432a80e1010201e43bd80430dbe05443d384890e06039407887a481cb0bb4171818303b50386221805508720ce205ac50d0a2600f40748763016a1954287877107e60a7c08185110ede0ef407640b58206143c28685130ee20a7c1f9816d00aa14443b78503088610e417682e301ca03cc381813b0ac2158c29685310b0a184405a84eb02f6076c07041038a26143421c843305de0b7408d81630da6047c3b6838707bd03a62868513087210cc17782dd01d2046c0b186d3023e0f8c3b640e98a1a1444289876f076e143c3b88487053e0fcc0b6813b01d21582076c16d04da045c168813a81d314b42e1837e81c30ce40788080816b1224133822c811b0fcc0b6813c80af1da425480a080ab143c28685130ee214443b7807300ae19540b783bd04da015410d80550a1e143428987710a221dbc05a87030912023400880e90fd10156287850d0a261dc4288876f016a1c0c24481150da6015c32a826d077a01cc28182e905ba0404050805504b2128c26085f30a56157c0768697027e0382076c16f07e61592070c50d0a22144c3b780570caa09b41de85030a1e1dc405a870309120454369810101420ba416e805504b2128c26085f30a56182c2c1829b011a0b8c115801101d203ac400876307da139c13f80ec80ab144c28680570caa045436981030ed20154046843f086605341d680e100210536288850d04a212da05ac055011a16d40a680b50021053611a814c86fb17942bb43518a1e1434289877107e60fb434b80f50ec50536174814d00aa0b8c2da823e829b08f4288850f029a1262185c5f70aa50a7621982ef05ba03740b14115811a004406b811484371a5c1f9856505a2044a0f9c59305a5045621982ef05ba058a076c2910e750156046850d0a26015c32a80550022144c286843305de0ba416e80d701b2058c12a86d30202028205ac2e905c6036411f405580aa02ce289851116f90156046850d0a22144c3b780570caa09b41de816f0a1e1dc42818055007a045400885570a6217e4262848709121d8c076870280ab0b7402a82ed03de086a02ac7cf0faa2d2c05981dd016a01540e981850fca068c0c6856d0a3a175c23a40b5811e023428685110a261dbc02b865504da0ef40b78073007a02f408a863d00ba017c2a981a3062a14b40c685450ae202d429283510b460bfa059c50d0a261bdc10d808f0a1a1444289876f00ae195413683bd02de01cc01e80bd022a18f42a981f30a5a1514059421b8f9e0234286851105d20b7402a81d3002206240e4821b04aa1f4405084b716e101563c187cf0a26143417682e903821f2c0d286de80a71444289844305de0bb4062805500a6117a046c50d0a26143c3b882e3011a0a7c14d829d0d2e1c0c374813f01ea2f4a046c50d0a26143c3b8808d07da0fc43b1815301010c260b781170176154c2fb854482a70bcc0a9408d8a1a1444289876f00ae195413683bd0a060c2401b8035011a130c26284a309060c2c2e5408d8a1a1444289876f00ae195413683bd02de01cc28787710a0610fc21982ef05d20b742f985f90a5614c42af85570aca044c34b813f02c61b4c08181010ed202841d5825506d2083c1be808d0aa31d8c07a87028617144c286843f08660ba416e83b104ba1da408280a08613143428980570caa10fc21982ef05ba059c369830b02061da418483ab16ae0e1c00780570a1e143428987710a221dbc3b180f9090e04fc40081470f7d0c2e28685110a261dbc02b865504da0ef40b780730a1e1dc4281843908661f6408985cb0aa2120c295855f0c1615942738697027e0f8c3e383d90ed90c26289850d08860bbc176830b00660c243ae80c50e7a18f402280930efd172e28685110a261dbc02b865504da0ef40b780730a1e1dc43f48113090e12242a887630e0614ac07a855f0aca1a5a072c50f0a1a144c3b885110ede121c244876301e61c0a02bc2ed05d20b8c16e8bc90a261444072805700210396177850f0a1a144c3b885110ede10e421982dd01ae036c07380e501c6058c3b184a10d2e1b4c2438801023e0f843b645b390721fa4289850d087e10cc42683ab073a1da22cac26d0982045c2fc85918ba2155a2c4c0350021159614f813c8a8f036c1ba4165905a207c17482dd0fd209540b245438aa617dc2e5452f8a5e151a02bc05900ae117a29ac6170ac9139621f843301b60eaa24dc4ad0af618042f5433386da2ddc10941f78ade15f410940f18a26143c28681f706661dc2077c5110a1e03c407784a088d71444287850d0ee612a43b54467893603d424c433388ce1baa0fbc5130a1a07da140c2ed05d20b8c16e8031179107de231846b0dd103a6288850f01d603a425041538a26144422b415187260be2046c489053608ac26285830c1a17ca040c5130a1a1d14287874908c20be404680810a2214343a3850f0e92053437f84890726215a0a6c2e905c62f2a0a1c32305e902365d4808d029a00d40a1414d8f1e0204408850d05da0ba42c841438a2614343a2844305da0bbc062863703f6140c1ab847f0bc614bc2e685950bc214b42fa87bb0eea) (ReplayFast.packedGroup 6 0xea42998817067a14921d6c51f00190c1e0f4803503410b4621f84330752110c1a2847f055f10e421983dd0a1a1494183833d051e21141d684f50ecd0286050885f0a2614442218433068a21243858b9b0a890a6e14d82d10a1e143415742ed85d20b7414780dd05d915a6058809c8ac72d3c2bd4561834606322afc3d706dd155e1eb83708aa709041ca83508aa30e84181454987ae2d1a255c6c5012218ea252c5110a1a12943af80a0894b1294255870c8a37146c006454586a2129438645438bb217ba253c5d90c0911be25387528133025404c862687db10cc21c83e1087e0ea428985110a1a07741f68531075a1d5c3aa875b094a11bc42e43ed87da151442f4531907a14c443145338a862082281c5330a0620da2a2c50f0a1a10e421987530ea2149426883e1051e1c8a2a1c81507362062299c341068620c2298c39b10a514b62198443011e0d3442f8837108614b419f85248a5b20dc1cd884a8a070cfc42143ad875a2fb43fc43ad87ae0f4c3fa425d9096217440e843f08660ba416e825d075a140c3f2452b887210cc1f180df07b91496287850d0ea21d4c267874a860f143c286830705a21cc4267872e8a4717b42eb451d87aa1d2a281c249073e1c4a275cb6b065913a603884e587b20cb2183c50f0a1a0c1c39644d3801a148c2b84351805a0d42260c2dd05d2095c287885f103a2174415884b048a0e6c050871509a2133c5bc44b989ea12a62f685d708f111fe23f84b9107511fe254847e87db144c28683ed0de1129e38484a70e9d12e6419839f0fa912a61cd83a10fb9121e1ce802b08e511fe427839d0fd911f626d8bad06e111d62e285bd06e10d4e27a835288e70c0c238c00d0b3a180428b446b8c022f6a22fc8451062143421f84330fb20ec41d086f487e313d423c43ed8ea611bc3a643b787421d4a1bfc6010ba90d465ce8190860f1d94268876685db097411042d189aa134c02942af85361d6c26887588537143c28687250e52133c39342818c020c542ce82fe84d71b8426886e684cf11cc23880548127024c31480990c59024e04980950d4108b6069836e845705b413481168187081c061421b855e13ba0ccc35f07ee111a0cac50b08f905962878279092a133209ec29f09d1046621684310671045606d810587120dda077c26d077a10ac2a1811281d3076c0e4405381d2014c00840ed8ae6063a029c2ef05d2014c21f802f023200d405985130a2210cc17682dd01da03bc12e8459020607041d58231070e03ea077c50d0a1e0bbc1748053087e00bc08c86570166144438e80ef0a22143421f8433096e0ec2076c50d0a1e0bbc1748053087e00bc08c8657006a02cc288877308660b7412a871d01da04143b58b73076103b61de826d02de140c08987d10f9e155c12285d10bf2130a074c0b30a1e1434177843305ba036406d80d709ca058c36a810301d1014e059805281c309ac0d340538a261434287844305da0bbc07080c50c7e144409e8459087e10cc174834d022a064c02984e501b2046425c80ed0cad014e0298010827b1434287844305da0bbc07080c5027a18fa070c32301c1054e06d8010827b110c21982ed05ba04f2070c50f0a1a10cc16e82ef02ce1b5402985130a22117c0da80110a22143417482dd01b603642728255097203a2029c50f0a1a10cc16e80e1006200cc22182ed00a618fc09ec34d03de0452070c50f0a1a038439f82ef088610fc21982ed05d20b74062863f027a00e408c81670cae1b54022877f012207bc37c413d8a1a143c22182ed05de031431f80e10a26144421982dd08be0d3408a819503dd0456287850d0ec2015437c847102290386221843301c20c1c1a341158a1e14343b086f9012a1ef2070c50f0a1a1d8407081150c7e0bbc21982dd02ce1b5404987bc827717442a4411585de110c1768b6881c3143c28680550a2210fc21982ed05ba11c437c81ef0502066401c86570e3a12dc07041038a22143425a40ed8a1e143417482dd01d903861d880e081db096407640f181ba0042077c4b901c103b6070871c81d3143c28685110ee610fc21982e905ba0eb412c876b014212a408387ec81cb0c6417a40e18a1e1434235876b020a1fb203dc07b0d2a1a1c093867080f701ec35d811f0e7102d6299856881032ebc23f407b824204743684057862e0bda02ac5130a1a015405a869717ce01ec02b80330021015e02a850d0a2602d434b8be70022143428885130ede02d434b808101c203bc32a816f00f600f428183bd0b2a128c21f843305d20b74018825d0762015a070c07b01020154177850d0a26110c21982ed05ba0384017803301861efc0b3863d0da6024c1a3875c81c301542868513016a2fbc34b407b81020154070807b0f4d0386287851101c20e4c25040e18a26143405a869701ea1d8c1a885110ede03bc32a826d077a020428185c080f71434289844305da0bbc02a80c70c7a02043c880b10f7e1434289844305da0bbc02a80c70c7a02043c880b50d2e038432a80430dbe01ec5f382e9002200d40a98165038208c407d40e1887e0ba45de407b8a1a144c22182ed05de0154063863d010210fc17481510f2201ec36f8043177a1952040c50d0a2602d434b850f0ee214443b784870912154203dc50d0a26110c17682ef00aa031c31e807b02a2143c3b885110ede))) (q (q (ReplayFast.packedGroup 6 0x9c4151409f865a14fc04f41678582059a151c20505460bc231fc1af08b906b601a863e80bb05e40bb8031035a0172327c17902e618fa322c17502ee03645df463f83d2029210cc219025d0fb6086830307da16922d9c243019a134c0c74429884a109c21484d1056a16ca156c2ad053518f60458089040e031231dc0fd01f209dc5de41fd8366093c0cf405380a607f228fc0530a3d06660298198888f014c22342f180a60bc22c3c02705fd10ce21985868c6f18043674631823e1a12316c40d05762f7230bc66702021912306c6590d3e048434e460b87b22e42302c3a1049203b2059c0cd0486084a029c0b300a5180639b811d0d2517de06e81368beb04fc06b80fc8be70774056447d89ea11f22f7c031002117b618a833f004e2e7c5f145eb83a606122f2c0d51705178e0f0802503190c4601983108bc32f441a6407f80ce01fa1d4c0670751080e10182e28bbf00e40d0447188e20bfa2eec31508b5176605680a70403080406345d7803e00a443f45d5867a0ca22e5c0d50b9516ce21c8bd117b108260df831d0b66061418782090b05174e12380cd042d174611e818683fb0a940fe82f08b9b1e8c3d082f08b97091410945c984120b8a2e3c4491605097e013825e8b8b00a40c745c38736149a2e0c35d061d16f60d7819c81870d8c06145b581ae28422d9c1bf063a116a2d7c32f05f1168e01c80371271167601c80371295166e19e847e8b330c8c17b458b8042162a2cbc57d0759139e06582ee84e709cc168425f867e139a12dc25f05ae096a273c4e705fd165622489a68b271124541458f862e0bd205fc0bf010d16360d9819c8b17006c49d4585867a14645a4458386ba0b8a2c0c32d0aeb2eec1b74567889225122b2c44914d913be1ea84ee8aa303542a8455d8b760db22a8c0cf1379153e01c8b848a8f0c5c187453d804221ea17ec33d05f914e62a5810c8a670cbc2884531819e26b2296c13f025d14ae219858a8a4f00b4180452587260bda28fc2f705ea0efc1fe84468a3b0c5428bc37b05ed14561b78513865e2e4a288c2f505f20c541bd83011712099a287c01b174114365d0857f0425140e13882588a030d8c06244ff8476062227ec33705f101fe058807e89e300ac18044ef865a2eec0b743a9803602c4009851b075201fa276c0dd043d139e19484cd862a131619782f488d711ac0b544c381ae04fc09a44c1863200cc02f44bf86620ca2252c217090310ac2d8416f87aa2d1a077c16f01dd11fe015855084570ee4115413d8a0e04f20b6c16d0ac911be28484c488c3142426144438a1212fa21fc50509f902ee0b880ba822f05bc08b411382de044a21cc50709cd10ce2e8856685df1634177442b8b1a16021f6c58d0a9d0ec62ec855c875317b429e43738c0214e21a9c5d308550d3e2e6842a869b172421543498b8e10aa169c59705a5003628a800c85df149c006416b8a2e00320aac16b02a9055e0b58156817305c405c415982d6056210dc50f0435030e0bc80c285db142c5f542e984ea2f12063c179018d03160bc80c482cf05cc0b3416382e6058a171c51309010b7628784f085a3144426642af8a1a140214ec50d09fd0a6e28784ee84bb143c27640858556021212bc5f70ae908ce169842b17aa16620cbc44b162902862c782d280130b4c2cd8598800f0e6c1e980a1000e00240a6c32d02072eec1b840a187360f4c050800b171d02861cd83d316b501561a784310691014e081883d00a60154288850d096e144c287844308660ba41718345014216d40a68809104a11645ab8835032e20e411f82570452137c3d985030e010286081805516e620d422480a11071040e28880550a1a014c25b8103072a144c2218433068a08cc2da814d08b22d5c0cb82570a62097429983030b3a18042d4801105c60b7406f852b06e60a4417c829b065e21245f187c284bb0b8c174823f088610cc1a2850f10be20ac3de881310aa216c114850309be1c0212bc2ef08660b742bb8be102c508ce28880550a1a12dc1208103072a144c5b9845708b20c540d180ed1036112440f80a184662d4202ac053087e10cc1c383b10a8d014e28e80a1107a20dc41d84f500aa014c230883481431444286843f08662d3405040ed805a03b2050c25d01420b4412b425d88661444286843f169a110c219834505d20b740508035060e15dc008829d04b1028621f8433075210e41ee8443068a0ba416e80a1087e10cc1d48443068a0bb412e84a5055e147c2c1833d07d9099e06a836c84af10cc221834d087e0ea417482dd04ae14cc133886304b211ba133c257087210cc1ee843f075211fc13342d188660bbc21c82dd07ba095c16884a5051e03740b3813684af10e421983dd087e0ea442e852d0f790286260825706a6208c4178863048a02821a9c2dd05d2095c28f8525067a21141a988268a4b10fc21983a908fe14922c1c845073621021f6c44308660d141f68b9684bb10e421983dd10be212c42183d304b915de0f48035015914c601580270f551476288850d087e10cc5a644a5888610cc1a28849173610cc21c83df087e0ea442488530a621474402446f894a1444286846e8ae7009c5ad454589b62ee42d745338a060cf43db445f804e0d0c5c74267888610cc1a285250a06099c19e87b7108a07a427a845e8a3f10e421983dd087e) (ReplayFast.packedGroup 6 0xbac05182e30e65028e0bb80090ca2028c39a80e102ea19fc0bc863302e61acc0b482e1087603bc14d860081df07ec1de826d053e03bc0a7814b05a6164408940ef853e0fcc1ab81fb077a09b4119814901dd028e070800902ee19440ba867f02f218cc0b986b301721104173816905c210ec0b280a304d2098413286db0e0a1bf422884b10e6601ec1ab840d02220b7416884550c02128c38f83f3077618b2088c1770ca205d433f81730d6605a42418497092a1cac30083ef07721782070c0b90eed028e00481f502ca028c0bb865102ea19fc0bc863302e61acc05c816905c210ec17582d317b207cc09d859102222f4412b871f023a1b6c021822b0e56038416e8601089e0fcc09e81a70e6605ec1ab846501761b8403981da823b00240fa8165014604720fac1730d6605d415d82b700f612c4382416582ea002433f81730d660b8421d8299053e1bf40b28600823b05dc32881790c6605a4169811108aa1c7a088c591077614ba070c483092618041f98438814705e431981f903f61b6c2288732801302e40bc817302d205d408881f5023a0a5431480a30846109c21283b9076a0eec1de86c70d921af436680e104d601ec141829d001207e40fd869b08a61b2a14ec17304d2115434d428388820b9c0b9861b0c2610fc25182d10906124c174426b886a0b6c257829c81c305cc0ba82b1056a1a9c258807a814705cc0fa811d02f218a414a811102d205d4051869b008607e4134826b00f61184365850b06ae0a0c15886a709621b34184826903f2010c0b9817505c20bac03980770c1a045c0ed855502f60df4070428384d21382135c11104d205e40b9811d0c520a540b48505056a1382051c17303ea04740bc8629022202e40b4817505c210ec2848283059e098413682650d4e1b3435284510d960d5c258807b0146128c25986c9081610fc30c85cf04d6059624a82dc814705cc0ba811d096201ec0bc862906ae0a54220816902ca09cc13586cf0906218421c860f0c22028c2e784fb076512c621a82db09620a72141c17302ea0a0c15a848980f60c2e21a82db055d0a0e0fa811d02f205cc314844505d60a0c0fd82e30d950a0e0fa811d0a1205e40b98629052a04440b481f3061614bc35e828308aa1b32174c4390d9d0a0e0fa811d02e604440bc862902d2142414a81f3061614bc35e84530d9602845d980090c2617ec170843b05060b74241846e850707d414a811d017205cc0ba826b0d9e04f421c848908ca120c352860d05d2083c141452f808a045a284c1730a16142436584510d99141e24a849301fd138602181f90d0e045a0fac17503ea1a4c159c43b05c20a6a0fac17302ea19a41598111052e14bc348826d077a05d40b980b9086a0b6c42c81f5053a01ec0b981750cd2103428381790c4605a4230868f03f60d5c00482330bf613842374461888a0bac17141f58a0e05d40bc862302d2111425184610bf600240fa81fb0cee1724347452f822202e40ba81790c4605cc33484d50f260114021868908aa19d226ac4d50a330c8c0bc817700bd135601787c1028e1fba05cc43505b60abc05c44d182f205cc31281fb0d69133e0b981750d6e047c341448582e605d428c434f82e605d40bb8643023e1922135c11d07e61b3a088c17302ea05dc325811d0c8d02e621d82e1053605e40b98175088a01ec26884cf0c6602e408881f503f609ac2e48732822305d433f843b05c20a6c39b83f3053e05cc359840d057605dc32881790c6614140b48111001217ec1a78733090a1cd4227871f06aa0eec119448588760b8414d873702ee19441de848508dd0d3e0b480090bd205e41d98632822305cc359840d02ee19440bc86330a0a05a4134826d0db61cd4228873306ae11540ca871f0bce0eec2e740b988760b8414d817302ea01ec26884cf0cfe1cdc1f9829f0d66103415d81770ca205e43198505086a05a422282eb05c61ccc0fd835708da1c941a2834b011e13541a78349046614bc29a80b90222056226ac3b507761cb4182871e89a305cc0ba84d509a218da267c17302ea133c28cc6310d711396038827f07b2139427a854485fb0cf417b82f9062a0cbc28c82fc840f032c08440c7840e031a1c7c06d01a20bba1c5c38b071e111a369c0d50bf91b4601682ee8d8b008418144ef80e213ba04fc34103c2027a2abc55707ae2f32360c12104290c4618c83108d77006c1a084ea8d4316c4196469f851e087e118821e83d7108414e41e583d60794178426f81ba087c137822085470af40c482a3030d182e038833d0c162d22295c36f175a1362142c2b3050a14ac0ab469d862e116a34bc39f16f11a561ce824316f11a3622487de8d0f0c2c0f9461d853e10e22cbc4c708b9157e2cb821684eb09d4137819e863b08c40c3430f863a00cc18744738c4e040430e442f804e0cfc23943b383f60d5c0ca43af876610bc1d741d981a6157a0ebc1d703b20bc2342c39d06d919ee1bd80f880a7067c161826f00a5103e20786718ce20d041a18ace8ce32b6c19f8ad287f30fe414d440f92b6254c19e895484f306bc13c81868333103c0cc458187a616022f0c5e1087108260198208837706ec0c3465983a617ac13a81888caf06bc0c2465587a60dc220ec41d055d05361e9814c8ca70e6c27741998782066229fc34106590b0606b81368547)) (q (ReplayFast.packedGroup 6 0x682273c36109cd0a661e9833d053113b622e84e7841a0b8a1dcc0710b760ee223ec39b08f913962638498885315f4253821508521362271c2470d2d06d60da80b689c30f5c57e44df8ae2178a1f9c39f07e5082e1ea8b60818b082c06243f384920fca26ac1a30bb90cce123839f066511ee23d847689a7134c5ba44d1848a2dd21f9c3d301460fcc1b844cf80e201b44b244b5889a2302259c147025912c61ea857504bd12be01482430abd076e16d843b05c20a440ed44ad87a6126e03786ba892b0f5455a449381b22a62244c0d912a9109e06d8426890b035c522446f87ae09fc201c06d0046051c20183ac860b11bc263830507df0fbc25a446f898e023422e820d0b0511b606c8a9e88cb036406b8a1c88c7035c06c8a2084c3090413041d183a213fa230c4c70939114e0e9818888a3035c4ff444f898e12d221fc0d901ae27d221cc0d914b510be1ec832a885b0bc40f2828d0391014e2de81af030e014c0c2442989ba088c24f442781ae28ea212c5610309108e06b898c883b090c286440b89a6178a203c3411601017e1ac805e85cb008c1724405820e085a201c3b102590fce5c085f087df12ec163841c87db091c051425f80e2097a1f5c071067e0bb435043e9867e15ca1f3c0d901ae28621f2c9a101be26321dec0db13650eee06b8a0e85e70bcc10b43b9873a05ba1dacb9f06510ece013838f067e16c45f1437d8b6217521abc41f02c50d561568b8904ad0d4e0338ba0869f07dc0c7409b9732026a1a6c3a1048e05a21a4c02b13310b3e01082ce8617009c0368ba0861303644cd42f38a7215ea0a7c27f029d0bb601382e485d32e341b642e580da0bba16fc24501d90b76120810c85a70e745da82ac859f00ac43e40e38b6e2de42a5812302190306123849a80bf030402f80e30111017e00780c106b6017a165c42b0c110ac601582b0834f0f5403881a6856b094418342b3873a00ac18142b1873a2e3412b42ad873a13c2152c42d086e0eaa14fc13f01f1021e0438501011504e60ba8179010d04ae09c812a84db0a9c152826d05be0a9c15280c5010d0a760678299873a00ac5c7429783620bc214ac4df09b10a0e5bb836c84e70b2c25b426d81160d8c043426b8342140c0ce4269867a259a132c33d09c903de0bb817501ed02d605a85fa84c313cc25b422d87aa08b212fc3d50655095e067868484670364128821c845706d403140b3845202ca10dc07109cd07ee1ea807116d907e614784ec83eb2e2417f41f3842e136c12084f3097907ae13f83d716f1076e1f08008834f16ec1b7417180de097a040c17101010656037842e82db00a42d9416980560fb20b2c0710ca5053e0698556823f0d6408f414b81ba1a7a03fc01300fd02de01a80b6829300b40c6413d851e17da09dc2cd03d504ce1ff82ac8243100c10d411f86b60bd208ec34303c20d4208bc2d905ca0952089c3e7085a0f92088c1e116ea11e4291856c8207104c157408183f60d5c04040ef80e20f5436940e1873a13ba05dc17902e61b0c31c80910de502e601184ea814713d42564045837e0612004c17302ea04cc00487fb008a11240a887fe811b131c22b407b898e1162022c17302ea04cc00487fb02f2111421d8045067101e6081832a808b2eac22587f0801301e40ba8009008a049c0bc81730242187c230866b06ae07ec28581770c8202e4170843b011a0b7433783e9052e0c2c03d82b510b2118c33180a307720eec33282f30cc1028e0b9817702ea19042208169069208cc30a826104da10fc32e866d094609ca046c07902ea0024022812702f205cc090861f08c219ac1ab81fb0a1605dc32080b902d2120c159866f07d20a5c21c86110b9e0ee41da83bd0cca199c336849704d6196c03d8265085101e6004817502e610d416d8407055e01ea022c17902e6111417580450c4a01e41ab82e30d6901e6004834f00f2133c1de826d01c205cc0ba80450cbe0fac0bc862502d20c2c03d840706a61564051852f011a1aa402184530d31028e004834f00f2133c1de816902e605d4022865f07d60384185807b080e173c2f385f904da05e431286b508de1124176408d8ab2045a03cc0e102e601140048175014601e40468405080e1ac4135807a80f305cc022817500120d3c1dc83b507761abc35886a904d601ec03c844f09a205cc35a80a302f2189421a844508aa1a6402180bb0276179c0ca846d0d5a0c141a2407982e605e431281750cbe01e417986aa814705cc0bc862506ae0d5435a844f0d510236004817302ea011432f83eb02f218941a781690b9e0d341a986110af22ec42ac808d0d6a114422786990d5209a4297408d801205cc0ba80450cbe0fac0bc8625069e02e4170843b08f607ec051848305ba121409e846308ca1aac30680ef0d5e023435182650a5e0bcc354408d82e605d432f829f022201cc046411185c20bac0ed818305e6116a077c17302f218940ba865f05c20bac247816d0d4601cc0ed817b03061a640218269034d028e0b981750cbe0b8421d81770c3a1ae428382dc808b10ec170829b02f205d4004811f0c421184340835703f605cc185807b0a0a028c204834f017205a424283e910b20114267826d077a08cc2e784e30bf211ba022c17902ea188426a8793008a010c33e84550ce5028e0ba817305761222004c009088a) (ReplayFast.packedGroup 6 0x10840b1405980b20f2203ac36300e90afe15082bf01310b9e06a857d16fe129c10a836f091e1362172c0d501a62862170c0d501a6287a0a4c38502910b6e1cd845e818303042e942a39132228c114888e852326bc4dd839b1365095606a82148457036c1c380088433032c1724191805206445d2810c83cb108416682ae83b70a3c11041d7863e0bd20e2c41705ea0d6405d419985ea0cd405d4179945e112c4fc417781aa01bc19f814c801300241ba417585f20bdc19785ec801300240cc417380120e320a4c0090a01014e004805282730024216410780120e2a07bc00903ad039e00481e4818f002415140bb8012147a055c009088d026600482f080f30f4c03c409381ce08aa03ac083018d017656384491599010e19d82b280630e54186400980ea00c40048043086a05e422281770aaa156405d827d038e01741a5809305221ee43da83b90f62130418281fb0a26069a049c8030fee1fcc04987ac812b0cf427440318aaa076a004c031027210d421d855500ea0f7c0e2800880eb155406b852e80bb10d40bc8173088a02aa018c043088210d4173817902e605d4170817700ba00c400b80130f0a155426085190b32203404a83ab001e00bc1c98313073a03dc3d78107028e08fc03a82190fe100c602e8043088210d4173817902e60b8417582db02ee1e6400a87790aaa130428c859900620c8c2e68095075600bc1bd879b00ca0e743ca81a30562095c04c85b70ad6052202ec2e702e605d417082eb05b605dc2aa864500ba1e742e681db01ae15345eb405d84aa19142aa8043088210d4009878d068e076c18b805d0f160eac189839d020e01d21a3c2f706f619142aa825502e605d40bb81db01ae2f5c1118131025e0f3413e834684ab05e40bb83230a2d01760bb817501ae03e41bd8bd7044619142aa800505ce0b6c120825500ba1e343c482130afe2e041b783cd0aad01d60bc81750cf201d43174107808605e40b9817502ee041c30b807508e50d1e3c685e50f110c4e0218441086a0bec1ce83ab02f205cc0ba862700ea199a182c04302f205cc014801d060a06b43c3430580860074011877c8523010c148883f03de2142148c0430806134c1ea884683df0f6420141c3873a17f205dc009086a05cc0ba843b07c203740974093886a10ec1b483d307ba024a052c4af0a35010e34687e7072616bc02187d681230c8c2924077804e2e82021c43502f205cc0ba8445087602943d480430fa60d1c19f87ef0ac202ec1f183dd01be04bc0f78797067218d4345809100ee1bbc0e186e283df05d43ef81791756112c3e440bb888a10ec00480930e82070c09c83388087010c2b087ee808702942af832b0b5215ac1bf87a9086a111417582db017600e401987cd0f021f8c1a581ef0682178c0f081a3008502ee3f787a9086a111416d87e306960abc148834101761faa148c43508760c4c1d283dd0012071c04940bb82f205cc27a84ab07e1029634687e702f205cc3f78561017600dc05380a50fc60cec0ee83270b520dfc1f883050fd502ee0bc87df0d1a1f9c21a8175088a10ec05d829107ba112c1c282f90f922eac19c429180121a343f382e105b6003c2ab8291046a03da2b0c3cd07b20f4c3e287db01be155a2aac0db0aa91536097813104fa0f342a6455f8f5201bc3eb4559819e032c3fb44bf80d612fa05dc43502f205cc2228345014d013605d804c812b1e7c00b88068123024404a86be8aaf05cc0ba81308aab05d40bb838701f115360ba8177044619ec2f24545867a0ed2171c2e300f5076e21a81da8a7306bc0cd40bb86e605aa021c17902ee193431580430dad024e0bc8173012602ea297c43502e605d421d83dd0261148e1a183028807032c20144d3819e134a28bc1bf00c91076066841c81570294055803706890e361c68391088d142e1c9849c8a13067c0ff81a0893f06bc0c341838306127a270c509144a138457b45098a122c141ec8a268a130f541e98a2a8a0f0aac0e4450583a607220dbc1cf036e06121a9c02506a510961cf836c8573145c12b41578572055a126c019084908be126822f04390d3e0c481850446068c1a742df87360b7a259c06d019612ca24ac6c106dd0d761ab8a0513f60f4c4fc4357979e0f641eb8a7284c7098c55f8a0d07b22aaa131c26307ae0f4c5054263892a285a101c35d040506a60d48262815302941ab80a881430a4c0504263839e0612050c2630141140e14781c88a03003c0cc837489ff0e141ba419983320bda24bc49708b90dde0b78bbb04bd066617c819906ed0c6e18d85c108ad134e1eb84028963019c26944af8a8215a218ec1bf06390fa609f808686cb034c25842f380de0fa2040c50b0101027e037809e845700c41154061817a00bc0304297879a09f40a2813683db0f3409b412986ca1722092c0b7006a193c0f681b3052d038e015839d01aa090c25780e30252049417944af848600ac1ce80d5075a1b4c27f84ae88df0354237441d8052107226ac1bf030d11ee23d84d4836b24f40da8892842316842d2857d0a52172c1088b8689ab00b45a7856b05fe13540a444ff8a9a049c08644fb81b22b7a1dcc02b0771038e015839d01c62d1a141c39b05060db42db85bf0ad610ac10885ca89e3090c10982170423088c108818703462dea141c39b05062e1a0f6c25303da)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc1bd832b17762f7a10ec27f042904ce099829b0552062210dc3bf0461081e59884f516650806055838309f904ae09580fc83ff0e7417941fb863214920f1c221054208720edc0b1121d013e00d804e81d30b0c15e82d905aa03a20eac393012e036411a8b53038f09ec07d41c18b3e16e415c41b380e201bc46941a783c60a1c04c419f867e001a0c9c38702e9030e04180c282c309c40b0418f8366132c25d804b08ba06361e083aa814f0a2c0538098825f0d0c23f40ff827604bc09b83fb05e1008e011802901fd008e0118923003e2192011c0250046006c43d40ff80460074433408581f603fc06b808481e703cc11b83c905ed05ce22e84e708ad040e263844f09760b1c08141638466094413a822082c307fc0c981c082b30354199414181a61252091c0250961026e009809a821b033c169410b81a607ea084c0d3034d0406038842e813f009404f40f781aa084a075c2bb02b1038e06c821e815f03740ed40a781b208ba04bc2350a15023606684f080eb03541414073898e12641548460809712ec20c84b68093026407b804783720612021c00f038900fe17a838d011a131c21884ec807b16dc5a780430b6e152c0648021073a01cc0238109028a042c12080d9007e2d3c2b585bf007a003c04b821b05da01242448141015a124c0ee8527031a0c0c18a81a5031d01262db854b019200841ce8073008e04242df803f05de025c09182ed043605140858241169e10ac1b9803d001e038c12a81411292029c0578aaf0096012418a830302fa01d204bc5b70a960324010839d00e6011c084810b01ae00fc5a780970202090c0b14097828a16fc06482ef0b6e2d3c04b407381b2035c01085bf019200fc17785b7073a152c5bf803d00e601a4033806b143224c40758145021a09041218307141503ae00780ea82030324020824307cd03ae05680a701d60db4100404782c2035c01085bf019200fc17785b7169e0e742a58047021a010404b82ed02e5025e1ce81010aee025c4988b49126904065058b49142101065a780210082149a023c16101b2035c01085bf019200fc17785b7169e0e74023810100de2d240cf8a1d048628420cfc5771269040612080d901ae008401e8a190486282c0a085231461011e010839d0b6e2d3c01f85bf0192040412081610ad600f4007821b05da05040cf85270486011c24485f30319067e06b8369001e2524056826302262ad4249827f038e1aca0a0c00f0aee0684284819f11aa079c0d9809903aa050404341738856032410d8123042e124c2bb848882c3036406b80210b7e032401f85b7169e0e742a58145021a09040b08249048e05cc10d82ed09260c1c24441739432058e5a4846482c30084064839d0b6e152c0a2810d0482035c01f800f02e6058c0d082c9060e05820b1c0c9073a16dc2a58145021a090406b85bf02c6285410d8ab282c7035c0b182fb06d212f425b82a506e2106c1e180aa82e70084064839d0b6e152c0a2810d048203642df803f169e149c1218303062a0f7c17b82f501ae058c010833502e6106c25e8463043613ea075c00f06b6176204bc097056501062b5854b0216011c2e2403f8b6e152c0648021073a2d3c02082ad007e04240a2831506062d2400a803d040e03ac03ac34306760bec00782f705ea14945f88301014e01d40c4839f06c7112453c4301801e24f40298948840f005406c8315007a063e19d82fb001e0bdc17a8bf1081e02b405383630402020c0c4843881d7152c5a780210a4e090c103408b801e014a020c0150b6e16fc215856b001e0324020846508a2014c27885b4808316dc010839d01160364020818e8117036400785b7073a005400980eb0b7216ac01e80c900a6297c045854b169e00841808247040f00fc08540eb80a623ba045c00f01160cbc12f805314ed022e00782f505f203ac044808b06ce18f40298a8f03aa04920c7c46d0a220cbc1bb8aae808315ac2a58b4f0042003c2938303008200fc19d818f031a081c12181dd028a051c056895a88270cc403583d316d91036225894c88070d0c19f8b1e873f2a2453a833d14d109a6134897882b310340ac429185220e7c554839d15790e7e1cf83a11545028629a80a087fb0f345ae40658646166426a81bf00c90fc606983d50935093e129824f01310196079806487c708f407e40a9805e02f4054419d807206721f0c245031d0f7e47d833d12010f2e1cd8b8e878f005428743a587fe0a6a1b8c431087a0eaa106c4c7011a117410681c0857f0d0c1584299819e0a6213ac509034209d415f4231870602aa063c0d90462031a1adc35b06ce029a175c5a116fe167c2d582eb06e10e3617b808d06c2041a1c5c38700ad0dd601c81c486df0e1c17b42b9855a0c5415c436d86c60bd2136c39b06d9031e063821c847f09b411f419b8362066a188c23d093d0c3e5d18b6302e10a4e037853e8137019c00d80b1013605aa08fc3c705a10396188859901ca0c3c1df83fd082e047c055428585260a121acc37b065e0d92049c3230b32024c2f741c5970a151c18b81c4869711fc2b185d280c7061c03180f305ed0d1e17a82f706b205ca034c0d300d2004c1d6431388fe0e842d0854307d90b36067848682c70b340b140b9868201bc05c4305889628fa178c41307b90bae005832a84f709ec1e58bbc82c7) (ReplayFast.packedGroup 6 0x58c07281c5007221ec107831700ae14941bd82a302b107b622a849c82c70e2c083805707260b62083c107071607b2083c1070716010c2258011006e25c2083c38b081e03940378025082e06941e3844d02c615c459a83e1020e2cda20bc02507160014461810709690016002818c881f0e2c207859d0389103e1c5837515720d0420780cd1365103e207801b00de0c5c00a82ef0b6213145f1440f81ca0e2c1ba889c83db033422683170a4a277204dc06b0036026c0f684ea88170d042c0437388962ab20f9c37303e50876068821c869f292412cc44b153903a60f483070b1a03a412c40c189ea0302122c449136907de009816c80630cec018411f823e116204fc14707b2027a0c0c87b00262372002c005000209140bf818103ee0f820c3c1d3069d05b60b681a3030e088c20e43ff846e061a071c34103c2038c26843fd889227121f9c14507f507ce1ec84e904fe16b42be84a703e5078e01281e2855f033c1f9407581aa01d20bcc0cf02f1041e08382ae853f035c14f413387fe04ca141c0d30505016e02d85d0836701ac0d943fb81ae14b21f5c44d13710f9e12080ae86fb01c4069837c87bf0bf41bd82b0847308e402c43a7873a090c014833d169209d42d0817d074d0f2600a810a8773033c1dc43c3867a0b4a1e0c33d0baa133417f43bf81ae024203dc597025201ea152c0cf073a0a921dac44b15f10eae191803e874f15f407b4325889621ba131cb7b04c615c41928474874b0064008439f84562bfa0f6c14503d90e5e22583968733112c4534397889a2bb21c6c44d12b90e16225844d167d082e19e820a87070cf4275437f8b6216940b8437d85de16c41054373872a13ba1b8c34117c50db618a820c831b05ac2b58245031a0f821b5c3a1049205a2172c2e505250d9e22588bc86b7131c2278553096d0d660a183590b310cce225897c863b112c56c431b81a60f541f5427386860784139431188960c4218cc44b13b10c462268b2e860b112c226897a8607112c2268b20821704241bd82f9065e042a180c44b12cd0bce22588b685e311344b542eb82120dec02b42e5976e178a16cca83089229fa16bc0cd06990b5606a80cf1335048e12181228593159c4a042bb94da1124534412b81a60dec1b5812a855b03645a942a997462e04154826c8517112c4ac4281889623fa110c37b0b31078e036840a838f11342258b088387112c56841a7889625820cdc44b12e1063e2258afe82c706941e384de82ab112c571410589fe0b24082409182c602440e383750176055450289fb038627da0b1c1c7055a0aea053c251031e058c00781e304420a2c0d3819b014d09c6037833f004e0b4a0e3c281017608ac0e382710896290c51e8a37042228a2138ca0513ee09c44fd404b898e012a169c3930a4a0be418a832f07690b261ca83fc85870cf4174837b05f90a86266810c85030dd4048416381b2058a10fc39d02ed07f61e984ea83870a844ff41b1819e0f4c05c419d819e26520bcc02b038502460488178816b166410f8142812302d40488155836201ce0a8839300e60e9427240b5833a0b0c05d809106d2044c1ae89f501aa02d40fe41118b020cb41bd85a905020bda05aca050946120c26382af13ee27fc0168299067a2e3c1ca83970732113c25d83ef09e60794120875702221b0c22180b502a90b1e19781508587025c15dc1b103f9080e01b81c4833b067410142af81ca0c5c10642ad870a01cc27283a505f10a8614c898c85371b441be428381aa033c4c840b3885602ca139c37f08f50246048817982f227ca048c091038f071c501409184e60a0c14d81b10176093c04883d30a4a0e4c18a82f9065e112c514839b05d6170a048ca2b0542024444642a19446069416f83150a490a6e139809703610a1e0678424812f14941918096850709cc0cec22b033909ce1018a05017607f412789f704e308444ff424f862e14920fec1fd1401084619e8006840708ac4fd41fd889227f20e3c44b148106c62268304833b112c51b418d82fa14320bcc44b141d038e25c856c817702ec14d4085847a2e9c29283c9010902ee071831102f1012e25d804b06e2063405d4107898e00e42a7819d063607f41d381b1038e041c039419d8072151c0ce82030d39071e127809904e6177a02dc23d174e149402d808481c708440e3829b047a0e4c23040c7818e038a0e3c9f9050602444c98a0b13f222240d28211038e2864121828705060836263820d08ba0b5c138804b055e12da143ca0b050e0c5418b8a2501db0e74076421184220a841438a0b146a0ab450c82e500ea039451242ad85420c7410842a193f208442cc83930505084651a82ad054101d61088074855b0a6c5058889003e0a1c04b8a1905ca0ab2042c393010a0be2156ca0b050e0ab40d183e10ae22e8c5c08075144a015c1bd842513250ab65058287030e088c2e5857b169e01d45128317092e015a03ac075055314742e142a58aba147423542a1911227e450581a5003e0a1c51a81c714320f842b7857d0b9608a45198525062a0b7c18b8a24838f27e4141809781b2025c11a8393038d0a6e5198449145d0a1e1158a2c8507113451940a18142084a0ddc237037509ee19783150a8909d61218263805a2e745bd4233889622b2118c0d5091a1244295422f87a60c5c17a8057043f)) (q (ReplayFast.packedGroup 6 0x26941ce800708a229dc0b785b90b560f540388a91065a053c19d81450aed001e01f8a81009629dc4d280cf073a001c4a1833f00de05345484007873a033c5a98a91112e19542db8b4f000e2a3c15a8a530a4e0ccc5444007873a033c32a85b70a9600ac003833b013e294c1248040813f00d40f485770342051416e404b807e2a0452f8a77134a0e74025807b928605dc548404b934a0e7452f80d516a6225c2c48a53048601042db8655152100fe01f804b01b2297452d833d06120acc2cf85ab041610fa025c03f00f62a1c52e8a731342028449f804b149e027c04880af04822dd4187857080970bec05080550146094402582d8814726840158a73067a2a1c17d8a85075e0e8427a860b0ea6024414780fe8143075416c407b81560e7405680a1014601ec14b82b30b3e16ac07b82990416295c4a3809107ce047207bc93d022e088415f407b815602b4067839d005601ec19e82991692167c2d5820b01220a3c057824101ee0fcc0b4407b96a602ac05680a30142033c1ce8a4d14ea01ec0868315041a0d8a03dc3cd06ba04f414780af03f205140ad813504de09040c882a703ba0264281820500f62f02051c0a1015602b4067802b0886028c19e829902ca0f2c52b8091079a0dac0a2813c8147033c1ce8a7d149a092405182a90be1028605580ad01420ad41288297015e0d7414e40ad94c60a6452d40a1815602842c482fb075e110c067839d0242015414b82db14fa0f341ae84f5027a04ec3a940ab815a10bc4cd89ab133e0a8c4cc83d3022224844cf833d134602ac0058444815726ac4cf8b5310f2268c19e83d3088e2e3c2128071072a236c048828f024a05cc19b83350156057422481370206269a092c2f905ea0dec18a81f517bd045e1ad8a4c82230a4c13985a881ef29f454584bf11e102b617d842f1336094402583488143298c530821114b500fe05080c9007e00ac0568a8714e60cf406b809106ba2d8413f80710c1613ac2d685210afa1012056c03f038216ac06b809106ba082c086841b14e900fe064803f14fe2a1c1f28a7306ae099413f809508922d8c54184c7015900fe217803f004e00b44d580210192108c06081b5149900fe4d1842f019226ac4cf803f067a115c49040c1867a07ca056c57f0c0e085c13084da807f003c064820f135616544cf833d07a62e3c1ca844f0756131c01f81e507de12ec18f8577015a045c0b082e28143028408880c1127e29cc037834314e600ac21040c18142044406680f7018104860158299058601bc4a340f7805601cc16484411781028608880c101ee2a1c53980cd0b12293c12180a1012209fc2528094814303dc5a98895150e29cc2c48a4f1016203c047811b14fe0494050839502410286121833d019a010405085a90bfe13dc193846909ad049608d833d150e202c407808f07a204841ca80a0824329fc09085928143090c066804104ea05a41a8857b03e2055c0ef80a1042d03de5a982a1053a0d5c1ae82b30b4215f414e83cd073a023c066812505120a641e78a57048605a410b828501ed0a26449828914990a8619e8b5311260a242c48a4c85130e740668243008215ec2db80f704ae088c248837b08c229e2092c1e9024a0a24283813482e70c842648172822303041078111052e268415089ab1242115c4cf435b927a29d42248a7906da0d6a22bc06f08710ca61e984248223083c5a989a105420ca44d5899f067a0f4c22b809100e2044222bcb5306520cf44d583d3171e0e544d185950243113c08184c703ca04c40908466888f0cf4222c44905a6269a212c06b002613aa052c06701490306060842e852f0cf41a1893c818303045438a8514e60cf418940c185f60ebc107839d0886091c212825b01820d7408987128183083c12d8443073a03340608a7d14ae0cf414e836b052e0d2a060c24705f60ebc27a80c10e2e09f407f4443952a0a6453d4425888616242124443819a00ac1a1831314fa110603782c286fb0cf41be42db85b61092132ca87150a0994539443b87ae09fc23e44398b0210d61bd8174885f26844d489ab0422267a212c425127910b61ea8b5c81830e8406042d584fe12ca150c2d514ba03344d0421b863e086a0ffc3d503fd01e61ce80cf07a60a8403c44258422251a210c2d305b10f0617785a50b620f0213dc38705f209ec17b423f853e09dc11f40a58026029220ec35901210b0e1ce82c28837112418a852514f110662a08b990b3e16a40b8441783ba0682207c2e70b590f862be821c87bf0e741ef41d98b7607621adc34303c2161c1ad859f09e612a21e3c44914a10d262ca89a28667112418a820d15190ca6010802b10f10a8e016834880730d0c0368470800b001401c81630546005400f803100de071401b83328063035417785bf0b62163c02b832f06f600c2151c04301ca0a8c0378b5f10e90a8e07288d1050f035411740058072058c06a80050546069400f83e10ae22e040e2803700ae0dec1438bdf125d0a8e0b18039000a03940e28037064905662d7832a800b03540378025000900e601c80e506ea229400a8163038a035400c80370b1e015c4a8832f06f601bc17785bf0b6200c61338031065100e60ac81c5003200e401b801502c6015c1bd858f065e0c5c06a82a3089a14944a742a380de0bbc2ae85b1072a2f8c19d830c82b3) (ReplayFast.packedGroup 6 0xe400a8003000200fe169803e80ef00e4027c01505e500e6027828b0456027c01c804f00ee14dc05b808300ce0a02041c44b15c6045c4e04077872e013e1158077009e027c040c44b12e225e44bf8299124d01de180804f8456027c0278271032e027c0278271013e013c039844b163e27441ce8343056616842a18b2507da2c8a036c403059a2742027c305009e027c0c98302809f0c14226809f089604740558311043e2c8201fc44d009d00e601c803f002a0e6201fc0910072027c01f8869004201b44aa807100ee255c4ad80a5020901de434802101a602a44ad406d80720e3201fc039013e00fc115806d01a609c456b406d85da16c403680bd06362ba2036c2fb0ce22b5c03682cd137d00fe01c803f019611344e2403f813e113417685b115ba02f457a403980720054192822b013e024401c803f002a0064041801500060d0c226804f05a60bca027c44b118d00e601c8077045600e404f8095007200fc04f801901a21134040844b009e259426783c2809f02a44b34039812208ac04f80d1061615fc01f801900da00e400780b90a4a0e4c18a8175165209fc10e822302fa03ec074810f009e22d205cc019071e16c42d2806d089a05c458c811713a900e601f809f01220d0c00c80d100da00e418a852506de11342258b2f059a278a04ac92912e60ee44b4408192d625d41dc892a807f027c01f8015010221c404f803f010202440a98015010722e445f81ff1105020600a80030002054c041886b067a0202041c343002a000c000808186ce0bcc1698082807f00fc0484077889624ca01fc03f00da01c4180403f813e02e403b803f02a621c4010827f01a20eb417783b10afa2dfc2d8821d044625a44b9810901de0254095403f80ee054c0758081004221b401f807310e902061c982f9065e149418a854512ca01cc01f896c80ef09fc068807705da15fc2d8821d042e02f411282270482020406f822b162d037e23789d28103009c0b58b9900ee176c2258417010102e604f80df017225bc07b897704f6261207bc3b9125d03ae06882f1089a21cc4ba80210151037e04f80df02a603ac1c982f9065e0ecc59440eb889a2cac18d8b3a81bf03440138039062a0dbc01380d100720c54292844d119e2cac1f88b3a817b0cfc2744081804e0d0c23b8479013a13e404040b9804e008443b40a980e20f541c140a18686028204fc09301520dd444880b90a6e02f453380df0026027c47640df81520dd405180a906ea2964448893b0b16299405e8a67133a0334037851b0b562d941b840bd81520dd452c893b1122299405c853714e202f400988ed016e0aea05ec0bd014502e6054837514e2299452c893b13ee09fc1ec899d028e07bc2908341014502a61ba80a9038502de1c985250bea08e414f40a986ea069c11580a8813f04fc0a4809e81530dd4054809306ea037c226844b076a02dc00a88ac816f01bc05c801b05de16c407580b716060b1c5f140eb80de006c17785b107a612b419582c7161d02e645588af07a602e443f40e980da146c2ad83d701d204ac2fe40e980da076205ec0d50959013600d80670162013205bc40712bd02a606680d51391028e0308a6a8097012c00340958192097c1ea851481070f7c0554035919627a400a8178802f00ac16140078b12036400380170146055400380170146058c0cb4017800e044400b800702a9005e0038111002e025409080070222162413f81e9000e032401a830701d209ac12082bd058a085c0e48577035a15fc041833b16c611340a884e91631029606483c0812b001c0888589012a005c58e807116722c1419e8ae901922cf44ef802b07420d341a5812716b9025600384270b11005e225844d00e62cba003c00700861622003c58901b2001c00b81c3000e162400b80df012a0f4c1df807104fe04d411480a9014a138c05b809300e622c205bc093116502a613f80c9139a0e4c17c832f020210a42d64095800e005c1da405f8c060a5200bc0070242005c02f831d026e0a64052813a80bf2bcc570833d041616a45a782b3138d005e09080070b12005c1eb827f00be01c409a8229044a01e41eb807104fe04d411180c9011e062c04a89e9072614940f680b6812b01c413f83d7042202542d683b10afa129c096821709b60adc07584330495017e0908017000e017c1ce81eb04820c1a02fc9d3007e049200bc1210236001c0f4858901ee01c408f839d00560ee42168017002a247446680bd16ce02a40d6805f02be0d1209dc0931151001e2c480c9000e035c52c8a7101222674270827f09c629bc183807314d20904536821705960a5209bc09310fa0b3c1e440a5802a029209ac2550bca15fc1bd8b6302b104964eb844d00e62752090c3bf0b11047e22589e6823b11342258b42822f00ac15240a381462972088c00714cd040e06789c681ef112c59240df88962c32057c33d059902b608f845a8157113422589e2814b007408540a382c629ca050c01b0149027e1c3823f16dd01ee1d083ec8013037c004838100f60de41ed8201066a075a03dc3a304360662030c22b000d012e01a8152807f035421d4007800e036401f8a8114be29dc4d2839d00f600fc52f89a51502001c0258a5304860e7453b80c9152201e41e9865500d6098c086803d11de068c18a8061112d012e01f8a8114be))) (q (q (ReplayFast.packedGroup 6 0x149418a8151065e0f4c0468097089601cc04f408d805a023204ec09502a20cbc2928315012e093c2258b0d005a1514038806b012214dc05b8903074e239204ac525062a025c1c9809507a6093c2258b07021a220c4e181a500e60b7c4f5409595e623344f68243034a015c0768b10811b0cf417f8b59064d01260ba897e806b028c04e801b015e00d4072844d015201240468b5301ae1072046c44d012a0a6404640959256273404a89c4809301241ac848516a500d6225844d015200d41c28305040602ac14c8b08815f006c06c80af16a61134054804901ca02ca024c98113d201bc02440af81b2006c0578b5f01520e14059c0ab0532071a057c01b015202d401ac3d3089a01bc01a82930b6214a42f181a502fe06c4442403587a627a401a8093161d028e181801a814318144e740658896019204fc3930b32015c4568b0b15a2007c00a80d5031a042c0358091014a241204ec311003502362a8859906f6027c5ef806f0b7e254c49280b312c5019645b8ad91646069416f4049819e027a020c243008215ec2db82130922095a017c0d30339006e032800b00c229a2005c01b014203bc005802f013a009410180c70b8e00b40758049089227744608243030e243c031c06b03ed012606680de805f032c005c0c7009202bc051800b004b06fc191802f00c5002e00580251786035422489d511760e7412180410af616dc0468b950571002e06e8283018600b400580750892038c05e807900d601c447440e3805a061c12189e913de03044cb400b889227140058a1e81870a0c0748449139a22c401480c281bb074401c85370032037407180d5089203cc05e8079053201ac48d40bd91c602f444240f38bd6074c0dc813881c711244e2829915e1037629b801901d2035422489cd1162030e12180bd030e241a051c0c7009202bc0c58045007614dc05140af8412080c02b80870892080c4b5895d11b201ac14340a38146030c224893712ba0b8403a898701822602051c44912c5012606380f30146038c06e802d009202bc1ce8449148e2bd42998376815f11244f8404981ae01245a9844913e2233c48f8b4500d6004c05740f38406028a06fc44913b9012606b8b53007204fc1e28223047603cc024829f02b60dec1fd813104fa0f342f280de819711244ba40c3889225aa051c4491311028603280a100e60444061806114ca267453782af0145030e0308a70814301842b280658406000a012c44915f5006e047800301de019400d802501860274047800301de03540478003008a11240658b2715f622ec48581e10141032e047845303a6088c0658b2715f602ec139857b0439030e0638bc2804b006c07780c7011e011418b80570b1e0dec1c88bc3010e046419c834706c20c3434e839503460094133809d88922c62012c5bf0a52178c01240878bd6114c0e981b901ea021a012c449164d006e03280ef018e023c022801b01860cfc20c844906fe14a421580fb012a23040128a3901a20bb410e80130446114c487402580de009429b8b3503c2093404e81d303b5025603780d5012903ee19f806f15ce0f4c19685a904e62bc2061c0e90b8e009406a83d3089222c405e89070bd6068c1728b0e817b004c209401b80de023c0228025017a0a1c00d8243019a11240b681871182004c487401b8892006a05ec06f01d608bc06783fc80cb019407780dc80cb031c05e4045828601140618064817b01bc0778025017a112459d8b13067e05d41bd82b113e103de0e980ca817b03bc10480bd01be112459d88cf13e200c41218013030e247a077c3930a4a17440a8823d08aa04cc25040eb88922b9a074c44915a9038e2248b1281bf112457a40dd88922caa065c18503720fa205ec0b915d203344ef40b981aa040a026c013009902d618282c881530474549400582f60012053c17b020d013e1c5859c8097001c52740018096000201cc1bd07fd001e003800080370e2c4ee400380c2000c49d824f0592000e11580610006299c1278039000700040538a4d0002029c027800314ae01841e9806f149605440fd832f111e0cac00d85ad0b620ec4177801311d60294048809713320b54524400381a603544f980031491029e053804f00c229ac5328a71012e2964071807314dd029e127804e814b02dc29b409f87a602d2027ca931782013c04f8081019e269a04fc4490102033c4d14093819e08ba040c06f045d01b61a08424809f018415d403f80de025201cc22b05b1002e038807880030004030803906ea025c15d400184560002001c23503f1000604f800b01260054192801500060004027833f007d002e005809f03360bec02a8039014e01b418c80dd051e03fc17d83af08962cb4598820708060eda036c091063208642d285b100da2c5c0978b1a80db0cfc05e847f1679002e04f82fb0072029c04f800b00da262c4c1896d053224b2036c44b164601bc19f82cd08962792005c09f0016112c04089668017027c22580a50016033c4f3819f00d902961cd8195004e0e6c17d80550072100c58f8b2507962e2c27a83af079a02443a981e50279027e04f8375002a024c119409f813e0dd40d3409f86ea063c1ba844b160e2c3457c81b11395025619f843881070cfc013839b086a0ba201cc09f0072018203bc39d0a9100e60498039002a0c9404f8077067e) (ReplayFast.packedGroup 6 0x1c4d8402b80560144029402b81ae014c005803105f6263c4db803506b200aa029c00b0062032406c804100c2003c02983bc8063002c01d803080a30da400f403b801e014c000400780a6001a00fc08b000d00662248aa7003e2a8c00c8607174e08f42e883d909b2137422988f306620d941bd818280332d8c5c08018805f1124560402d84f21162015c02d0055003654b800d141100ae015853c80532adc011c44901de0022010c1cd156d006e2248ab6802308ac09f80d7004600a41c8801107f604c4146801b07b9004601180d7002208ac09f8021051a059c00dc431005e2eac2f5801b018900be011800300520e4c005822b000e009a014c0d700220a7c2fa827700b20bda011c0a501ae1624005800916be00a4226804c804304fc06b84c307f610541ee843707ea0fdc14f808900a218ea00ec0930045002602a8009007e01bc0108aa707162aec4dc8093159900264dc8203154e00ac02a800911f201ac5648ac3066215142c28315073a0bdc1c38aba8013080c553805515920024509822b15760d6401d80348013080c5538ac900aa0cf400e8aa1159a00bc55d89b906260024565402f853226e200ec9b9159a0084553838b15760154067801d010200fa00ec021154e00740178a12804308ac55d89b9159a015414c8ac8803b008400e8aa68043031c52a8063114600541158abb00aa00841be8ac8803b031c52a8063114600541158abb00aa26e400e82ea80c708ac55d805513722ea41568033007e07fc5534057889a0f1a02ac05515621124556405581de0dcc526404d80c2292a024c43d05a218fa01fc03f081a03bc001403f807e2532021c0430081011e2248a0e808b2a942248aa68087010c06880d51419010e50380d3153500c64d7802380862d7c07283170062008c4d8403190f600540c082f7010e2662011c9b701ca008c491887b071626cc03783f10062263c4d6814b012e0fac4cc4041800a05ec000403f8892253a013c44d08962b0a002c027000900ee01088a2804f11342258073158500160bd800104b205ec0008027000a11341278ab0804f05ec000844b158a112c0bd8001154a112c0bd80011582112c0bd8001155a112c226817b00020cf4013808f04b608ac148803b0afe00fc4dc8abb048e0c4c16b834b053a03841098409050900fe1d78291067a05441c98525007e0bf41af82170e1201c413e83450122107c20882c0804f0cf4115894d00de009c04182d3157500fe12389b480770cf45d18b810b361b144d9887b044209b201ac33d041616a42d68b4f16fe0bfc28e822c804b0094022402d805a175a017c03701e1007e1c48ba70ba2045400f818305560fe2014c1d3027e02fc0e886590271007e06d838907c5006e0e881b70376026200cc25f0a2608b2005c22b0015003608084810439002e00d80ef0036031c00d800d03a205ec0058039004a006458a89d915c622f401480cd0486061c031890c803300941018019005e019c4568ad11396007c121818700c62412017c02d005e2bbc5a089e70172090c161818700d62462017c02d01ce009401d803501e61414017827d007e27044f0899500ea03044f2403f87a60a6434a8aea807701ac03c888113822784009833d01aa07f201ac8e10532245200ccad9164222dc57c89d101aa0e74020400d801a006c02280c702f6002c58a897115c60064043805702ea0e7a00cc06f117a2434009816d13b1003600d8045018e07440bd800b04ba0034229808701ee088c17c805705ee044c1978055062a006457c8a2912c22c2458384e106820d942458758803300640248b24803300644b3897907a6023200cc065080600fc2c38ad901760f842d0400d8036074401c80c7008e0264022817b0016003406b8537051a006401a803b00ce013459288c912fe2d041a0801301350136026896712c201ac117406781aa033c4e0404d80ce0134117809515b22c7c4e880130245013657c88ad160e0f4c036403b9212235c47f8919120a01bc14340358a6e062c17d803a801b006c063817b00160194006832f05ea0be42c7831506f600d457c8b0d12c22c1c0d9840a806b0d5403d89e6801b006c02280c702f6002c0348035001a2c94464897f1682290c00983f0801b0194022800d039601341d48094809b259c4b081b3045d00360228189044606140d1818b00460254009800d12ce042c499400d80260194033804d01620d4c00682ef062a15c42bf853b0b7e0bdc2f1807d06f62bac0a08a3c812b21bc4568881116e019c049403580d2019401a8b2511922d040d98013053500d60168065006a072c0c281a3012a00fc05d88b7163e004c0f1409592ce09a4194886e80f7274401f892680d3242448b88ff1232239c12f83d304fe103a023c1cf008d00d6032803512f62564437893304fe0f5c173806880cb03540698a1a806b0ea446388c5114e222c13f83d704620854139857a803701ec01a83930036019404a85991169025629283150726069403980571636028457b4065872616641278525062a025c0398065076901ee01a83930b32006c01a809502a20cbc2928315012e0e4c04e805708962bfc016833d0a8a0bfc038806b0b4202442a18537016e244c47e88df00e601ec488409d8a4a0c5404b88bf15ca276c0d280a7160218140398b36812b0e4c2cc8095013a)) (q (ReplayFast.packedGroup 4 0x540678055006e00fc037822f001d005600a832f0b1e001a00ac055001a001c115804b005200cc02789b3113a003c00a802b141a00641b88ab8803308ac2d3853b0032008403f402b820208642d84029838a001a00ec22b005100361158029001e01540038203007e01bc00e4007808a14940a8839306be001c00885370672100401682390055001e1158aa3008a025c54b8151065e0154504807106ca0ddc12f800f0b5a003413f83b10446001c095402d800e03e2015c00701f9008e0d5802c800b0014026401f800e0e9200cc01111e900161078004802f033c00b40038b46023c001400f80562b1c2258a56800f003c0e2800b0076010c00c80071496009444d400781ae00ec00580530012001c0128056800f006401d800b00a6002401c8023003e001c443889f00ee09fc1eb805f0b71006601d800b00a6002401c801f000e006401e807708920eea00cc0510076002c01c800f038a008c06b8a0904fe2a9400c805480a703bc028c043001e0714005803b009900e601d800b0086295c015c03900560172021c00b01b203240204023804600ec06c800b069d008e01d800b01b2008c54e4031889223da00fc0db003d006e00d8008803f007c018800b0052012a018c0d7003e036400580428057016c0424007801e014c1b4800b0056) (ReplayFast.packedGroup 3 0xb0006000424f8001047a08dc00181a9047602640f386570a72094c00240018002000a002c005035e02b409480490b9100160118279025218fa001c0070012001400182fb009a010406a8530800f03bc0034005800a002604b8006800b08ac54d801d00060bec11589b3019a0012003c22b0036002400380470006015400f8035005d001e004800300aa001c035800d002e0912006c007001e004c013800d004a2282007c009000e01540358003001e0f4c0bc8244801b000c17d804c800f004401880088007001c00680290006112c4da80070052)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17372 : (runProg 6 (evenMask 217) (s17372,get4 s17372 0) p17372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h50 h69 h74 h75 h85 h98 h116 h117 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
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
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s17372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6340,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1235 96),Z7408,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2389 112),Z3868⟩,⟨⟨Z287,(R (R Z6774 u75 75) u118 118),Z287,Z287⟩,⟨(R Z1487 u21 21),(R Z7548 u119 119),(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R (R Z2890 u118 118) u119 119),Z5144⟩,⟨⟨Z518,(R Z6988 u119 119),Z518,Z518⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7778 u119 119),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R (R Z3261 u119 119) u125 125),Z5630⟩,⟨⟨(R u50 Z903 50),(R Z7167 u119 119),(R u50 Z903 50),(R u50 Z903 50)⟩,(R u98 Z2164 98),Z3561,(R Z5966 u75 75)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6444,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1306 u81 81) u121 121),Z7442,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u112 Z2437 112),Z4757⟩,⟨⟨Z332,(R Z6814 u119 119),Z332,Z332⟩,⟨(R u96 Z1546 96),Z7585,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2998 u114 114),Z5230⟩,⟨⟨Z628,(R Z7054 u75 75),Z628,Z628⟩,⟨(R u116 (R u98 Z1858 98) 116),(R (R Z7809 u101 101) u118 118),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,Z3324,Z5724⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z7313 u75 75),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,Z2209,Z3647,Z6074⟩⟩,⟨⟨⟨Z157,(R Z6604 u101 101),Z157,Z157⟩,⟨Z1360,(R Z7481 u118 118),Z1360,Z1360⟩,(R u112 Z2483 112),Z4904⟩,⟨⟨Z392,Z6866,Z392,Z392⟩,⟨(R u96 Z1601 96),(R (R Z7623 u118 118) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3075,Z5284⟩,⟨⟨(R u74 Z714 74),(R Z7090 u118 118),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1993,(R (R (R Z7845 u118 118) u119 119) u125 125),Z1993,Z1993⟩,Z3385,Z5791⟩,⟨⟨Z1036,(R (R Z7348 u75 75) u118 118),Z1036,Z1036⟩,(R u112 Z2273 112),Z3708,(R Z6166 u125 125)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z6710 u125 125),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1419 32),Z7520,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u50 Z2745 50),Z5063⟩,⟨⟨(R u65 Z452 65),(R (R Z6927 u75 75) u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1650 96),(R (R Z7711 u101 101) u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3175,Z5459⟩,⟨⟨(R Z771 u75 75),(R Z7140 u118 118),(R Z771 u75 75),(R Z771 u75 75)⟩,(R u112 Z2070 112),Z3454,Z5837⟩,⟨⟨Z1167,(R (R (R Z7388 u75 75) u118 118) u119 119),Z1167,Z1167⟩,(R Z2344 u125 125),Z3828,(R (R Z6276 u75 75) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6368,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z1242 96),Z7414,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2405 48),Z3872⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z6785 u101 101),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u85 Z1500 85),(R (R Z7557 u118 118) u119 119),(R u85 Z1500 85),(R u85 Z1500 85)⟩,Z2959,Z5152⟩,⟨⟨Z534,(R (R Z7011 u101 101) u118 118),Z534,Z534⟩,⟨Z1800,(R Z7788 u118 118),Z1800,Z1800⟩,(R u48 (R u32 Z3283 32) 48),Z5681⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7171 u125 125),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u74 Z2172 74),Z3589,Z5986⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6516 u118 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1316,(R Z7456 u118 118),Z1316,Z1316⟩,(R u48 Z2467 48),Z4779⟩,⟨⟨(R Z349 u69 69),(R Z6835 u119 119),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1558 96),Z7603,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z3009,Z5258⟩,⟨⟨Z638,(R (R Z7064 u75 75) u119 119),Z638,Z638⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z7814 u101 101) u119 119) u125 125),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3328,Z5731⟩,⟨⟨Z1016,(R Z7318 u75 75),Z1016,Z1016⟩,Z2236,Z3663,(R Z6106 u75 75)⟩⟩,⟨⟨⟨Z162,(R (R Z6628 u101 101) u125 125),Z162,Z162⟩,⟨Z1380,Z7490,Z1380,Z1380⟩,(R u50 (R u49 Z2527 49) 50),Z4926⟩,⟨⟨Z406,(R (R Z6877 u118 118) u125 125),Z406,Z406⟩,⟨(R u96 Z1606 96),(R Z7627 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u116 Z3086 116),Z5298⟩,⟨⟨Z736,(R Z7099 u101 101),Z736,Z736⟩,(R (R Z2026 u101 101) u119 119),Z3397,Z5816⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7363 u75 75),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u112 Z2286 112),Z3759,(R Z6238 u75 75)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6737,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1430 32),(R Z7534 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u50 Z2751 50),Z5068⟩,⟨⟨(R u74 Z491 74),Z6943,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1654 96),(R Z7717 u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3182,Z5505⟩,⟨⟨Z777,(R (R Z7148 u101 101) u119 119),Z777,Z777⟩,Z2083,Z3467,Z5859⟩,⟨⟨(R u85 Z1186 85),(R (R Z7392 u75 75) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u48 Z2351 48),Z3832,(R Z6284 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R Z6384 u118 118),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1255,(R Z7419 u119 119),Z1255,Z1255⟩,(R u112 Z2429 112),Z3878⟩,⟨⟨Z308,Z6797,Z308,Z308⟩,⟨(R Z1515 u125 125),(R (R Z7563 u119 119) u125 125),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u50 Z2966 50),Z5184⟩,⟨⟨Z573,Z7020,Z573,Z573⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7793 u119 119) u125 125),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u112 (R u96 Z3309 96) 112),Z5692⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7296 u75 75),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R u98 (R u74 Z2180 74) 98),Z3615,Z6020⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6572 u101 101),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u74 Z1341 74),(R (R Z7464 u101 101) u119 119),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u112 Z2474 112),Z4848⟩,⟨⟨Z354,Z6853,Z354,Z354⟩,⟨(R u32 Z1573 32),(R Z7609 u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z3032,Z5262⟩,⟨⟨(R Z666 u69 69),(R Z7074 u101 101),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1934,(R Z7825 u118 118),Z1934,Z1934⟩,Z3337,Z5742⟩,⟨⟨(R u116 Z1022 116),(R (R Z7324 u75 75) u101 101),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z2240 u75 75),Z3670,Z6134⟩⟩,⟨⟨⟨Z172,(R Z6650 u125 125),Z172,Z172⟩,⟨Z1401,(R Z7496 u118 118),Z1401,Z1401⟩,(R u116 Z2672 116),Z5007⟩,⟨⟨(R u1 Z423 1),(R Z6883 u125 125),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1633 32),(R Z7700 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z3109,Z5306⟩,⟨⟨Z741,Z7105,Z741,Z741⟩,(R u48 Z2039 48),Z3433,Z5826⟩,⟨⟨(R u85 Z1126 85),(R (R (R Z7372 u75 75) u101 101) u118 118),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2309,Z3763,(R Z6252 u75 75)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6744 u119 119),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1444 96),(R Z7538 u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2797,Z5072⟩,⟨⟨(R u74 Z498 74),(R Z6958 u125 125),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1658 96),(R Z7727 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z3210 u118 118),Z5560⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7153 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z2109 u33 33) u57 57),Z3505,Z5871⟩,⟨⟨(R u32 Z1206 32),(R (R Z7396 u75 75) u125 125),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2362 48),Z3856,Z6294⟩⟩⟩,⟨⟨⟨⟨Z88,Z6424,Z88,Z88⟩,⟨Z1281,(R Z7436 u101 101),Z1281,Z1281⟩,(R u112 Z2433 112),Z3885⟩,⟨⟨Z320,Z6807,Z320,Z320⟩,⟨(R u32 Z1531 32),(R Z7580 u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2993 u114 114) u121 121),Z5197⟩,⟨⟨(R Z616 u75 75),(R (R Z7030 u118 118) u125 125),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u98 Z1848 98),(R Z7800 u101 101),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3320,Z5704⟩,⟨⟨Z979,(R Z7307 u75 75),Z979,Z979⟩,Z2200,Z3619,Z6046⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6592,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u74 Z1349 74),Z7471,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2479 112),Z4878⟩,⟨⟨Z378,(R (R Z6859 u101 101) u119 119),Z378,Z378⟩,⟨(R u32 Z1580 32),(R Z7614 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z3048 u121 121),Z5266⟩,⟨⟨Z671,Z7082,Z671,Z671⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z7829 u119 119) u125 125),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3352,Z5746⟩,⟨⟨(R u116 Z1028 116),(R Z7329 u75 75),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u48 Z2255 48),Z3701,Z6142⟩⟩,⟨⟨⟨Z176,(R (R Z6686 u118 118) u125 125),Z176,Z176⟩,⟨(R Z1409 u75 75),Z7513,(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5058⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z6898,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1645 96),(R (R Z7707 u101 101) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z3130 u53 53) u57 57),Z5362⟩,⟨⟨Z749,(R Z7123 u118 118),Z749,Z749⟩,(R u112 Z2058 112),Z3439,Z5830⟩,⟨⟨Z1138,(R (R Z7378 u75 75) u118 118),Z1138,Z1138⟩,Z2315,Z3823,(R (R Z6264 u75 75) u101 101)⟩⟩,⟨⟨⟨Z262,(R Z6765 u75 75),Z262,Z262⟩,⟨(R u96 Z1452 96),(R Z7543 u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2813 u51 51) u53 53),Z5132⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z6968,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7771 u101 101) u118 118),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,Z3226,Z5586⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7163 u118 118) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2135 u97 97) u121 121),Z3514,Z5954⟩,⟨⟨(R u32 Z1218 32),(R Z7403 u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2377 112),Z3863,Z6324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6346 u125 125),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1236 96),Z7409,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2390 112),Z3869⟩,⟨⟨Z289,(R (R Z6775 u75 75) u119 119),Z289,Z289⟩,⟨(R Z1488 u21 21),Z7549,(R Z1488 u21 21),(R Z1488 u21 21)⟩,Z2946,Z5145⟩,⟨⟨Z519,(R Z6991 u125 125),Z519,Z519⟩,⟨(R (R Z1791 u33 33) u51 51),Z7779,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3264,Z5649⟩,⟨⟨Z920,(R Z7168 u119 119),Z920,Z920⟩,(R u98 Z2167 98),Z3564,(R Z5968 u75 75)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6448 u125 125),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,(R Z7443 u125 125),Z1307,Z1307⟩,(R u48 Z2457 48),Z4763⟩,⟨⟨Z333,Z6815,Z333,Z333⟩,⟨(R u96 Z1547 96),Z7598,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2999,Z5236⟩,⟨⟨Z632,(R Z7055 u75 75),Z632,Z632⟩,⟨(R u116 (R u98 Z1860 98) 116),(R (R Z7810 u101 101) u118 118),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z3325,Z5726⟩,⟨⟨Z989,(R (R Z7315 u75 75) u118 118),Z989,Z989⟩,Z2227,Z3649,Z6076⟩⟩,⟨⟨⟨Z158,(R (R Z6616 u101 101) u119 119),Z158,Z158⟩,⟨Z1374,(R (R Z7482 u118 118) u125 125),Z1374,Z1374⟩,(R u112 Z2484 112),Z4910⟩,⟨⟨Z403,Z6867,Z403,Z403⟩,⟨(R u96 Z1603 96),(R Z7624 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z3077 u52 52),Z5287⟩,⟨⟨Z721,(R Z7091 u119 119),Z721,Z721⟩,⟨Z1996,(R (R Z7847 u118 118) u125 125),Z1996,Z1996⟩,Z3393,Z5801⟩,⟨⟨(R u85 Z1070 85),(R (R Z7349 u75 75) u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2274 112),Z3710,(R Z6168 u125 125)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z6712 u125 125),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1424 32),(R Z7521 u125 125),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2748,Z5064⟩,⟨⟨(R u74 Z486 74),(R Z6929 u75 75),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1651 96),(R Z7713 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3176,Z5473⟩,⟨⟨(R Z773 u75 75),Z7142,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u112 Z2071 112),Z3456,Z5849⟩,⟨⟨(R u85 Z1175 85),(R (R Z7389 u75 75) u118 118),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R (R Z2345 u101 101) u125 125),Z3829,(R (R Z6278 u75 75) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6373,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z1244 96),(R Z7415 u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2407 48),Z3874⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z6788 u118 118),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1503 85),(R (R Z7560 u118 118) u125 125),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u50 Z2963 50),Z5157⟩,⟨⟨Z536,(R Z7013 u101 101),Z536,Z536⟩,⟨Z1809,(R Z7789 u118 118),Z1809,Z1809⟩,(R u48 (R u32 Z3284 32) 48),Z5683⟩,⟨⟨Z936,(R Z7172 u125 125),Z936,Z936⟩,(R u98 Z2176 98),Z3595,Z5994⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6520 u119 119),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1330 u10 10),(R Z7460 u125 125),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2471 48),Z4818⟩,⟨⟨(R Z350 u69 69),Z6849,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1559 96),(R Z7605 u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z3018,Z5259⟩,⟨⟨Z643,(R Z7065 u75 75),Z643,Z643⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7816 u101 101) u125 125),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3331,Z5733⟩,⟨⟨Z1017,(R (R Z7319 u75 75) u125 125),Z1017,Z1017⟩,(R Z2237 u75 75),Z3665,(R Z6108 u75 75)⟩⟩,⟨⟨⟨Z163,(R Z6640 u119 119),Z163,Z163⟩,⟨Z1385,Z7492,Z1385,Z1385⟩,(R u50 (R u49 Z2529 49) 50),Z4932⟩,⟨⟨(R u1 Z417 1),(R Z6878 u119 119),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1607 96),Z7630,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u116 Z3087 116),Z5303⟩,⟨⟨Z737,Z7100,Z737,Z737⟩,(R (R Z2027 u101 101) u119 119),Z3424,Z5823⟩,⟨⟨Z1095,(R (R Z7365 u75 75) u118 118),Z1095,Z1095⟩,(R u112 Z2287 112),Z3760,(R Z6240 u75 75)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6740 u101 101),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1431 32),(R Z7535 u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2754,Z5069⟩,⟨⟨(R u74 Z492 74),Z6946,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1655 96),(R (R Z7723 u118 118) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3184,Z5508⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7149 u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2084,Z3500,Z5862⟩,⟨⟨(R u85 Z1188 85),(R (R Z7393 u75 75) u119 119),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u48 Z2352 48),Z3852,(R Z6286 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6388 u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1278 u17 17) u57 57),Z7420,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u112 Z2430 112),Z3879⟩,⟨⟨Z309,(R Z6798 u101 101),Z309,Z309⟩,⟨(R u32 Z1520 32),(R Z7565 u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2984,Z5185⟩,⟨⟨(R Z588 u10 10),(R Z7021 u125 125),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7795 u125 125),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u112 (R u96 Z3310 96) 112),Z5693⟩,⟨⟨Z967,(R (R Z7299 u75 75) u101 101),Z967,Z967⟩,(R u98 (R u74 Z2182 74) 98),Z3616,(R Z6026 u125 125)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6576,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1342,(R Z7465 u101 101),Z1342,Z1342⟩,(R u112 Z2475 112),Z4854⟩,⟨⟨Z374,Z6854,Z374,Z374⟩,⟨(R u32 Z1575 32),(R Z7610 u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3035,Z5263⟩,⟨⟨(R Z668 u69 69),(R Z7077 u118 118),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1950 u34 34),(R (R Z7826 u118 118) u125 125),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3339,Z5743⟩,⟨⟨(R u116 Z1024 116),(R Z7325 u75 75),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R Z2241 u75 75),Z3672,Z6136⟩⟩,⟨⟨⟨Z173,(R Z6652 u125 125),Z173,Z173⟩,⟨Z1404,(R Z7497 u119 119),Z1404,Z1404⟩,(R u116 Z2673 116),Z5028⟩,⟨⟨(R u1 Z424 1),Z6886,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1642 32),(R Z7701 u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3115,Z5309⟩,⟨⟨Z742,Z7119,Z742,Z742⟩,(R u48 Z2044 48),Z3434,Z5827⟩,⟨⟨(R u85 Z1127 85),(R (R (R Z7373 u75 75) u101 101) u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2312,Z3764,(R Z6258 u75 75)⟩⟩,⟨⟨⟨Z247,Z6745,Z247,Z247⟩,⟨(R u96 Z1446 96),(R Z7539 u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2807,Z5077⟩,⟨⟨(R u74 Z501 74),Z6962,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u98 Z1749 98),(R (R Z7729 u119 119) u125 125),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z3211,Z5561⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7154 u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2113,Z3506,Z5872⟩,⟨⟨(R u32 Z1209 32),Z7398,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2364 48),Z3859,(R Z6318 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6432 u118 118),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1286,(R Z7439 u118 118),Z1286,Z1286⟩,(R u112 Z2434 112),Z3886⟩,⟨⟨Z322,Z6809,Z322,Z322⟩,⟨(R u32 Z1532 32),Z7581,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2994 u114 114) u121 121),Z5203⟩,⟨⟨Z618,(R Z7031 u119 119),Z618,Z618⟩,⟨(R u116 Z1850 116),(R Z7801 u101 101),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3321,Z5706⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7309 u75 75),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z2203,Z3620,Z6050⟩⟩,⟨⟨⟨(R Z139 u75 75),Z6596,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u74 Z1350 74),(R Z7473 u125 125),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2480 112),Z4882⟩,⟨⟨Z379,(R Z6860 u101 101),Z379,Z379⟩,⟨(R u32 Z1582 32),Z7615,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z3049 u115 115) u121 121),Z5267⟩,⟨⟨(R Z694 u10 10),Z7086,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1977,(R Z7831 u125 125),Z1977,Z1977⟩,Z3372,Z5749⟩,⟨⟨Z1029,(R Z7330 u75 75),Z1029,Z1029⟩,(R u48 Z2260 48),Z3703,(R Z6152 u118 118)⟩⟩,⟨⟨⟨Z187,(R Z6692 u119 119),Z187,Z187⟩,⟨(R Z1410 u75 75),(R Z7514 u101 101),(R Z1410 u75 75),(R Z1410 u75 75)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5060⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6918 u75 75),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1646 96),(R (R Z7708 u101 101) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z3131 u53 53) u57 57),Z5368⟩,⟨⟨Z764,(R Z7124 u119 119),Z764,Z764⟩,(R u112 Z2061 112),Z3445,Z5831⟩,⟨⟨(R Z1147 u118 118),(R (R Z7379 u75 75) u119 119),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2334,Z3824,(R Z6266 u75 75)⟩⟩,⟨⟨⟨Z263,(R Z6766 u75 75),Z263,Z263⟩,⟨(R u96 Z1458 96),(R Z7544 u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2840,Z5137⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z6984 u101 101),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1765,(R Z7773 u101 101),Z1765,Z1765⟩,Z3228,Z5597⟩,⟨⟨Z883,(R Z7164 u118 118),Z883,Z883⟩,Z2136,Z3555,Z5956⟩,⟨⟨(R u32 Z1221 32),Z7404,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2378 112),Z3864,(R Z6330 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6348 u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1238 96),(R Z7410 u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2402 48),Z3870⟩,⟨⟨Z293,(R Z6776 u75 75),Z293,Z293⟩,⟨(R Z1490 u21 21),Z7550,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u50 Z2957 50),Z5146⟩,⟨⟨Z522,(R Z7004 u118 118),Z522,Z522⟩,⟨Z1796,(R Z7781 u125 125),Z1796,Z1796⟩,(R u48 (R u32 Z3274 32) 48),Z5658⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7169 u119 119) u125 125),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u98 Z2170 98),Z3566,Z5974⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6500,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1309,(R Z7453 u101 101),Z1309,Z1309⟩,(R u48 Z2461 48),Z4773⟩,⟨⟨(R Z347 u69 69),Z6816,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1556 96),(R Z7600 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z3005,Z5242⟩,⟨⟨Z633,(R Z7059 u75 75),Z633,Z633⟩,⟨Z1886,(R (R (R Z7811 u101 101) u118 118) u125 125),Z1886,Z1886⟩,Z3326,Z5727⟩,⟨⟨Z992,(R (R Z7316 u75 75) u119 119),Z992,Z992⟩,Z2229,Z3651,(R Z6084 u118 118)⟩⟩,⟨⟨⟨Z159,(R Z6624 u101 101),Z159,Z159⟩,⟨Z1375,(R Z7483 u119 119),Z1375,Z1375⟩,(R u112 Z2485 112),Z4915⟩,⟨⟨Z404,(R (R Z6874 u118 118) u119 119),Z404,Z404⟩,⟨(R u96 Z1604 96),(R Z7625 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z3078 u52 52),Z5291⟩,⟨⟨Z724,Z7092,Z724,Z724⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z7850 u119 119) u125 125),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,Z3394,Z5813⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R Z7350 u75 75),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,(R u112 Z2281 112),Z3756,(R Z6234 u75 75)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6732 u75 75),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1425 32),(R Z7531 u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2749,Z5066⟩,⟨⟨(R u74 Z488 74),(R (R Z6931 u75 75) u125 125),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1652 96),(R Z7714 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3177,Z5480⟩,⟨⟨Z774,(R Z7145 u101 101),Z774,Z774⟩,(R u112 Z2073 112),Z3460,Z5855⟩,⟨⟨(R u85 Z1177 85),(R (R Z7390 u75 75) u118 118),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R (R Z2346 u101 101) u125 125),Z3830,(R (R Z6280 u75 75) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6374,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u96 Z1245 96),Z7416,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2411 48),Z3875⟩,⟨⟨(R Z299 u66 66),(R Z6792 u125 125),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u85 Z1506 85),(R Z7561 u119 119),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u50 Z2964 50),Z5164⟩,⟨⟨Z538,(R Z7017 u118 118),Z538,Z538⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7790 u118 118) u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u112 (R u96 Z3300 96) 112),Z5684⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7293 u75 75),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u98 (R u74 Z2177 74) 98),Z3613,Z6002⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6524,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1333 u10 10),(R Z7461 u101 101),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2472 112),Z4821⟩,⟨⟨(R Z352 u69 69),(R Z6851 u118 118),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1560 96),(R (R Z7607 u101 101) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z3025 u51 51) u57 57),Z5260⟩,⟨⟨Z644,(R Z7066 u75 75),Z644,Z644⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7823 u118 118) u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3333,Z5738⟩,⟨⟨Z1018,(R Z7321 u75 75),Z1018,Z1018⟩,(R Z2238 u75 75),Z3666,Z6110⟩⟩,⟨⟨⟨Z164,Z6644,Z164,Z164⟩,⟨Z1390,(R Z7493 u101 101),Z1390,Z1390⟩,(R u50 (R u49 Z2531 49) 50),Z4971⟩,⟨⟨(R u1 Z420 1),(R (R Z6880 u119 119) u125 125),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1608 96),(R Z7631 u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3101,Z5304⟩,⟨⟨Z738,(R Z7102 u118 118),Z738,Z738⟩,(R Z2028 u119 119),Z3427,Z5824⟩,⟨⟨Z1114,(R Z7367 u75 75),Z1114,Z1114⟩,Z2295,Z3761,(R Z6242 u75 75)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6741,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1432 32),Z7536,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2795,Z5070⟩,⟨⟨(R u74 Z495 74),Z6950,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1656 96),(R Z7724 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3206 u118 118) u125 125),Z5531⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7150 u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2107 u33 33) u57 57),Z3501,Z5865⟩,⟨⟨Z1191,(R (R (R Z7394 u75 75) u119 119) u125 125),Z1191,Z1191⟩,(R u48 Z2360 48),Z3854,(R Z6288 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6416,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1279 u17 17) u57 57),Z7421,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 Z2431 112),Z3880⟩,⟨⟨Z310,Z6799,Z310,Z310⟩,⟨(R u32 Z1522 32),(R Z7566 u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2985,Z5186⟩,⟨⟨Z590,(R (R Z7027 u118 118) u119 119),Z590,Z590⟩,⟨Z1818,(R (R Z7798 u101 101) u118 118),Z1818,Z1818⟩,Z3317,Z5696⟩,⟨⟨Z968,(R (R Z7302 u75 75) u118 118),Z968,Z968⟩,Z2189,Z3617,Z6030⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6584 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u74 Z1343 74),(R Z7466 u101 101),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u112 Z2476 112),Z4868⟩,⟨⟨Z375,(R Z6856 u101 101),Z375,Z375⟩,⟨(R u32 Z1576 32),(R (R Z7611 u101 101) u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z3046 u115 115) u121 121),Z5264⟩,⟨⟨(R Z669 u69 69),(R Z7078 u119 119),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u98 Z1963 98),(R Z7827 u119 119),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3341,Z5744⟩,⟨⟨(R u116 Z1025 116),(R (R Z7327 u75 75) u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2249 48),Z3675,(R Z6138 u101 101)⟩⟩,⟨⟨⟨Z174,(R (R Z6676 u118 118) u119 119),Z174,Z174⟩,⟨(R Z1407 u75 75),Z7498,(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u116 Z2674 116),Z5053⟩,⟨⟨(R u1 Z426 1),(R Z6893 u101 101),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1643 96),Z7702,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3121,Z5312⟩,⟨⟨Z746,(R Z7120 u101 101),Z746,Z746⟩,(R u48 Z2048 48),Z3436,Z5828⟩,⟨⟨(R u85 Z1129 85),(R (R Z7374 u75 75) u101 101),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2313,Z3820,(R Z6260 u75 75)⟩⟩,⟨⟨⟨Z258,Z6746,Z258,Z258⟩,⟨(R u96 Z1450 96),(R (R Z7541 u101 101) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2809 u51 51) u53 53),Z5083⟩,⟨⟨(R u74 Z504 74),Z6964,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7731 u125 125),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z3222,Z5576⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7155,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z2133 u97 97) u121 121),Z3510,(R Z5934 u118 118)⟩,⟨⟨(R u32 Z1215 32),Z7400,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2375 112),Z3860,(R Z6320 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6436 u119 119),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z7440 u119 119),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u112 Z2435 112),Z4745⟩,⟨⟨Z323,Z6811,Z323,Z323⟩,⟨(R u32 Z1534 32),(R Z7583 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2996 u114 114) u121 121),Z5211⟩,⟨⟨Z621,(R (R Z7033 u119 119) u125 125),Z621,Z621⟩,⟨(R u116 Z1854 116),(R (R Z7802 u101 101) u125 125),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3322,Z5707⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z7311 u75 75),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,Z2204,Z3644,Z6058⟩⟩,⟨⟨⟨Z141,(R Z6600 u125 125),Z141,Z141⟩,⟨(R u74 Z1353 74),(R (R Z7479 u118 118) u119 119),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2481 112),Z4900⟩,⟨⟨Z380,(R Z6864 u118 118),Z380,Z380⟩,⟨(R u96 Z1599 96),Z7616,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z3051 u115 115) u121 121),Z5272⟩,⟨⟨(R Z697 u10 10),(R Z7087 u101 101),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1989,(R Z7832 u125 125),Z1989,Z1989⟩,Z3375,Z5785⟩,⟨⟨(R u116 Z1030 116),(R Z7344 u75 75),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u48 Z2261 48),Z3704,(R Z6156 u119 119)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z6696 u119 119),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1411 u75 75),Z7515,(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5061⟩,⟨⟨(R u65 Z449 65),(R Z6919 u75 75),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1647 96),(R Z7709 u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3158,Z5389⟩,⟨⟨Z765,Z7125,Z765,Z765⟩,(R u112 Z2064 112),Z3446,Z5834⟩,⟨⟨Z1148,(R Z7380 u75 75),Z1148,Z1148⟩,(R (R Z2342 u101 101) u125 125),Z3826,(R Z6268 u75 75)⟩⟩,⟨⟨⟨Z269,(R Z6768 u75 75),Z269,Z269⟩,⟨Z1466,(R (R Z7545 u101 101) u125 125),Z1466,Z1466⟩,(R Z2865 u52 52),Z5138⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z6985,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7775 u101 101) u125 125),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3234,Z5603⟩,⟨⟨(R u50 Z898 50),(R Z7165 u118 118),(R u50 Z898 50),(R u50 Z898 50)⟩,(R Z2159 u10 10),Z3559,Z5958⟩,⟨⟨(R u96 Z1229 96),(R Z7406 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2385 112),Z3866,(R Z6332 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6366,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1241 96),Z7412,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2404 48),Z3871⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z6780,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u85 Z1497 85),(R Z7551 u125 125),(R u85 Z1497 85),(R u85 Z1497 85)⟩,Z2958,Z5147⟩,⟨⟨Z531,Z7006,Z531,Z531⟩,⟨Z1798,(R (R Z7787 u118 118) u119 119),Z1798,Z1798⟩,(R u48 (R u32 Z3280 32) 48),Z5679⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z7170,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u98 (R u74 Z2171 74) 98),Z3578,Z5978⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6504 u101 101),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1312,Z7454,Z1312,Z1312⟩,(R u48 Z2466 48),Z4778⟩,⟨⟨(R Z348 u69 69),(R Z6834 u118 118),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1557 96),Z7602,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z3006,Z5253⟩,⟨⟨Z634,(R (R Z7063 u75 75) u118 118),Z634,Z634⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7812 u101 101) u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3327,Z5730⟩,⟨⟨(R Z1015 u52 52),(R Z7317 u75 75),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2232,Z3661,Z6092⟩⟩,⟨⟨⟨Z161,(R (R Z6626 u101 101) u125 125),Z161,Z161⟩,⟨Z1376,(R Z7487 u125 125),Z1376,Z1376⟩,(R u112 Z2487 112),Z4916⟩,⟨⟨Z405,(R Z6875 u118 118),Z405,Z405⟩,⟨(R u96 Z1605 96),(R (R Z7626 u118 118) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u116 Z3080 116),Z5293⟩,⟨⟨Z735,(R Z7094 u125 125),Z735,Z735⟩,(R Z2025 u101 101),Z3395,Z5815⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R (R Z7352 u75 75) u125 125),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,(R u112 Z2285 112),Z3758,(R Z6236 u75 75)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6735,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1426 32),Z7532,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2750,Z5067⟩,⟨⟨(R u74 Z489 74),(R Z6941 u118 118),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1653 96),Z7715,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3181,Z5501⟩,⟨⟨(R Z775 u75 75),(R (R Z7147 u101 101) u118 118),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u112 Z2074 112),Z3465,Z5856⟩,⟨⟨(R u85 Z1185 85),(R (R (R Z7391 u75 75) u118 118) u125 125),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R (R Z2347 u101 101) u125 125),Z3831,(R Z6282 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R Z7418 u118 118),Z1254,Z1254⟩,(R u112 Z2428 112),Z3877⟩,⟨⟨Z300,Z6793,Z300,Z300⟩,⟨(R u85 Z1509 85),(R Z7562 u119 119),(R u85 Z1509 85),(R u85 Z1509 85)⟩,Z2965,Z5183⟩,⟨⟨Z565,Z7019,Z565,Z565⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7791 u119 119),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u112 (R u96 Z3306 96) 112),Z5686⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7294 u75 75),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R u98 Z2179 98),Z3614,(R Z6012 u118 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6532 u125 125),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u74 Z1336 74),(R (R Z7463 u101 101) u118 118),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u112 Z2473 112),Z4843⟩,⟨⟨Z353,(R Z6852 u119 119),Z353,Z353⟩,⟨(R u96 Z1561 96),(R (R Z7608 u101 101) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z3031,Z5261⟩,⟨⟨(R Z665 u69 69),(R (R Z7067 u75 75) u125 125),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1924,(R Z7824 u118 118),Z1924,Z1924⟩,Z3335,Z5741⟩,⟨⟨(R u116 Z1019 116),(R Z7323 u75 75),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R Z2239 u75 75),Z3668,Z6114⟩⟩,⟨⟨⟨Z165,Z6648,Z165,Z165⟩,⟨Z1395,Z7494,Z1395,Z1395⟩,(R u116 Z2671 116),Z5001⟩,⟨⟨(R u1 Z421 1),(R Z6882 u125 125),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1628 32),(R Z7697 u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z3108,Z5305⟩,⟨⟨Z740,Z7104,Z740,Z740⟩,(R (R Z2029 u101 101) u119 119),Z3430,Z5825⟩,⟨⟨(R u85 Z1122 85),(R (R Z7370 u75 75) u101 101),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2306,Z3762,(R Z6244 u75 75)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6743 u118 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1440 96),Z7537,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2796,Z5071⟩,⟨⟨(R u74 Z497 74),(R Z6955 u119 119),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1657 96),(R (R Z7726 u118 118) u125 125),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z3208 u118 118) u125 125),Z5551⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7151 u101 101) u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2108 u33 33) u57 57),Z3503,Z5870⟩,⟨⟨(R Z1199 u119 119),(R Z7395 u75 75),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2361 48),Z3855,(R (R Z6290 u75 75) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6420 u101 101),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z7422 u125 125),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u112 Z2432 112),Z3881⟩,⟨⟨Z315,(R Z6802 u119 119),Z315,Z315⟩,⟨(R u32 Z1523 32),Z7579,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2988,Z5189⟩,⟨⟨(R Z591 u10 10),(R Z7028 u118 118),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R (R Z7799 u101 101) u119 119),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z3319,Z5697⟩,⟨⟨Z970,(R Z7304 u75 75),Z970,Z970⟩,Z2191,Z3618,(R Z6038 u75 75)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6588 u119 119),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u74 Z1347 74),(R Z7469 u118 118),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2477 112),Z4875⟩,⟨⟨Z377,(R (R Z6858 u101 101) u118 118),Z377,Z377⟩,⟨(R u32 Z1578 32),(R Z7613 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z3047 u115 115) u121 121),Z5265⟩,⟨⟨(R Z670 u69 69),Z7079,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u98 Z1968 98),(R Z7828 u119 119),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3351,Z5745⟩,⟨⟨Z1027,(R (R Z7328 u75 75) u119 119),Z1027,Z1027⟩,(R u48 Z2254 48),Z3699,(R Z6140 u101 101)⟩⟩,⟨⟨⟨Z175,(R Z6680 u118 118),Z175,Z175⟩,⟨Z1408,(R Z7500 u125 125),Z1408,Z1408⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5056⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6896 u118 118),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1644 96),(R Z7705 u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z3126 u53 53) u57 57),Z5332⟩,⟨⟨Z748,Z7121,Z748,Z748⟩,(R u48 Z2050 48),Z3437,Z5829⟩,⟨⟨Z1133,(R (R Z7375 u75 75) u101 101),Z1133,Z1133⟩,Z2314,Z3821,(R (R Z6262 u75 75) u101 101)⟩⟩,⟨⟨⟨Z261,(R Z6747 u125 125),Z261,Z261⟩,⟨(R u96 Z1451 96),(R (R Z7542 u101 101) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2810 u51 51) u53 53),Z5097⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z6966 u118 118),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7769 u101 101),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,Z3225,Z5583⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7157 u125 125),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2134 u97 97) u121 121),Z3512,(R Z5951 u125 125)⟩,⟨⟨(R u32 Z1216 32),Z7402,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2376 112),Z3861,Z6322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z6440,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1305 u81 81) u121 121),Z7441,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u112 Z2436 112),Z4751⟩,⟨⟨Z326,(R Z6813 u118 118),Z326,Z326⟩,⟨(R u32 Z1535 32),(R Z7584 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2997 u114 114) u121 121),Z5217⟩,⟨⟨Z622,(R Z7035 u125 125),Z622,Z622⟩,⟨(R u116 (R u98 Z1856 98) 116),(R (R (R Z7808 u101 101) u118 118) u119 119),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,Z3323,Z5712⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z7312 u75 75) u101 101),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,Z2205,Z3645,Z6066⟩⟩,⟨⟨⟨Z156,(R Z6602 u101 101),Z156,Z156⟩,⟨Z1355,(R Z7480 u118 118),Z1355,Z1355⟩,(R u112 Z2482 112),Z4903⟩,⟨⟨Z382,(R Z6865 u119 119),Z382,Z382⟩,⟨(R u96 Z1600 96),(R Z7617 u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z3073 u52 52),Z5277⟩,⟨⟨(R u74 Z702 74),Z7088,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1990,(R (R Z7843 u118 118) u119 119),Z1990,Z1990⟩,Z3384,Z5788⟩,⟨⟨(R u116 Z1031 116),(R (R Z7345 u75 75) u101 101),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u112 Z2269 112),Z3706,Z6160⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z6700 u119 119) u125 125),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1412 u75 75),(R Z7518 u119 119),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u116 (R Z2680 u114 114) 116),Z5062⟩,⟨⟨(R u65 Z450 65),(R Z6925 u75 75),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1649 96),(R Z7710 u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3163,Z5414⟩,⟨⟨Z770,Z7138,Z770,Z770⟩,(R u112 Z2067 112),Z3452,Z5836⟩,⟨⟨Z1166,(R (R Z7382 u75 75) u125 125),Z1166,Z1166⟩,(R Z2343 u101 101),Z3827,(R (R Z6274 u75 75) u118 118)⟩⟩,⟨⟨⟨Z270,(R Z6770 u75 75),Z270,Z270⟩,⟨Z1485,(R Z7547 u118 118),Z1485,Z1485⟩,(R Z2866 u52 52),Z5143⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6987 u118 118),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7777 u118 118),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R Z3260 u125 125),Z5624⟩,⟨⟨(R u50 Z899 50),(R (R Z7166 u118 118) u125 125),(R u50 Z899 50),(R u50 Z899 50)⟩,(R (R Z2162 u10 10) u34 34),Z3560,Z5960⟩,⟨⟨(R u96 Z1232 96),(R Z7407 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2388 112),Z3867,Z6338⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17372 ok17372)
