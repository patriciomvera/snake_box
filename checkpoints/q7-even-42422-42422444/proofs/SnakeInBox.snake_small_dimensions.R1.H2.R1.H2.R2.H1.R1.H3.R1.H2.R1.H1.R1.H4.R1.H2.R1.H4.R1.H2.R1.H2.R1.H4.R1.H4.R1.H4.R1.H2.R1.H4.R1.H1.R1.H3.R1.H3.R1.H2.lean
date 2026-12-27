import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s34622 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3522863) (lf 1126035157779693686) (lf 1138821)) (node (lf 1324087980348211239) (lf 9371783744745506291740) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105505) (lf 141303619895310) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 129751767482380) (lf 1810593) (lf 1810593))) (node (node (lf 112710479093899) (lf 3219847) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 7822338313941447966760) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 108862658322502) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788374702) (lf 9224119712466432475150) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161240211) (lf 1144046259834699888) (lf 14161240211) (lf 14161240211)) (node (lf 16443187381) (lf 9371864826031473524794) (lf 16443187381) (lf 16443187381)) (node (lf 134155184308437) (lf 141303083515978) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775325369) (lf 6125012669280108625942) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073868939) (lf 7379454317788934766616) (lf 120409073868939) (lf 120409073868939)) (node (lf 138001528610971) (lf 1157502079175065608) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407855819) (lf 7305586267904576503816) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 7305658335394219212826) (lf 1056893) (lf 1056893)))) (node (node (node (lf 319503) (lf 3244363) (lf 7748542329347709157414) (lf 319503)) (node (lf 11879653543) (lf 9372080982320913285148) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 137449758998548) (lf 1646665) (lf 1646665)) (node (lf 16644964520) (lf 1107975677682827276) (lf 16644964520) (lf 16644964520))) (node (node (lf 7527046286980775231620) (lf 927848735286345744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 7379508373079091216430) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781587041621250719886) (lf 765703206922960934) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107209818288) (lf 891795194289242132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5838725143) (lf 6862900443329807499280) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669479) (lf 9372080998813587701818) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 16376496289) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067032763) (lf 134151425671190) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 103914386186381) (lf 7896134288639582126104) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107373) (lf 1071945231127920648) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 765702105733611528) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 1098989370088177690) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111941) (lf 3408225) (lf 7748524317148222898218) (lf 110512261111941)) (node (lf 102816082665643) (lf 8043600158137004769310) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221707) (lf 1071945232067444758) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057873101) (lf 1098987170125365260) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113810124955787) (lf 981891931754414110) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288702993) (lf 9150512897748741242926) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 1125991177113255974) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 16375906324) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 9371765723749927010320) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 9298140911126400680014) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 5534653800828964536328) (lf 8120901705) (lf 8120901705)) (node (lf 1711438235534327868) (lf 8781415873493153955862) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 86441664369572614550765582) (lf 8043492070646436053020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 891801246301208588) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 9076545756577952743432) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 129753781927978) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624270987) (lf 3482023) (lf 9076707920249398837318) (lf 13624270987)) (node (lf 103915460059301) (lf 9371873817837565493278) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871693) (lf 945844442769276954) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 765702106136264718) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849055752) (lf 927853686511222860) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12282405011) (lf 9372080995515052818484) (lf 12282405011) (lf 12282405011)) (node (lf 133605092909203) (lf 909835987185123398) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775538391) (lf 909835981346619412) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50031738724379) (lf 9298140877041540218896) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232299) (lf 9372026971011221946454) (lf 67624059232299) (lf 67624059232299)) (node (lf 52232909905947) (lf 1098956383530893320) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186634616894) (lf 1071986463753486358) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270361) (lf 7600842270470639566876) (lf 270361) (lf 270361)) (node (lf 466993) (lf 1157509776159227918) (lf 466993) (lf 466993)) (node (lf 778329) (lf 1062960571861254152) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 1107996570014367818) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 1062942981688213542) (lf 1597579)) (node (lf 12215189671) (lf 9371864809538799108124) (lf 12215189671) (lf 12215189671)) (node (lf 1728707) (lf 1157562552718147598) (lf 1728707) (lf 1728707)) (node (lf 2105553) (lf 7305586270103599759372) (lf 2105553) (lf 2105553))) (node (node (lf 112709673787525) (lf 3342715) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 7527055302971760164908) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 141300801503306) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 1098971777096564750) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 7822104113566684741648) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 9371873833230728282170) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003799) (lf 141303620386890) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 1062934184521318422) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539944263818) (lf 7600842268271616311320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001260044443) (lf 725162012505718792) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675210) (lf 1098960781577469960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105597) (lf 1098969578878582810) (lf 2105597) (lf 2105597)))) (node (node (node (lf 581671) (lf 3391821) (lf 9224281855247157641254) (lf 581671)) (node (lf 11879653541) (lf 6862963501421172195358) (lf 11879653541) (lf 11879653541)) (node (lf 13490512009) (lf 141298251251734) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 7453232280287582666764) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154255887) (lf 1135014318145765392) (lf 3154255887) (lf 3154255887)) (node (lf 131404458745999) (lf 9297978763947629002798) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465229) (lf 909818394999078950) (lf 5436465229) (lf 5436465229)) (node (lf 2007283) (lf 90170288455700) (lf 2007283) (lf 2007283))) (node (node (lf 100615985504407) (lf 8043492064049366286352) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282290327) (lf 8043708269816829296716) (lf 12282290327) (lf 12282290327)) (node (lf 135804116066455) (lf 141304023318650) (lf 135804116066455) (lf 135804116066455)) (node (lf 138004481663163) (lf 7305658333195195957270) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 990879889489084556) (lf 9372026936926361485336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12685058205) (lf 1125988426656464904) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 129753379045384) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 765703207124287526) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 7748542331546732412970) (lf 110512261243017)) (node (lf 129204227498123) (lf 7822257243650597011486) (lf 129204227498123) (lf 129204227498123)) (node (lf 8634058124478226456770) (lf 1107974029086474262) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 130307900154029) (lf 891790796242714638) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927837190414786698) (lf 927848737299611694) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 7583703057) (lf 9298140893534214635566) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 1157536166317735978) (lf 14027399313) (lf 14027399313)) (node (lf 1117027414004367540) (lf 891803990382395412) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 84628054252200188107210760) (lf 7822320286348798918672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 9372026966613175435342) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 7748263089678137262088) (lf 14564384969) (lf 14564384969)) (node (lf 139105067180221) (lf 1062958373777489942) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218076303) (lf 9371657643955939688476) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 129753177751564) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 7748398197666958622728) (lf 6375989279) (lf 6375989279)) (node (lf 3522841) (lf 1125993376337838122) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7453250302387237781643) (lf 3228023) (lf 134156257902662) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 9150566932148176764958) (lf 130303739125901) (lf 130303739125901)) (node (lf 990906280989769868) (lf 1071945232335880218) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648379043718479918) (lf 129753379094542) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 97316511015049) (lf 981897981551394894) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308936851) (lf 9298077847537477845046) (lf 16308936851) (lf 16308936851)) (node (lf 8929206032956583854226) (lf 129755660951622) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204310421719) (lf 1126008766681628692) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1270064576834273307) (lf 9372080975723843518480) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 67623924883483) (lf 9372081016405773746266) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072694859) (lf 765686706262409224) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578824415) (lf 1126034057328541718) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319065) (lf 6862999529118679597084) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 765700456868823054) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 8781596009781667708936) (lf 729169) (lf 729169)) (node (lf 3457321) (lf 134154512793682) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 11074084997) (lf 3506497) (lf 9224137740059081523238) (lf 11074084997)) (node (lf 1333091880732508168) (lf 9371900838335818137628) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 178126521466952) (lf 11007172628) (lf 178126521466952) (lf 178126521466952)) (node (lf 1925315) (lf 1098962980869193740) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221931) (lf 7600977387255553949740) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439694991) (lf 130852890878062) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161132323012656) (lf 1098987170259582990) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1237015) (lf 5829873768000938803216) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 9371909862027747311674) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 1157562556744679498) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243499579) (lf 9224065673668950442006) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15944730714125) (lf 9371765728147973521432) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 747686057956655112) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 6125012661583527231496) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3219847) (lf 1062942980882907162) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 9076743931454231822374) (lf 40133852274697)) (node (lf 11879653513) (lf 7600842271570151194654) (lf 11879653513) (lf 11879653513)) (node (lf 50033081294923) (lf 1157518572789252118) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846282987) (lf 1098969577939058700) (lf 16846282987) (lf 16846282987))) (node (node (lf 3154370575) (lf 981891931351760920) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715651726) (lf 8855274920576303972398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448785) (lf 129753513467942) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 134150753566740) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171532435) (lf 9371720687753653223440) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322663) (lf 9372026965513663807564) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1157562559160598638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034554964132026) (lf 8781397859094644441110) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 6420178592157042720796) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 141296639574028) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1125990075923906568) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 129753513492518) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900812294652502148) (lf 3260783) (lf 1062964972189532202) (lf 900812294652502148)) (node (lf 1053944578930204810) (lf 9150422816960100646942) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634058124478159274122) (lf 141298251284506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127393965) (lf 6124994650483552600078) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 1080971124630487086) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686383) (lf 9372026949020989390894) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 1071950180607967274) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511255) (lf 1071947978161569812) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119309428007049) (lf 7822338300747308433424) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622839) (lf 9371909876321398472788) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 639585915219591176) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345000124) (lf 9224263832052555104278) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7010483411371519295630) (lf 6862963500321660567580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 134151224262668) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 7453376393276635529224) (lf 17114587355) (lf 17114587355)) (node (lf 3293467) (lf 1071965573972082758) (lf 3293467) (lf 3293467)))) (node (node (node (lf 42334217707533) (lf 3375481) (lf 1108019662040252486) (lf 42334217707533)) (node (lf 103915460010125) (lf 9372080983420424912926) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472298815628) (lf 1107974029354909722) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203907735759) (lf 1125990076326559758) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674566190327676371080) (lf 981901280086278228) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102266796671122) (lf 9371900852629469298742) (lf 102266796671122) (lf 102266796671122)) (node (lf 5704933397) (lf 134153707462726) (lf 5704933397) (lf 5704933397)) (node (lf 1117028513516011702) (lf 129756465610772) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102814874558611) (lf 7526974227183351070744) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 88520216551438) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 129751499046920) (lf 121510733439179) (lf 121510733439179)) (node (lf 140203773386943) (lf 909817295017689114) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517145063557) (lf 9371765730346996776988) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548465) (lf 909815644944941070) (lf 1548465) (lf 1548465)) (node (lf 1827037) (lf 134156257394696) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 16376496292) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 188425) (lf 3293509) (lf 8781541983078813581350) (lf 188425)) (node (lf 101716168335525) (lf 9298140883638609985564) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211393167559) (lf 111061479538708) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081577) (lf 945846091097194508) (lf 16712081577) (lf 16712081577))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015105904807) (lf 9298140892434703007788) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532684431) (lf 135250937389174) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194321) (lf 693636807732150292) (lf 16175194321) (lf 16175194321))) (node (node (lf 3691192343) (lf 7600761199080276983824) (lf 3691192343) (lf 3691192343)) (node (lf 12416639143) (lf 9371927876426256826426) (lf 12416639143) (lf 12416639143)) (node (lf 122609976631495) (lf 141303620452434) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 909817294749253654) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 51129237069837) (lf 7896107267041817853976) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094009373) (lf 945844441561317384) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 7748326140072920563720) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 1098987171064889370) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 3539285) (lf 1099009162103078950) (lf 92918464454789)) (node (lf 32438747504683) (lf 6862999530218191224862) (lf 32438747504683) (lf 32438747504683)) (node (lf 181425459019851) (lf 945844442500841494) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846250155) (lf 7453250294686092181516) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431691) (lf 981891931620196380) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288719405) (lf 9371846805035894243374) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 134151559979046) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576213) (lf 111061680865300) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963857191877664914) (lf 8855220860888101011472) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1515577) (lf 8855401038958056620110) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 141304023384186) (lf 8120901719) (lf 8120901719)) (node (lf 1711438235534573660) (lf 7305676347593705472022) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 34636696870927) (lf 7526983236581629083676) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 90170759151628) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 7748380183268449107976) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 1125991177314582566) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11476770955) (lf 3375473) (lf 1126034058670719018) (lf 11476770955)) (node (lf 1351112876781576204) (lf 7600977379558972555294) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 130306155323595) (lf 1157518573057687578) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930401964) (lf 1098960781980123150) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82208726765350394861289480) (lf 1144021519950659638) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879653521) (lf 8043618184630142189620) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 1107978977626996778) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923154006) (lf 891806189405683732) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 972878685320454280) (lf 7896161305839299887120) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416524441) (lf 9372081013107238862932) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 6272532570977943535624) (lf 16711884953) (lf 16711884953)) (node (lf 69827243729007) (lf 9076707893861119770646) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8191210140627843072142) (lf 6715398554930970476572) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516153) (lf 141296773791758) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 1098987169856929800) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 945866983428735050) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1207006484530167821) (lf 3473785) (lf 1126034060818202698) (lf 1207006484530167821)) (node (lf 6936768500368374268044) (lf 9371765736944066543656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028197556295) (lf 91270472278054) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485231) (lf 1062940781054312462) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403111059) (lf 1080983770423492698) (lf 10403111059) (lf 10403111059)) (node (lf 133053390700690) (lf 9372080996614564446262) (lf 133053390700690) (lf 133053390700690)) (node (lf 120960776315090) (lf 1126008769299300422) (lf 120960776315090) (lf 120960776315090)) (node (lf 13872528070710259286072) (lf 137454792163348) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 102815008776339) (lf 7379409281792660979736) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325083) (lf 141303216980001) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066955) (lf 1125974681820758024) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 134151425703962) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 98967322140804) (lf 8043618171436002656284) (lf 98967322140804) (lf 98967322140804)) (node (lf 1515681) (lf 141303083024398) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 7305550241306580729868) (lf 1826977) (lf 1826977)) (node (lf 3375405) (lf 1108016361223667822) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 1204357) (lf 3391797) (lf 7305676356389798494246) (lf 1204357)) (node (lf 100617059377319) (lf 8043681221830785957916) (lf 100617059377319) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 1107974028549603342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 134149813993484) (lf 1777873) (lf 1777873))) (node (node (lf 112711552835723) (lf 3244411) (lf 112711552835723) (lf 112711552835723)) (node (lf 25841409253391) (lf 7896161319033439420456) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 108862658060358) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080995317913600174) (lf 7305676343195658960910) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1728659) (lf 1144052856904466556) (lf 1728659) (lf 1728659)) (node (lf 12685058213) (lf 8043708259921224646714) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 1071967772794011722) (lf 1761367) (lf 1761367)) (node (lf 16712114393) (lf 7305604289999667413014) (lf 16712114393) (lf 16712114393))) (node (node (lf 6862900449933387776138) (lf 7822176175558769311768) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550758555) (lf 725157614459142152) (lf 12550758555) (lf 12550758555)) (node (lf 120410684874907) (lf 7453160220494521352200) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 7453232287984164061210) (lf 1056889) (lf 1056889)))) (node (node (node (lf 581647) (lf 3260747) (lf 1062960573874520102) (lf 581647)) (node (lf 12416524455) (lf 6862945487022662680606) (lf 12416524455) (lf 12416524455)) (node (lf 4899528713) (lf 725164212468531222) (lf 4899528713) (lf 4899528713)) (node (lf 16107765928) (lf 1125990076192342028) (lf 16107765928) (lf 16107765928))) (node (node (lf 7527046286980976582788) (lf 954870333050617872) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015105872015) (lf 9371756733043346669614) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 1157518573862993958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 129752438587412) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 7379409277394614468624) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292327) (lf 9371927884122838220872) (lf 12819292327) (lf 12819292327)) (node (lf 135804116164759) (lf 17248977132) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578791611) (lf 1107975678353915926) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 121506572230797) (lf 9371873814539030609944) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 1157555955245629448) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 891802895300214792) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 134156257542170) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 1062958375119667242) (lf 92919001391241)) (node (lf 96218878664843) (lf 7379535385880762466334) (lf 96218878664843) (lf 96218878664843)) (node (lf 129206375243915) (lf 1157555956185153558) (lf 129206375243915) (lf 129206375243915)) (node (lf 132507057873069) (lf 134156257427468) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113811198828687) (lf 927848736896958504) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703085) (lf 9298086850338686091310) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 1157562554328760358) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 135250937036820) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13745439023113) (lf 8043618164838932889616) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639541) (lf 9371927887421373104206) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 6124949611188743929864) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245805) (lf 1098971777633435670) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87421577519247) (lf 8855148809891132719132) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 909815644810723340) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 9224119709167897591816) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 1071950180809293866) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11476885643) (lf 3506545) (lf 9224281872839343685702) (lf 11476885643)) (node (lf 95119232770189) (lf 8043735266125826129950) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1157540563290570778) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856700463) (lf 891802895702867982) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 79724190736521) (lf 963882483530252364) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953269) (lf 8043618185729653817398) (lf 16308953269) (lf 16308953269)) (node (lf 8929206034056162730178) (lf 1157536168196784198) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204444672215) (lf 1071965570347876372) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738740763) (lf 9371927853336512643088) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624059232283) (lf 9372081014206750490710) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626341195851) (lf 675614712372822024) (lf 67626341195851) (lf 67626341195851)) (node (lf 115457138711704186097745982) (lf 134156257509398) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270353) (lf 8043564128240474112028) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 90170759168014) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 1098989368880218120) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 1126010968523882570) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 8781415882289246978086) (lf 1597587)) (node (lf 12215238823) (lf 8043708243428550230044) (lf 12215238823) (lf 12215238823)) (node (lf 5704884297) (lf 88520752545812) (lf 5704884297) (lf 5704884297)) (node (lf 1712289) (lf 7748308127873434304524) (lf 1712289) (lf 1712289))) (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 9371729710346070769708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 115459728089170) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657395039200723024) (lf 7748524301755060109326) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 46732801187861) (lf 7895891089861657165840) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 8043735281518988918842) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 1107996569813041226) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 8781343815899115896854) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618171440365453450) (lf 9371729699350954491928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 725164211529007112) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 9076473698983914684424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105593) (lf 9224119719063502241818) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1122313) (lf 3162451) (lf 1062964971921096742) (lf 1122313)) (node (lf 101716168319113) (lf 7527046288075924013086) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399305) (lf 747686058896179222) (lf 14027399305) (lf 14027399305)) (node (lf 16846266603) (lf 7748380185467472363532) (lf 16846266603) (lf 16846266603))) (node (node (lf 25840603766799) (lf 927848735823216664) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 9371765740242601426990) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965263) (lf 1157536166049300518) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 747682203089190932) (lf 16846348531) (lf 16846348531))) (node (node (lf 118208171548823) (lf 7822176171160722800656) (lf 118208171548823) (lf 118208171548823)) (node (lf 16577388711) (lf 9371873843126332932172) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061571270) (lf 134156391817326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034555501134042) (lf 7453232285785140805654) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 990895282853224602) (lf 9372080980121890029592) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091061) (lf 1157562552315494408) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 1071946880395362312) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 891803996690890790) (lf 3293453) (lf 3293453)))) (node (node (node (lf 756688309946753156) (lf 3539297) (lf 1062960574142955562) (lf 756688309946753156)) (node (lf 129205167055019) (lf 7896044219945569435678) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 1157560354231730198) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104396091597) (lf 129751901700110) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927837191354318991) (lf 954870335063883822) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702701) (lf 9371927869829187059758) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 945849391041364010) (lf 16174948497) (lf 16174948497)) (node (lf 1135041812513849524) (lf 909818389160312852) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252200188107194376) (lf 7896107262643771342864) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 9372062995410194464846) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 1062926487000285192) (lf 16711885015) (lf 16711885015)) (node (lf 139104664527037) (lf 8781541974282720559126) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014031999119) (lf 6862945485923151052828) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325179) (lf 141303083008012) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 1062942979674947592) (lf 8523603999) (lf 8523603999)) (node (lf 3162395) (lf 909835987386449990) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155085) (lf 3252619) (lf 1108015263993741382) (lf 1155085)) (node (lf 97318390243469) (lf 9298140884738121613342) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 1157555956453589018) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1648386740299874350) (lf 1071946880798015502) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 114908697059465) (lf 1117005970372755534) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550856851) (lf 9371864823832450269238) (lf 12550856851) (lf 12550856851)) (node (lf 8929206034056095482002) (lf 141303083483206) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204310192311) (lf 945866977925742612) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1270064576834289691) (lf 5829873772398985314328) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107371) (lf 9372063014101892137072) (lf 12685107371) (lf 12685107371)) (node (lf 50033349713947) (lf 891787497707831304) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578824383) (lf 747687708432056346) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319057) (lf 8043591149838238384156) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 1157518572252381198) (lf 1564833) (lf 1564833)) (node (lf 1056857) (lf 1098993766926794760) (lf 1056857) (lf 1056857)) (node (lf 3506473) (lf 1108000968060878930) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 11074117765) (lf 3522881) (lf 7453376409769309945894) (lf 11074117765)) (node (lf 10920724719606218145800) (lf 8043744272225569259548) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 17248321556) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 747687707492532236) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318524477583) (lf 8043708252224643252268) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717199) (lf 141303217422446) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200477232) (lf 1098989369282871310) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 2080579607) (lf 6420169578360718196752) (lf 2080579607) (lf 2080579607)) (node (lf 11437260579666835849238) (lf 8855419042361449857082) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804250415303) (lf 141303083581522) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702428837122097210) (lf 747687708163620886) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 33537051025429) (lf 7379535382582227583000) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 765700456466169864) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 6272586614173472079880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 1098971777901871130) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 9224317884044176670758) (lf 40134926016521)) (node (lf 12416524425) (lf 8043564129339985739806) (lf 12416524425) (lf 12416524425)) (node (lf 1486237360290627659) (lf 891801246972297238) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040943819) (lf 9076545758776975998988) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301854223) (lf 878288799225069596) (lf 5301854223) (lf 5301854223)) (node (lf 8781505959783715618958) (lf 9297996778346138517550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965257) (lf 141303083221030) (lf 7583965257) (lf 7583965257)) (node (lf 2056435) (lf 91270471270420) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145171) (lf 7527055287578597376016) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 9372062994310682837068) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 135256306098294) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 1098969578610147350) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 17044242358287) (lf 6641539521041959993372) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341815) (lf 725162012774154252) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 6272640657369000624136) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 1071947981786038310) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294652559497) (lf 3285391) (lf 1098993769208496170) (lf 900812294652559497)) (node (lf 1053944579064422538) (lf 9297996769550045495326) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1679437) (lf 747686059164614682) (lf 1679437) (lf 1679437)) (node (lf 1135039063399416012) (lf 7305586271203111387150) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 26939175854093) (lf 927848737836482614) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686313) (lf 9298276001523035996206) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 1157555957527330858) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511223) (lf 134151558971412) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 828750302635278472) (lf 9371864802941729341456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 9150566961834990714964) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 5534662808028219293704) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513899808129212) (lf 7748542320551616135190) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191075032088930599054) (lf 8043555121041219354652) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 141303619878924) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 7748524298456525225992) (lf 14967070879) (lf 14967070879)) (node (lf 3326235) (lf 134153707487302) (lf 3326235) (lf 3326235)))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 1126034060549767238) (lf 42334217805837)) (node (lf 130304812884133) (lf 7600842277067709333544) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 1157560354500165658) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 7305658328797149446158) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252850316) (lf 1080980471888609364) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133053390700724) (lf 9371927874227233570870) (lf 133053390700724) (lf 133053390700724)) (node (lf 12544200349672429731860) (lf 141303620354118) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144050111280234678) (lf 1126015363751493652) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120407060603027) (lf 8043483061248158040088) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001394393259) (lf 10805583892) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 1071931485487005704) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099734106334) (lf 945846092036718618) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413499013) (lf 7527109337371195686940) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548449) (lf 1157536164438687758) (lf 1548449) (lf 1548449)) (node (lf 1827033) (lf 1126029658342506504) (lf 1827033) (lf 1827033)) (node (lf 3260715) (lf 135255769251958) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 319497) (lf 3211591) (lf 1098987171870195750) (lf 319497)) (node (lf 92919941079177) (lf 9371927859933582409756) (lf 92919941079177) (lf 92919941079177)) (node (lf 113263121064130) (lf 15839010836) (lf 113263121064130) (lf 113263121064130)) (node (lf 16174882985) (lf 129753379078156) (lf 16174882985) (lf 16174882985))) (node (node (lf 7526974222789667537028) (lf 3473791) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218744414351) (lf 9371927868729675431980) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 141303754293366) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194289) (lf 90170019987476) (lf 16175194289) (lf 16175194289))) (node (node (lf 5838675991) (lf 8043483056850111528976) (lf 5838675991) (lf 5838675991)) (node (lf 12416639127) (lf 9298239979323086733370) (lf 12416639127) (lf 12416639127)) (node (lf 135804653068499) (lf 1157560358258262098) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067229403) (lf 945846091768283158) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 85837127663781805736280084) (lf 8043681219631762702360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 1157540562082611208) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 1062934183581794312) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 9224263834251578359834) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110510650499205) (lf 3424599) (lf 9076870032243798425638) (lf 110510650499205)) (node (lf 163830319906859) (lf 7379508364282998194206) (lf 163830319906859) (lf 163830319906859)) (node (lf 120410416455883) (lf 1157540563022135318) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 1062942979943383052) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938927759) (lf 878304192522305566) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719401) (lf 9371864819434403758126) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 141303620091942) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576181) (lf 115459727441940) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386017198226) (lf 9371729694952907980816) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825655849) (lf 9298122896727891165262) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 1126035157578367094) (lf 5973401625) (lf 5973401625)) (node (lf 1711438235534573628) (lf 7453250300183650320406) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 52228882915343) (lf 7600770212876601507868) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309039) (lf 141298251169804) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 1062940780651659272) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 891806195714146346) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624254603) (lf 3408241) (lf 7748542346939895201862) (lf 13624254603)) (node (lf 97318390292645) (lf 8043699237328807100446) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 891801247240732698) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399170220) (lf 738675010813771790) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907356971112272592904) (lf 981891933633462330) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16174686377) (lf 9371864822732938641460) (lf 16174686377) (lf 16174686377)) (node (lf 118211795902611) (lf 1157560355573907498) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684412239320891446) (lf 909820588183601172) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1269787) (lf 8043735258429244735504) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 8855419057754612645974) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 7305550239107557474312) (lf 1794139) (lf 1794139)) (node (lf 69827243663455) (lf 9224281846451064619030) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1318945) (lf 6862972507520915324956) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 725162012908371982) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 9076689871766028861448) (lf 17114587343) (lf 17114587343)) (node (lf 3490077) (lf 129755929411658) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95117487743115) (lf 3506553) (lf 134156258000978) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 7379535391378320605224) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 43435743043599) (lf 141298385584166) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407411798191) (lf 8781397854696597929998) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1237139) (lf 1135026965952036954) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 8043681238323460374586) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 1157562556476244038) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1693423836756377656) (lf 134156391399444) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 120407194820755) (lf 7526983234382605828120) (lf 120407194820755) (lf 120407194820755)) (node (lf 16845889723) (lf 16375881857) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356819) (lf 5682272789415183171592) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881518900173848766) (lf 1107975678622351386) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 98967590576260) (lf 8855274910680699322396) (lf 98967590576260) (lf 98967590576260)) (node (lf 2105529) (lf 1071945231530573838) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 747674506507747340) (lf 1810649) (lf 1810649)) (node (lf 3391789) (lf 1126030759733182574) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1597573) (lf 3359031) (lf 7453250308979743342630) (lf 1597573)) (node (lf 100067236446375) (lf 7600977378459460927516) (lf 100067236446375) (lf 100067236446375)) (node (lf 1630403) (lf 1157560353694859278) (lf 1630403) (lf 1630403)) (node (lf 2105561) (lf 738672811656265740) (lf 2105561) (lf 2105561))) (node (node (lf 86321394720901) (lf 3277179) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810471) (lf 9372026945722454507560) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967751) (lf 141300533067846) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788145326) (lf 7748398200965493506062) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 29139004497941) (lf 7379382255796850196496) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443220149) (lf 8855364999165921312826) (lf 16443220149) (lf 16443220149)) (node (lf 65426781003847) (lf 1157555959674814538) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 7453178242589612261398) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043492070650799079562) (lf 7527046284777389129752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16845856939) (lf 88519813005320) (lf 16845856939) (lf 16845856939)) (node (lf 138003407855771) (lf 7748308125674411048968) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056881) (lf 7748380193164053757978) (lf 1056881) (lf 1056881)))) (node (node (node (lf 319511) (lf 3293515) (lf 8781559997477323096102) (lf 319511)) (node (lf 11342766217) (lf 7379454321087469649950) (lf 11342766217) (lf 11342766217)) (node (lf 14027399367) (lf 1157509776696098838) (lf 14027399367) (lf 14027399367)) (node (lf 16644636840) (lf 6272640659568023879692) (lf 16644636840) (lf 16644636840))) (node (node (lf 1171471) (lf 963877532305375248) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 7600878309163263246382) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 891803996489564198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 134150485098516) (lf 16846332147) (lf 16846332147))) (node (node (lf 87421443301523) (lf 7526983229984559317008) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292311) (lf 9372026963314640552008) (lf 12819292311) (lf 12819292311)) (node (lf 122609976533143) (lf 141303754883190) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578660539) (lf 1125990076863430678) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 121508719730843) (lf 7896161310237346398232) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091067) (lf 141303619846152) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 909817293809729544) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 1108019659087462426) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 1098987172138631210) (lf 110511187435657)) (node (lf 102815948431499) (lf 7527109338470707314718) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410416439435) (lf 134151224344598) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127639757) (lf 90169483100174) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206245908618) (lf 954870334661230632) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3288670225) (lf 9371873826633658515502) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 891806195512819754) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863572) (lf 137449960325140) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 31337759301641) (lf 9297996761853464100880) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825541145) (lf 9150666037728258162766) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 7305541231908302716936) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 7453376400973216923670) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 105014032031895) (lf 9150296715071022415900) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325111) (lf 945844441829752844) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 7305676339897124077576) (lf 6376054815) (lf 6376054815)) (node (lf 3473689) (lf 134151828439082) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624369291) (lf 3539313) (lf 1098993771087544390) (lf 13624369291)) (node (lf 130303739125925) (lf 8043744273325080887326) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 129753177866266) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438094895) (lf 909817294212382734) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316511015053) (lf 954876383787122766) (lf 97316511015053) (lf 97316511015053)) (node (lf 12550840467) (lf 9371846809433940754486) (lf 12550840467) (lf 12550840467)) (node (lf 8043744303020015894674) (lf 945864784204152902) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204444672183) (lf 134153706717204) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270046982769180699) (lf 9372026932528314974224) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67624193450027) (lf 9298239996915272777818) (lf 67624193450027) (lf 67624193450027)) (node (lf 52232909840411) (lf 90169080446984) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711701987074490430) (lf 1099009161029337110) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319071) (lf 8855220867485170778140) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 747686058359308302) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 9224281838754483224584) (lf 761945) (lf 761945)) (node (lf 3375401) (lf 129756466282578) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 106662426919044) (lf 3440961) (lf 1098971778707177510) (lf 106662426919044)) (node (lf 1384489) (lf 9371873816738053865500) (lf 1384489) (lf 1384489)) (node (lf 630857) (lf 88521021014036) (lf 630857) (lf 630857)) (node (lf 9445732885817342951584) (lf 1062931984826941452) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524510375) (lf 9371765739143089799212) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 15839035553) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200722992) (lf 1062958373240619022) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1243039680132481045) (lf 8043465042451602014224) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1098981675520925860) (lf 8043744288718243676218) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151126) (lf 1157560357721391178) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 1098962981540282390) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043618172539877081226) (lf 7379508360984463310872) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124085) (lf 90170759118856) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 9224047651573859532808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105585) (lf 7305676349792728727578) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2751602697) (lf 3195219) (lf 8781596026274342125606) (lf 2751602697)) (node (lf 12416524453) (lf 8043555122140730982430) (lf 12416524453) (lf 12416524453)) (node (lf 972891882211819656) (lf 1157516373765963798) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906726091) (lf 1062940780920094732) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789811215) (lf 954870333587488792) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651750) (lf 7600896323561772761134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465169) (lf 945847192018108454) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 945840589646282772) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 6420241635954756255760) (lf 118209782161559) (lf 118209782161559)) (node (lf 16577388695) (lf 8043744298613848326220) (lf 16577388695) (lf 16577388695)) (node (lf 8191327264458147414166) (lf 141303620681838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034555501134010) (lf 7748380190965030502422) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8117414157133615939724) (lf 6198817663272125448220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 725157614727577612) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 134151425556488) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 909818395200405542) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900803498022609028) (lf 3211631) (lf 1098989371161919530) (lf 900803498022609028)) (node (lf 837765199746654346) (lf 8043618172535514284062) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634004080183119200394) (lf 1125988427595989014) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091565) (lf 134149948211214) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837191354310794) (lf 963877534318641198) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11879702697) (lf 9150666020136072118318) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 129753781903402) (lf 1728595) (lf 1728595)) (node (lf 1135043461982617780) (lf 945847186716147732) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 101715094462601) (lf 8043681215233716191248) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639145) (lf 9372081009808703979598) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 1098955284019249160) (lf 14564384921) (lf 14564384921)) (node (lf 139104664395965) (lf 1098987170796453910) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218043535) (lf 7379454319987958022172) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292335) (lf 1071945231396356108) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 1098971776693911560) (lf 14967070935) (lf 14967070935)) (node (lf 3244315) (lf 945864784405479494) (lf 3244315) (lf 3244315)))) (node (node (node (lf 24740957921293) (lf 3277175) (lf 1126029662503256134) (lf 24740957921293)) (node (lf 130304007577765) (lf 9371927861033094037534) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 134151224377370) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090831) (lf 134151425605646) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 97316510998665) (lf 1144027568137027662) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308986039) (lf 9371873831031705026614) (lf 16308986039) (lf 16308986039)) (node (lf 1744981) (lf 1071965573770756166) (lf 1744981) (lf 1744981)) (node (lf 1144050661371822294) (lf 129755928674324) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102815008792731) (lf 6862891440528599253016) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 9372081028500401651824) (lf 12685107355) (lf 12685107355)) (node (lf 67626072694811) (lf 909801896485748744) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578693311) (lf 765702106941571098) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 99517413531813) (lf 6863008536317934354460) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105535) (lf 891801246435426318) (lf 2105535) (lf 2105535)) (node (lf 729121) (lf 9076743914961557405704) (lf 729121) (lf 729121)) (node (lf 3162411) (lf 1126015366570393682) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 90169349832837) (lf 3547567) (lf 7748524314949199642662) (lf 90169349832837)) (node (lf 1333096279248805896) (lf 8855419025868775440412) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 5839118407) (lf 91270269943828) (lf 5839118407) (lf 5839118407)) (node (lf 16242262210) (lf 765702106002046988) (lf 16242262210) (lf 16242262210))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403519221927) (lf 9371900847131911159852) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 16375906465) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194349) (lf 1098993767329447950) (lf 16175194349) (lf 16175194349))) (node (node (lf 30238650343447) (lf 6862891436130552741904) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544570728470) (lf 9150566947541339553850) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311441649815) (lf 1157555960211685458) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702429936633724986) (lf 765702106673135638) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 51129237069845) (lf 8043618169236979400728) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074909) (lf 891801246032773128) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 7305604282303086018568) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 7453376403172240179226) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 134156257640486) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 8855220868584682405918) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181424653697099) (lf 1157533965952270358) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040943787) (lf 9224119711366920847372) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 878304192388087836) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 9371783754641110941742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 1071947981584711718) (lf 5436416017) (lf 5436416017)) (node (lf 1990867) (lf 93469494558740) (lf 1990867) (lf 1990867))) (node (node (lf 118209782210711) (lf 7600842263873569800208) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 9372081008709192351820) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 141303754948726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372076526007534436538) (lf 9076545764274534137878) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 34636696870935) (lf 6862900449926877265948) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341807) (lf 1157507577001721868) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 134151560003622) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597722763) (lf 3309935) (lf 134156257673258) (lf 9597722763)) (node (lf 1417261) (lf 9371783745845017919518) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 1157516374034399258) (lf 5167996941) (lf 5167996941)) (node (lf 1135039063399415980) (lf 7453160223793056235534) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 26939175854089) (lf 963877534855512118) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 9372062977818008420398) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 134151828414506) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440148023) (lf 1107976775717404692) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972878685320454294) (lf 8043708236831480463376) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416622745) (lf 9371927890719907987540) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 738668413341253640) (lf 16711885001) (lf 16711885001)) (node (lf 9445872510601273245884) (lf 1062960572800778262) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843104918) (lf 9297933718055750565916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 1125988426924900364) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 1062958372837965832) (lf 14967038159) (lf 14967038159)) (node (lf 3375389) (lf 1107994370991112262) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1206988891270283277) (lf 3424633) (lf 9224480031222948347974) (lf 1206988891270283277)) (node (lf 130303739076749) (lf 9371729708147047514152) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139655) (lf 1125988427864424474) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507191861423) (lf 7453232281387094294542) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252850312) (lf 1117009268907638868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133053122248850) (lf 9372026953419035902006) (lf 133053122248850) (lf 133053122248850)) (node (lf 134704738771155) (lf 1107994370789785670) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 16376496148) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558603) (lf 9371648634557661675544) (lf 102814874558603) (lf 102814874558603)) (node (lf 138001394393243) (lf 88521021857818) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 134149545558024) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881521099734106302) (lf 129753379192858) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 98967590600869) (lf 7600896313666168111132) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105533) (lf 945844441963970574) (lf 2105533) (lf 2105533)) (node (lf 1827025) (lf 1108019657879502856) (lf 1827025) (lf 1827025)) (node (lf 3309867) (lf 137454792507514) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 581641) (lf 3162443) (lf 9076689888258703278118) (lf 581641)) (node (lf 11342766245) (lf 9372026939125384740892) (lf 11342766245) (lf 11342766245)) (node (lf 117661167575234) (lf 17248911380) (lf 117661167575234) (lf 117661167575234)) (node (lf 16711753897) (lf 1071946880663797772) (lf 16711753897) (lf 16711753897))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971431) (lf 9372026947921477763116) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297862) (lf 137449960644730) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177937) (lf 747680004065902612) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832447000599) (lf 9371648630159615164432) (lf 47832447000599) (lf 47832447000599)) (node (lf 16577405111) (lf 9372026955618059157562) (lf 16577405111) (lf 16577405111)) (node (lf 122609976631447) (lf 1157562557281550418) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067229371) (lf 129753379160086) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 85837127663781805736280076) (lf 8043699234030272217112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 129753177718792) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 9224065665972369047560) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 7748542322750639390746) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 1126034058402283558) (lf 92919001325701)) (node (lf 163831125213227) (lf 8043591150937750011934) (lf 163831125213227) (lf 163831125213227)) (node (lf 113813212455051) (lf 129753177833494) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224444023324234301610) (lf 1098971776962347020) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 927848736225869854) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288719377) (lf 7896134300734210031662) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 1107976778603741222) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 15839035412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386419859607) (lf 8043591143241168617488) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825655833) (lf 9371909873022863589454) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 1157562559697469558) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227422780) (lf 7748398205363540017174) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52231030431771) (lf 7822131141761518780444) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 747686058225090572) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 8781397851398063046664) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 909820594223661098) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403045515) (lf 3441009) (lf 8781560015069509140550) (lf 10403045515)) (node (lf 97318390292621) (lf 8043708244528061857822) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629963) (lf 909815645750247450) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 6125012664882062114830) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 927851487487967304) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 9371927873127721943092) (lf 16174686353) (lf 16174686353)) (node (lf 133605361361107) (lf 1125993376136511530) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537855774774) (lf 129753780928532) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 32437673631771) (lf 9371900831738748370960) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 9298140915524447191126) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978123) (lf 7748272096877392019464) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243663423) (lf 1062964970847354902) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 270367) (lf 7379481341585722294300) (lf 270367) (lf 270367)) (node (lf 499769) (lf 1157507577135939598) (lf 499769) (lf 499769)) (node (lf 14966972575) (lf 9224263824355973709832) (lf 14966972575) (lf 14966972575)) (node (lf 3359007) (lf 1071967772995338314) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112709673787531) (lf 3539321) (lf 1126029663308562514) (lf 112709673787531)) (node (lf 8707709976289488486540) (lf 8043618178033072422952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197556239) (lf 93469495533610) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773255855) (lf 1098969578073276430) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161207443) (lf 1144034165206794330) (lf 14161207443) (lf 14161207443)) (node (lf 1387141674337476628) (lf 8043699252721969889338) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 134154915848402) (lf 945866983227408458) (lf 134154915848402) (lf 134154915848402)) (node (lf 16712130805) (lf 137455329034260) (lf 16712130805) (lf 16712130805))) (node (node (lf 120407194820747) (lf 7895918115857467949080) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015911211163) (lf 137449759055994) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 738672811387830280) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 1125990077131866138) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 9150422815860589019164) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 1157555955648282638) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 891789696731086860) (lf 1810641) (lf 1810641)) (node (lf 3457325) (lf 135256306122870) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1204363) (lf 3350935) (lf 7748398214159633039398) (lf 1204363)) (node (lf 11678318759) (lf 8043699236229295472668) (lf 11678318759) (lf 11678318759)) (node (lf 1663171) (lf 1125988427059118094) (lf 1663171) (lf 1663171)) (node (lf 1777825) (lf 6124994649384040972300) (lf 1777825) (lf 1777825))) (node (node (lf 95117487743109) (lf 3309947) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810447) (lf 9372080988917983051816) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 111061681578058) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696787118) (lf 1062942980077600782) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 46731190542357) (lf 7526956208386795044880) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154597) (lf 9298086856935755857978) (lf 16443154597) (lf 16443154597)) (node (lf 47834326425623) (lf 134153975898186) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 7748326147769501958166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539944263826) (lf 7379481339386699038744) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16845856923) (lf 141296371138568) (lf 16845856923) (lf 16845856923)) (node (lf 138003407790235) (lf 1062931984558505992) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105599) (lf 1062940781859618842) (lf 2105599) (lf 2105599)))) (node (node (node (lf 581655) (lf 3342667) (lf 1098989370893484070) (lf 581655)) (node (lf 97318121808009) (lf 8043537107742221467678) (lf 97318121808009) (lf 97318121808009)) (node (lf 14564270279) (lf 90170759233558) (lf 14564270279) (lf 14564270279)) (node (lf 136355549610152) (lf 7305658327697637818380) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 2080514063) (lf 981891930814890000) (lf 2080514063) (lf 2080514063)) (node (lf 131403384938639) (lf 8855256906177794457646) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 1157533967026012198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 1125982378402168852) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 7600770206279531741200) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577454263) (lf 9372081006510169096264) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068439) (lf 137454792482938) (lf 135804653068439) (lf 135804653068439)) (node (lf 138005018534075) (lf 6272640665065582018582) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 846764701413228684) (lf 9371927857734559154200) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058221) (lf 1107974028146950152) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 945846090828759048) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 1126034057596977178) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 9224263843047671382058) (lf 110512261177481)) (node (lf 129205167038635) (lf 7600896314765679738910) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768011) (lf 141303619960854) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104127639725) (lf 747675606019375118) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394321764490) (lf 1080971124227833896) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7583703081) (lf 8855419035764380090414) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 909820594022334506) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982863540) (lf 765703198936973332) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84628054252200188107210772) (lf 9371783738148436525072) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 9298239990318203011150) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 7453115184498247565320) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180253) (lf 7748524306153106620438) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014032031887) (lf 9297870667660967264284) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 1157540562351046668) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 7453250292487068925960) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 1107978977828323370) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624500363) (lf 3211639) (lf 9224317901636362715206) (lf 13624500363)) (node (lf 103915460059277) (lf 8855419026968287068190) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472298815690) (lf 141303083122714) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1648386740367253582) (lf 945846091231412238) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 114908697059469) (lf 963883583041880142) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308986037) (lf 8043699250522946633782) (lf 16308986037) (lf 16308986037)) (node (lf 8929188018558074372242) (lf 1157540566243360838) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775308983) (lf 1107994367903711252) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270064574955225115) (lf 9372062961325334003728) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 67624193450011) (lf 9372026973210245202010) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195803) (lf 747672307484491784) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889967) (lf 1108019658819026966) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1319069) (lf 9371729701549977747484) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 1157516373229092878) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 1062964969907830792) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 1071972171041849426) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9463472261) (lf 3473729) (lf 9076563787469136674854) (lf 9463472261)) (node (lf 10920724719606218145800) (lf 8043735265026314502172) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 696397) (lf 141297579147284) (lf 696397) (lf 696397)) (node (lf 1990891) (lf 6125012663782550487052) (lf 1990891) (lf 1990891))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 8043618180232095678508) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 17248911524) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323012656) (lf 8781541969884674048014) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1243039680132513813) (lf 9371630615761105649680) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1499191) (lf 9298122885732774887482) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1126010968322555978) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 9076491721079005593622) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 141298251137032) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 738675010411118600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 7453250302382673575962) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 1098993768940060710) (lf 22541666230281)) (node (lf 11342749833) (lf 6862972508620426952734) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 765700457405693974) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8781397853597086302220) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863553039) (lf 963877532842246168) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781442908838841073806) (lf 8043618181331607306286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965261) (lf 1157540564095877158) (lf 7583965261) (lf 7583965261)) (node (lf 2023667) (lf 129752707055636) (lf 2023667) (lf 2023667))) (node (node (lf 100615985488019) (lf 7600833256674315042832) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 9371927886321861476428) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1157560360137310318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034555501002938) (lf 1062940781591183382) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 990895282853224588) (lf 6346391615862070296604) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091053) (lf 88520081440780) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 1107975677414391816) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 945847192219435046) (lf 3375377) (lf 3375377)))) (node (node (node (lf 900812294115631236) (lf 3244399) (lf 9224281857446180896810) (lf 900812294115631236)) (node (lf 1053937981860438154) (lf 8855274911780210950174) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8634058123378647646346) (lf 90170759266330) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057627309) (lf 738672811790483470) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1187857) (lf 981891932828155950) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 9298239972726016966702) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 141303083253802) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 129753512460308) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 7600977371862391160848) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639129) (lf 8043744303011894837332) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 9224002615577585745928) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345131196) (lf 9076689879462610255894) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122608365592727) (lf 8043537106642709839900) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819292319) (lf 1157555955514064908) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 9224137723566407106568) (lf 14967070927) (lf 14967070927)) (node (lf 3277083) (lf 129755660976198) (lf 3277083) (lf 3277083)))) (node (node (node (lf 42333143965709) (lf 3309943) (lf 1099009164250562630) (lf 42333143965709)) (node (lf 130304007577741) (lf 9372026940224896368670) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097464460) (lf 141303619993626) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 1107975677817045006) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114908697043081) (lf 963886881576763476) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308986003) (lf 8043735279319965663286) (lf 16308986003) (lf 16308986003)) (node (lf 48933972369429) (lf 1157555959406379078) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144050661371822262) (lf 134153975185428) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407194837147) (lf 7379400274593406222360) (lf 120407194837147) (lf 120407194837147)) (node (lf 16845873339) (lf 9372081032898448162936) (lf 16845873339) (lf 16845873339)) (node (lf 67626072629275) (lf 945830694041583624) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204310388927) (lf 891802896508174362) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 95119098552453) (lf 8043600157037493141532) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548473) (lf 1157533965415399438) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 9224317867551502254088) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195179) (lf 130857722740846) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 122889) (lf 3178821) (lf 1062958374851231782) (lf 122889)) (node (lf 97318121824421) (lf 9150566931048665137180) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762757857351) (lf 108862456250388) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16712081609) (lf 891802895568650252) (lf 16712081609) (lf 16712081609))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221903) (lf 8855419034664868462636) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 17248977060) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107185) (lf 134156257443854) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47830836387863) (lf 7379400270195359711248) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 9298140900131284402234) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 134154512769106) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204713140467) (lf 891802896239738902) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 33537051025421) (lf 7822320290746845429784) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107765) (lf 909815644542287880) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 7453178234893030866952) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 7748524308352129875994) (lf 3318163) (lf 3318163)))) (node (node (node (lf 84122371432581) (lf 3391829) (lf 1126029660355772454) (lf 84122371432581)) (node (lf 1400875) (lf 9371729702649489375262) (lf 1400875) (lf 1400875)) (node (lf 181425459003467) (lf 909815645481811990) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846250187) (lf 7305676342096147333132) (lf 16846250187) (lf 16846250187))) (node (node (lf 96216999387275) (lf 927848736091652124) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 9298059828740921819182) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 1157555957258895398) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320629) (lf 108862657576980) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 819742003801809042) (lf 8043564121643404345360) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9076653869361651826838) (lf 8043744299713359953998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 137455329353850) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 9224119716864478986262) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 7379409283991684235292) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 725164211797442572) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 7453232278088559411208) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 1107976778805067814) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10403029131) (lf 3342703) (lf 1126029660624207914) (lf 10403029131)) (node (lf 11068316686594672508940) (lf 8043681222930297585694) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12249052440094493458444) (lf 765700457674129434) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080994218401956012) (lf 1062931984961159182) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 44531361882121) (lf 1080971125167358006) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174686381) (lf 9372080992216517935150) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 141303620124714) (lf 185823505596499) (lf 185823505596499)) (node (lf 69826975031351) (lf 1125991174495322132) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7969822190145161576584) (lf 9371873810140984098832) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 9372026969911710318676) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 6124958618387998687240) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 8781559988681230073878) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 9371720694350722990108) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 88520215658510) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 8781541966586139164680) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 1126008769500627014) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1207006484530069517) (lf 3449251) (lf 134156257935434) (lf 1207006484530069517)) (node (lf 130304812884109) (lf 7379508369780556333096) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028331806795) (lf 1157562553523453978) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485263) (lf 7748380186566983991310) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252833928) (lf 981902379597906006) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133053390684306) (lf 9372062982216054931510) (lf 133053390684306) (lf 133053390684306)) (node (lf 134705007206611) (lf 1157560357452955718) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259286072) (lf 135255768875028) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120409073885339) (lf 6862900447727854010392) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325099) (lf 17248911393) (lf 12819325099) (lf 12819325099)) (node (lf 138003542139035) (lf 1107960283042840584) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881521099733975230) (lf 1071946881603321882) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 94569275629700) (lf 7822257242551085383708) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515697) (lf 129753177767950) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 1126034056389017608) (lf 2105567) (lf 2105567)) (node (lf 3326251) (lf 134156391841902) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 188431) (lf 3195211) (lf 9224263840848648126502) (lf 188431)) (node (lf 97318121824393) (lf 9372062967922403770396) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661570228418) (lf 17248976916) (lf 117661570228418) (lf 117661570228418)) (node (lf 16644964552) (lf 134151425589260) (lf 16644964552) (lf 16644964552))) (node (node (lf 7527046286980976582794) (lf 3539327) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015105904783) (lf 9372080991117006307372) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 141304022728826) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177905) (lf 765694402843820052) (lf 16175177905) (lf 16175177905))) (node (node (lf 3691241495) (lf 6346391609265000529936) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 9372062984415078187066) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 141303218012270) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067163835) (lf 1071946881334886422) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 85837127663781805736230924) (lf 9371864807339775852568) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107381) (lf 141303082975240) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 747687707224096776) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 1062960573069213722) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370117) (lf 3375457) (lf 7453376411968333201450) (lf 110511187370117)) (node (lf 163831125229611) (lf 6863008537417445982238) (lf 163831125229611) (lf 163831125229611)) (node (lf 129207314784459) (lf 141303083089942) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091627) (lf 7453376395475658784780) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113811198713999) (lf 963877533244899358) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703087) (lf 8043708253324154880046) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 1157560355305472038) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 130852890460180) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386419851410) (lf 9371756716550672252944) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120639543) (lf 8855419053356566134862) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 630578715964833800) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 1062942980614471702) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86441664369572614550798358) (lf 7895918118056491204636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 765700456734605324) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1098969577670623240) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 945849391242690602) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11476787339) (lf 3457393) (lf 1098989373040967750) (lf 11476787339)) (node (lf 130304007577771) (lf 8855364983772758523934) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793849485) (lf 1157536165243994138) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574799) (lf 747687707626749966) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072136) (lf 963880284506996808) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12550856885) (lf 9372026952319524274228) (lf 12550856885) (lf 12550856885)) (node (lf 120410819158163) (lf 1157562554597195818) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204444672243) (lf 134151827439636) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50029859676187) (lf 9371909838938003128336) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 9371927891819419615318) (lf 1531963) (lf 1531963)) (node (lf 67626206978075) (lf 1062927586511929352) (lf 67626206978075) (lf 67626206978075)) (node (lf 69826975227999) (lf 9224317875248083648534) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270365) (lf 7527055294175667142684) (lf 270365) (lf 270365)) (node (lf 499761) (lf 725164211931660302) (lf 499761) (lf 499761)) (node (lf 17114587295) (lf 7748542312855034740744) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 134153975922762) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 7822320299542938452008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197523471) (lf 141298654019626) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374734) (lf 9076545759876487626766) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1269907) (lf 1135039060579942512) (lf 1269907) (lf 1269907)) (node (lf 12416622757) (lf 9298077849736501100602) (lf 12416622757) (lf 12416622757)) (node (lf 134155184283858) (lf 1157540566511796298) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712130745) (lf 738675011350642710) (lf 16712130745) (lf 16712130745))) (node (node (lf 120409073901723) (lf 8043492068447412797464) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610987) (lf 725156514947497992) (lf 138001528610987) (lf 138001528610987)) (node (lf 122610245001371) (lf 6124994647185017716744) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056895) (lf 6272640667264605274138) (lf 1056895) (lf 1056895))) (node (node (lf 30239724216359) (lf 9297996768450533867548) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 134151224279054) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 945832893064839180) (lf 2105565) (lf 2105565)) (node (lf 3359023) (lf 137455329378426) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p34622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182420083ff174a03d406889408f271acc1c380ff05f11e3e67d84791a611d9635490aa8da301740c644a9a2961a3c2548d008d1f1e343c486290ca512a68a4914b0f1e1e343c587870c0a17fc2fb8d130f2e1a3c3c984a9218e34a42c486d10cfe1a143078611054e32cc3f987650dde42442948025187d1fce02e8bcb0c1218142fb840107fe1fcc8a0841b0a5e10a40e180f7018d1fce30285f70a56115459647938f1a1e1c2b488211a5112a68a591490f1e344c34784a90fe61e4c41744a9a292452c3cb8ccf0f1e344c2ff85f7218e34a42c484a90da12086318867e8fe7135c68947f1870e060a347c5030eca3494282914119d512a602a806b014a2ddc3c687870efa1fc4410823f047610dc1af870d09522b2c5b380ff0586063434780bb10c6258c3d087b701b91e560e181848ecb1e343c58787225219fa368c709199e2ddc3c6878b0f0e1df41fa83ed18ce0e2c1b4823f16322c545898afd0fe21fcc2e384ab0b4a1e4c3ca882f0f9e135c0b586d1228a0f0c89b87648f2f1e3c689878d0f0e17fc2fb867f0d0a183c3188d290b1215a43cb481780ae1fb607f800c8f2f0ffc1f682ab1a261e343c587870c0a17fc31082030dde349460e84f909e22d4c5aa86d315dd1e3e3c687870f1e19fc34286290f2e32cc1538bf908f633ac8a88c3f003e2fe23cbc60f0f1a1e2c3c483ff07f607f4310861f008208d40f8908e8f1f1e343c3867f0c521a143189155187e333c30784090bee10041ff83f507da009c675841b020600348a98bf9055607648ab8057179609f43c7823f06be323c17c820303ed1e3e21084090fda1fd43c78797102e209422a84370822156c27684e8a2af333c69485ff0bee0fd41f68c670716163c2b78369036629328a9cccf1a5217fc2fb840107fe0fd41f69152a2ab333c69484090bfe17dc20083ff07ea0fb407e800d22a233ac23d8bf922a7015402e80b7179609f40d68c670716163c2b7836913f2250c0368a8ea297452c68f51518a4245028a7c10100ba00328a6c56909a9452e3c687890ca6183c69690ab192545268a3878d0f0e347c31a867ea28f1e343c4862f0ca527563c385db0c1927464e88393071e27524e8c9d1073627fa8a2c7830a72170c2f751438f0614e42dd85eea283101420f513f898210b289ec4bb224210b20bac3ed0bee075a0b8c17502e2003289dc1e703551be62f786f9108544e62f78761226f225c41f51358752079c0b981aaa267079c1d183c5080544c6352861483130b2c13e41878312001c0c3512f8bee17e4201512d8b6211a2609cc131822100a895c80b07c544a630786eca24f139427386b10b1d44961058234a22344441f151238d461bba890c4050019447e1108336a23b1abc17b511b80ae026288cc7a310951be637c91178f3a21d241bc88f106d211e3d088470bdd44562f9849ea2271ff44308890a223202444bc899112d443e21d858aa21b3fb42b58fe2a217223c401510982d6441e41787cd90d61f32882c62b0cb12eee1bd83230d660be25dccbbb1772100a881c2d3074e07b413c5101993a327c20150ff8d56185287ec6390c2943ee1d382d30805054e0f48152a1f318ac30a50f79942328c20150f58f9e214c3f94aa7886a2a9c11e50f383d2155c0ab50f183d2055a0e8c1e507920742877c43721db42e441750eb8fa243a641e8886a1cf18ec30a50e58c6a1852871c4070c761142870c639070a094a86fc6310c2943763b386f2a1b71e1434890d987c6217c430880ea1af223c42d50d5905e220e4358882a1a701641318098a1a31abc30a50cf954e10da866c78d0f121e1c5a68661168d33ce142828917d51e460fe878d0f121e1c2ff85f707fe0fb43c886310d661cac39683850cfe1a04155849319e6162a3ccc7990fed432e21c90c9954e08fa863c631218b1e343c3867ea17321ac41047918f121e1c3c890b90d661caa85cc7910bfe17dc85c858b2187101c860c6b30c2942f6854882a90ff1e343c490bc8f7721fc3dd50bf832205a2419c83d106520c64298830a17b099432a50bb850a08ea85cc791216f1ac467950b58212307a859c6050bfe1402858c00d048a07ea087c191021d42be010802917dd1e9e43f87a6a15b015406450ab8f161e2418386c6a12b1f8c21c4cf388121852553c7f50fc720f441247918f121e1c307862b0c6e18e4679872f1a0217fc2fb858b0ab607f41f683ff055a1844307878d0f16333c68f8285154e10e440f87910fc6040c84a82f8954f07f43c6878707f60fb4239847919d6429c20f8d250a4230fc19b8311154e197c55550a990fe205a853c78b0f0e147c37650a580aa038c06450a182060be284cc78d0f16187a060c6090c0a17dc20083fb01fa148420e841f027604fc25180c1001a00fc0ac5095861e42641004cf38c7218dc31587291a020d7c63390a119ae34b40fe83ed07fe0ab414290810fea1e5c41280250052429484a810319e6423462350a58f1a1e1c5638acb0cbe10e2851c0fb00194286307878b0f121b1c1838c8ea13f064403c509d801e426e02a800ca1330834310481b9102206a84bc86b0fe142562b58d18a1271bb4848c32d0a59423e3638d22a11b1844307908b8a4213aa844c025005230d2843c8810fc5421662182851861420e3c68787053a1a02840c285047d41fe68a8285195d) (ReplayFast.packedGroup 6 0x1ac3c6878712021e2c3c485ff0bee1004006805900aa015c02d908f02ea28745378cbb22c605dc0968b610b8a1e840af815d16ce2c742c582df0d6a1b1a3eac287196d1e863c487870f1a2db41ce85a703be1df41fa83ed033a1f543ed87a50f421f7444981bf0e7a0edc384838b1639458e3c487870f1a2db41ce85a703be1df42ff85f7077a458c0ce87d50fb61e943d087dd112606fc39e85c10e12163c5b35163877a1e1c3c5878d16d60cfc3c48b6d073a169c3be85ff0bee057c5b3858f0e121e4439e83131116458644c880499771e243c3878d16da0e742d3840102ea29bc088878b16d61df42ff85f718de30040af81b916ce163c38487910e7a32ec44583290f4a05dc402833f0625457e302840107f6003c0ac508f8bfe10041fa908ea2bb10041fd860502a9456e43d87c790921f1a8acc0610019067e1ce819e988f32ec62383fb07da0cdc69a831102ed455e3c6878b0f121b143078654a2ab1e343c48654a2a7452c41f47b58f8621dc421479f8f3e1ed242cc859229722643ee51498296254c0cf48679102219a8a3c4a32281451602b8174a26f08bc0fc512d80f6003236ac78b0f121e1c5b786d516c544a62f786fb222e210a86bc78d0f16189a4cfc78d0f161824302842d0c3d200e1cb82fd0df6200c44788728f731e343c582250c411e8e3d187b88117267c0458c8ea18f1e2c106878d0c4142ce3c587890c0a17fc36386cd0d4e13e23fdc2c30736096434990d70ff542ae02b909182060032847c0570355420e1f1880d19ff1e7443a86fa96ef0d0c3be88730df52cce31a90829663182420083ff008e03da595c78d0f16188255dc78d0f160874310499f81161d94691408b933e022c3c4878d0cb61e2c6928b00933f022c4cf87890f1a196c5048b0104ca1a3c0fc821d1a5a335c3c383ff07da0ab465d828515752c063c4878d16ee196a504c78d0f161e24363860f0ca5254e3eb888f0f81022e3c4878d0cb609a4035878716621df430485f707fe0fb4329868f0c5618b45808a090116254c0f182c9096e1a4c43187a10f6e037405282b109462aec0578b2a96031e1c3c48b350efa17fc2fb83f507da077c2d3839d0e82224c3d087db033a056c1c5858f160205845974adb8f3e217a4cfc7890f1a196c3c5878716662cd43be860508020fec56d80911412003c0ac899f17a715141a48b5495b71e2c3c38b330f122cd43be86050bfe10041fd83f516ee00440f98adb02b206bc1a1899f141215145aa4b7787fe0fd48a3827895ef1e343c586210092187a57ac78b0f0e1bba578c42121312646009800c9283181420083fb214605520bbd09902ee2504691878b0f121aa43624941928200ac3028609085a1e1c0bb85ff08020fec60e815909f226440a18c3f01fa2bb6290813a94f3019400649418f0e1e2c57b8177173e2ddc214878d15ea2bc44a0885d0f3a1f9c57685451322012410a8a7896ef0d1c1a48a7900922642576c177173e10a43c3878d15ea2bc44a0885d0f3a21d43c58af715d71df437d494182ee1e1c3c68af50efa18242ff85f70d261a3425784ab096e19745758aed128211c407184a495e30b1c1648a79008e250246cc60508020fec0ac453d859212dc07041778f0e1e2c57b86050bfe23640bb853d09f22bc2572c56f19fd27c616484b70d2512ce1cb874082ef1e343c481770ca619543c385ff08020fd425989f1012e06ba259c7870f162bdc3c68af50f122be43be860508020fec2d3839d0e822d5444683e1068e0d243cd8a791322216c0ac8693009212cc5724b55873a169c37d874110e62bce447888c951b32140148c7a903320f440c48d982ee1e1c46c87c98d6a18523cbc6a70c290f7e3d187c882ef2a343cb878b0c1e1e24317862b16aa1b143c686050bfe188430f84f900d61e1c46c83f507da040c17c838b00ae05dc020c041001905de0ad87870f162bdc3c48af90efa1824302840107f60564216899103c20d242a286fb10e621d43cd879d0fae223442e83df02ee27c4577c5a7073a06721efc7870f1a2bd43c48af911b21df457984eb0b3610643a08aed07be12ac3494a8d8c5e2bbc3cbca8d0f2e1d9460f4a8d8f0e1e3457a878915f21df40358275151a0b0c1cd82590ff61ff43cd879f10b622443a085e70d251e5e5bb862d0c1e1e1c3c5878d15ea1e2457c877d0c1217fc20083f5035e27c42d3839d0e8222343cd885b0f2e1b14896865b15d607b42578a79058e1a4a3cbc78707ea17fc200879696ef183c3c3878b0f1217fc20083f50d8e2ddc60f879797a606bc3cb89f101fe06446374d2583da18825d2c1610e1e31da5bbc62b0c5e183c03587870f1a2bd43c48af90efa18142ff8b5504ea2a34161839b04b21ff4280879f15e222442d0c5a10e812d561fd83f507da0c3417a82f301fe0e2a5a9c7ed03552bbe3c4878d0c1217fc1ff83f504f22bba596c78d0f1218242ff8aef8caa196c31684688f2f1e1c1fa85ff080206bc4f88bd3183e06443cb8c6e8fe717fc20083f5035d1e5e3c388d90bfe10041fa8c1f035e27c43cb800d0fe6325a410c38305e11fce3c3860508020fec859801115e2056408389908f2f2f4c3c3860908020ffc1fa87f300c6017407987970412250410d806d04f22a323f9ccbb0f0e0ffc1f6806300ba335c60082ab05062aaa3cbcc010f0e)) (q (ReplayFast.packedGroup 6 0x1e24045865b0f4901a630483ff080203cc2ff83f5035a1e1c034888d08da022c5048bcb0f3a2472504cc671796064460e488d8f1a1e2431786548f3722343cd885b0d2526a61a38901a1b21a4a3efc7df00ce2402498c16102ba29b2480c78d0f16188430485ff08d2202c0f690b290170ffc1fa8b0104fd1f7e1fa83ff0fbb1d9413c47c18f0e1f044f347d786d208f23e0c7890f0e2b5c5658ba515691ec60b08c7681a71e343c587890c1217fc20083ff07ea017403180f3035e034c04587a51412196c88186208f4b1e1c1ff83f5179609f43d0c79d123a01cc498479d80de01c44eb40d380ca17fc304846880f71e343c385ff08020fd403d80d3035e287239ec65b1795034e3c487870f1a2db43c58b6b0efa034c5e989a88c4f0a6c10343db815a2fe219fc6050bfe13e2121c2790ca9034e069811122b9067e26c84f882fb0fd41ff82790f1a1e240b8c65b191d0496033800c81ab017c00640d381a61e6c3c3878d111a1e245b6839d0b4e1df43a040d38f0e1e343c58b6b0efa21cc06989a90a8a0d2437d40d38c0a10041fd815500f61e1c3c5878d0c1210041ff80d312ca03dc02180450c4d034e3c3878b0f1a2dac06a8b6101a62b7c0b8817d068e0494542417d8f0e1e3406a8b610f0e1e343be88730f162dac29c86fa824b10041fd860502b200ac3c3878b0f1a2dac29c88410f621e245b685a703be24043be8049007a2c9425a85ef2286037c2e28b67014a29bc092817502fa00320b8c07b0f1a1e1c480860508020fec16282c1057a2a1454e8ad12206090c0ac803d128103563c3878d10161e245b6839d03be1e2c5b5877d0256049c0968a6f02ee0cfc1de83e30f0e1e340698adf0f16181420083fb02b203540b889650086189a0b8c07b0f1a1e1c48082c505820af45428a9d15a200f48818243001903563c68787008a01244b282c51509034e40587df0f821e243c3878d16da0e740ef807b0f162dac3be860908020ffc1a181711352067c2f085390a822d84592915d025604b45378177077a0f8c0e080a501e6259406a878d0f0e18141fd83db058a034c54281c1009229bc09590f081ab1e1c3c6878b16d6067c2a08b250a722d842f087c102e226a41a1880b0fbe1e245b6839d03be01ec3be8bb5025604b45378177077a0f8c0e082c501aa2a140248b80833f1e1c3c6878b16ee2daa0b8c34303be1514082814680f71e243c3878d16da1e2c5b5806b0f4226a40f08545069230b456f807b033e01ec3ce87870f1a1f5c53787a11352078448085ff08020fd40d5815b00ae05c439e800d163a222c0b983b70f4a2d9c3ee85c1037d1cf63c487870f1a2db46168adf072e1e74480877d00ae05c40068b1d02e62d9c2cd870f0e7901ee3c687870f4226a43eb8a6f022e2d840888c2d15be1e7403d89010c0a17fc2fb840107ea32ec2978103001a015402b90b5020a303c0d98bd899771e2c3c3832b0d5e1bba616c07b07f60fd455d830d0f161e2435486c50f3a1e1c3c5878d16d61e844d483490a8a1e245b689010efa18142ff840107ea13e4081800d00ae06ac5aa8a1c8fd321843f44b5783c245225a4c78b0f0e448a577c0f912a7015c006480590ee1f0a3cec7870f161e345b587a11352004c57783490a8a1df459586fb10ea1e7440688710f4a201485987d714de01ec0fe895302ee04541de831295df1e1c3c686050bfe0fec1fa8b568faf01f43c3878d12022bb400680130f4226a430285ff07f60fd43eb8b5695db17dc20083ed01f603fc0ea47d7a1661aa43c3878b0f1a2dac3d089a9069215143c4877d0c0a17fc2fb840107da000c0078b2b0df61b144cf887310ea13e43cd879d0fae20344a982f915de2bb40ea4aef8f0e1e343d089a903c201ac3c48b6d02b605b45778a1c92a701ec3c3878b0f1a2dac3d089a9069207843c48b6d0efa0b7c1018b1d15a20e4c1da83e3057a0ae44b280871539067e50e85a7020a067c4a981468f2320341f1407d880201548a2407b8f1a1e1c48090851692428c3c687890f0e10041ff83ed00b2015402b8791055605d45688a6f0156259403e807b0cb6333c8b28cb296931e1c3c687a1135230b45a487911202421400685ff08020fd48448adf1976307c08280ff216b06ac50e4cbb8f4230b43c3878d13522d243c88901210a0034844878b0f121b1c3c687870c0a17dc1fd83ed0d461a9c19b852f197542263c687870bee10041f682e101fe05dc0ea811514dd42163c6878b07fe0fec009800f046a18825abc501061a2d5c85a8ade8f231e243c3878d16da17fc2fb83f507da016402a805700b62f9c3c8838b0b1e302458e870f16cd2d2661687870f1a1e844d489010c1218142fb840107fe0fec1f680a503b229bc08b811503662d840bb908521120034009800f046a03d486b8965085a02b420c8b48a113016402b8c5922ca3152842c78d0f0e17fc20083f505c203fc56f81ab181e041450e4c318852187a616d089185a01643c68787120230a40098263001a30c430a8c3f85d207ea618c62f187d30b6616878d0f0e30c48b28bdd22ce2b4484284990d09459e6168c3122ca2f743c3878d07fe0fb415684990cfe18a461f51658f1a1e1c1ff83ed014a0a0c1558ad0a1134224616516383c2052c070908f8f8621dc3d94cbb96c204740bb47a1a2ba03ec8af915d0222) (ReplayFast.packedGroup 6 0x307a0b9c6ad214d02063c4878708020fec3028159135601f42ff82c3010102363c3878908020fec3028159135601f42ff83f5035e05cc040c80b144101fe03f87870f1218241ff8401011a03d44b485ff07ea06bc0408a2082e72ec45c380d117b101fe3c4878700fe288430483ff0802023407a896901031e1c3c4840107f618140ac89ab00fa18242ff842d0a022c9c5ac8031020e2e1a03fc7890f0e240c04081ab14e201fc0b9800c83571e243c38903080217dc1f681d903ae2bbc0b9c0930122179c54f40818f121e1c40b8b270c120ffc200808d01ea25a4001807d0f121e1c48184010c0a17fc2fb83fb07ea05640d589ab15de04040b9803109f614b45b48b9b16b2133c5b1407f8f0e1e2430483ff0802023407a89690f1a17dc02d807f0102127c32d83db1699205e046879a85871e243c38903080217fc1fa8817035502363c487870f162dbc84c82c32132217404687870f1221d442f886110f21e2c5b7877d218e2a1c02489ab0a8a1bea43ac07b0efa1a4a2f3c78900fa1e3412a865b1a450236015807d0f121e1c3c58b6f00f6100430486050bfe0ffc2f485e7096e12bc4b48b3501e6011c022808f011a01ac54389ab153e28841a3839916ae202e083880a90bb01ec3c48787058e0b24543804712d1202e2808b588dab218c29ec8490f6d136e16484b701b901f63c487870f162dbc3c6877d2132136c03e89ab0692151437d887510ee217429e8b310c4114f603d87890f0e1df44f8896880fb2bdc03e44db80fa1e243c384db15ee26aa26dc06b00fa00ac3c487870f162dbc03d877d03c20d242a286fb10ea21dc3d984db0a7a25a226dc78b00fa42643c680470c410cfe42e89f080fb1e243c3878b16de1df420086090c0a17fc1ff83fb02b226ac84c833f0222202c2168069165601f40018013046a1aa419486c50276148427c407d8f0e1e244d58903080218142ff83f515de06ac510810716b213e407e8521001a01f409c433fa1321824302842d09b642643c487870f162dbc20083fb0c0a05644d583490efa151437d887510ee203442181e100f60ffc0348b2b002642cc11a86a919761b1419f89c90daa2be416f820316422b5c15f83b507c60e441c78a2101222a7a4e4c07b0f121e1c3be841909b22d345b484ab0b7a17bc2ce85991442024c59a44dba1321e243c3878b16de10041fd860502b226ac1a4877d0a8a1bec43a887710860784481807b0bfe0fd44cf8069139210645a684ab0d521b1427c84d909b62da400685bd00ae17bc0d5859d144127264cf80690f0e1e2430289030f1618242ff85f722821aa4362861509f2040c00684eb00b6015c02a858f0c62128a3cdc6050c1210b2161c34706922a1c02489aa82e308d45954069858605c403484050f1a1e243c386090bfe10041ff83f5035e272407c879b0116196c39e87a101e603dc0e1800d0f0e1e8401b89d71413148409c473d8f1a1e2439e49c98bfe0b0c1fa8401035e27243cd840107ea17fc0d7878d0f12022c32d8bcb13af344c60e87870c0a17fc27c84f1142201cc54a49c9858605c4034878d0f1217dc20083ed02021e6c045865b179611546808583030a28740ec479b8c1217fc23484710c5a455236ac7890f0e1b543cd8b62901707841a48545028e456c37d419b8b4e0e743a0819b11261f6e42487da8f3b1a8c30a42c38eca0b0a3cdc11d18950b0e1fa840507fe202c13f864902fb1aa430a4171880a0fd41f6817d05860e2c3b286a90f1a1e243ce89c902e10b0e20286090bfe1a9416186150c6e18ac23642c38e120b0c3b2880a858701ec04584af0bfe0fd420081ad0f1a1e243c3877d0cb6282451089d70b4a1ce4161879a939318242ff879d111a439c236479d848e18520bec5ff07ea10040d680690f0e05f4536879d14de183c1288a8b150a24c4628826514a924c64988a1b1402058c4e44a858c1217fc2008a8494ab01a40be8a6d0f3a29bc3078a8b04a6094430485ff07fe0fd41f6846d04fe438c50e848d15760aca498c93114aa057c58c4a8b8bfe0fd420081ad0f1a1e243298a090f121e1c5108a1b14021c3c6944a6f82fa29b43ce85ff07ea10040d68787087e18bc31d8c67141234a4680856f143529b63c487870d4a18e4396479d82fa17fc2fb858f0c76163426fc6a7087f101430a417d94da17fc1fa8401035a01a4202878b0f121e1c30485f707fe1d94354827902fa1cb431b862b0d8a162c23684d909be1e7420e800d007603da0bec3f507fe1d9413c85ff0bee163c0be86090bfe10fc8aa847094db17fc1fa8401035a1e1c30285f707fe0fb4536876504f231445378b191402057c52a8c8f03aa455c06984f894df0fd43b285ff080206b403487870c1229bc50d893102fa2a160ba8a1d08d129be1fa83ff0f121e1c1fd83ed02c22884387910094db1e243c386a50e5d287620286090bfe123c22584510fbb18b423840d3880a03f4353908a80d30ffc1fa806900be1f7406947df82c631da3d2c7890f0e17fc2fb858f0b1618ac358872c81a701a403085ff0f1a1e2430480d3088711a432d40d380c218242ff846d0116340422a8bca80d317fc1fa840101a606b43c687890c120ffc07987df00d2019c3ce843d0886431432a83ff07da0ac4304840101e61e1c6678bcb17f2347c143893b13ce01b4545479d8f1a))) (q (q (ReplayFast.packedGroup 6 0x17dc24e878f16c2110c5b58b33880217dc1f68b6c8f1f17fc2fb85890c122c9424e805f0c0a14ac52f8b6f1622344457f878f0706239c599825096df17dc3048b25093a29be0148a6e961f33ec67387870bfe17dc6718589161e15a45a14b6d87060ca40ea4b6b80be0a6c066444380be110a5a9c78b0f0e18142fb8b5296cf18e45b34aff8c1217dc24e8d110f1e2bfa590c63916412bfe2fb85ff0b1618142958d111a3a2c4457f8c7696cf1ac430a47c988121f22412c71521d220925b1c62f04d20942593cb0f08f22fca537c5ff0bee1c242c486050a562c9c655847914dd2d8614d820a968f0e0c2c64ab185361854176820a94bf2c945584a5594aa29b452f4b0580f61e343c48b0494bf1e243c38a5e960b2c143868b4696bb017c06641af80c610042ff83ff07f60fd41f6838301fe0be40c6818b066e070c00682b3049a02440d74b3381fe17fc1fa818b001a02443e14aef801e2bba592c7870f1a18d434082a116662d745928be696bb1e1c3c686350d020a848574b598ada13525abc4070c292d4e35790930ddd2c863c487870d662c825a6c56d09ad298653080ab12ad2d2e01e8136968b343469e8a9919b52cf6200860907fe03d400780f296771b1c2804b398b061142436c85310d922164298884966f24ec0568a36962333ec5888d3c964f2c9c65f4b258046329a587cb25161e33ba3eac7d505060a2466947d58faa328a59ac4010c0a0fec008815902712c9e6538505195d2c9623e847f19c52c861c2872c963b329c1888c349623141468e4b0f88f6341254fc139153e0312572cb0f15ca318a587c56d0ad2317a584c5ff0bee163c0808588960f1d644984b018f1a1e2403d8b650e1a2c4a537c7890f0e2cec59e870b166d21ae3c4878714de29b4588870b161d213e435884e95ff15ac59b4af98eb21c5257bc56f087129be3c4878714de2c32570c84d10592a7e8af84010c120ffc54f4adf8052330a56bcad715c233da56bcadf15ad2af65a58ac10cc22d12543c78d0f0e2a1c55e4ae199ce142461a4adf8a0a142c61d4ad79a36141c6254ad18e2a435426b4ab1805232da444c0f9038604fa3fbc7f70e2a201c4444a9f806e03da54ecab10e1a2b3a54cc7890f0e2b145618a958e1a1c2c8654a8b8eb219aa543cb3d0cc22ce2542c1c3019929c612a86549103207c335884d91022132537cb5d0e1a2d7a536c7110e1e01f252fca5516861c345a04a558f121e1c5818b090e162c1a51ac78901162bfc3858afc933f1e1c03e8acb0e1e2ad249cc65f127202b451a47df8cbe2b1a0bac3ff014a0fb4158842f0bfe17dc1fa838b0b1e1f7c0ba8aad16060a1c5084175885e17fc2fb858f080202940ba847d1422293405a8aae8fbf10bc2ff85f70b1e100405281750f121e1c4eb828708fa267c5628ac3157e1c343ef4a21951e1c3454c4a1d86be156c4f2d0cf04791ec63d886638cca198c03d47b18f1a1f0432f8ab113ca1c443d84a1198d615bc69849d798d60da469849c99266253c05a8924926f26ac49480b5126d26ae05680af1465267e3c6878714c2297c3308a3092cb077c083834502951ae635c861492830b5407949038cd2236621a87e310a921fe2e8877a90eb175c295485f864a0be41e4813690bb13042d5860c8d231e143484817899203ca405c6c30b661d423f9c78906ae1afc38347c383ce06ba3dbc24103111ed616a827c8e7b100c17f82788bcf1abc08184ea8b430e7439f44fb8d5643e2267c12d069e01fa1edc5490baa12ec30643478bde454c0e042bf868e24ec15f8964868f0b2415e8ad0867f1e042d04243869215142f787b5028d055e02d844a80ff15340aa407d87ea0fec2ff860508021e1c3c4890300fa01fc121805f02ae0cfc4d58501068e13ec5ac81af1442042c570830d0022250219fc4fb00fa1e243c384010c0a17fc1fa8501068e0f6a0abc07d0f121e1c3c58b6f0802182430285ff07fe0fd41a380f712d2078c0ab811111b226ac1a48545067e21dc3e181470a020f6e0d783da82af1e1c3c484010f162dbc3be860507f6055c4d583490a8a33fc19fc7870f1218241ff8401068e03dc4b4807b0efa0cfa121c243068f1e243c3834700fe01542f383f50f0e1e242ff8401068e01fc02a890316a50d1e0078013068d090e03e8243099e004464b44cf8bfe1824267846900fe01843c487870fe6179e510807d0f121e1c48186050bfe14045ac84fb020e25044d544fb80fa307a267c7890f0e0ffc1fa8b35099e09f454f873d00e61fcc51044cf8f12090c3c683ff07ea196c13c822f1655090e3c48787080218241ff83f501ee25a412184fb099e09f227dc7870f122cd454f80710e79133e3c3878904862cd430483ff080203dc4b481e300fe029403d878d0efa0fd41f6865b13e209e4329868f10c62aec3168849055a1edc56b84db08aa332465582851a09090e30483ff080203dc03f87890f1a17fc1fa83ed08d211c4030862d133e123c06490c5055a2aec12144438536094a1edcb59020e2882040c279088501fe040807f213210a41a3c07d0f121e1c20086050bfe0fec1fa830d02b2140457089ab183e04245ac42c38c5e21fa0d5c3470429020603f87890f0e1e2c3c684010c120ffc0408969186203d2040c07f010210a40408011019e0236117804e810301f404680130102) (ReplayFast.packedGroup 6 0x42da8b5c0cd018e45a616780f6a2cf006c0128d80a2cb11e421a515d8036374a8adc01d1b714556183901aa2a701743f6514f803a39ca8a4c5db09391eb63d68826a28b1a948455143826e44d62a68158a24f3e0400e8d90a247006c6ca51198e7e2bcc8955117845e10a469e81f708360b5c65151118b0a040467550ab881242aa87dc409229d43c60ea80cca1df0e9c16584029a231cd439685ad1a212f1e5e38bc5080531866318c61080542be857823aa1d31a943618732a1c700746df50d9854e424a86bc4052181434e295813897971acc1818bcaa19b0d542a98154a18f0b5c35050b7860e07e285ac0271e6542ce88b86faa15f09540fb50a7897a106a84cc1310a5d424e10e8206a11b44443b1508b860e0bd2844c30903f14216009909a9a7b08bc21486228e631cc44134d319e2e081c00c82251b4534a60138f129a471e6442b4d1f8fc621ba051c52122a2107425d80a2999300746644d1d850208fa051c41d19d6109c2bd409f8146000404f4d1b8d6213a4273850f0af5344e399872d07a221fa688c3ab0ea934361a887069a03121467fc425083533ee08182f699ef026c16583ad04f533be31890b68af715cc2bd860c99d71ac42754ce78446081a671c223063e0822667c1a10305332600b8e62997f130c3504ca780323c5a651c4bd0d4131de21c8c67a1da135214ac29518bf08841034c51830a079c0d1860c96ab15ac5aa47318f3208ea397c7310c1e1cba623cc471045312e143823a988f20c42694c3b803a35fa61ac479082d128625084368fc31f841f14c2d8042398a60ec01b1b450d6e311861f06b6303e2a5870697f31acc318843e97e7038c0274bef841a08225ecc05d17a7070c0624bcb86de0bda5d8c37517612ed626280f497630e042014ba590e62bcc39f4b9b852a2e1e10b8206970318c48604b77879e07625b7c5050a123c5a5b6c43916c7140c239914096bf15ac20d841d08e6140c5aac43921da21825a9c56b21de21823d5c7ab0fe92d1e153820696730a0411d4b3388e6106a3a2c6a50e8a1cca596c32904152c9e35980fb06520be2592c3290f252c8620291309353211c44e4965860e25063598387127303fc17b488f80ba03e400648778d6603ec17c48618ad6135a42fc69110a72b6c42140c1881203023d8c55b0f610b1e16389a88e7b0e9c39e484b8cca24e20bac23702e9090e0f0824290071e0440148498f022d52254c4730951077e20491268337077c0cd47fb8f021fea422c065167120f629f8964902b03ec42f45a18f021682259c7830965201e1a990fa8df71e0c37d419d83be06723b0c77f0ec11d8e3bf876281b3078c06c40db83c6036a37bc7830ded1cee3c0873a81c3078c07040dd83c60372346c7850d191a2e3c2868a8d271e14349414b83c2052a0a3c1e1028d05260f081488e831e043a047398f021ce239fc7810e7d200640a88008fc321243f047d3900e1f4a3d6c8070f591f4641e87d08f7b20f43de47ab907a1eaa3fec8610ff920ee43b883a9053223c41447cf90a61f3a2f7c84b0bdd210e42285ee9083210c2f7483f908217ba408c83f0bdd0f8e40883e2901f203c1f141bf83ba06fa06fc1e301bd07060ee81c090ff1e1c43f480b8f12202a40bc1eb12811ede0f588168bcf10242f3407f83d201fa0abc40702ad0e5e1d087b6867f0e5c19f44db83c6136a4f8c78513e12c760098b2c9623004c8694b0f8cc6433207bc1eb01ed03c60f580f081eb07ac07a40f383d603ca0d4c1e70351069e0f381a6835b079c0d6444d880e11320ecc1e503b107560f281d48d431e3435044e78812139a272c40909c9138e20484e2883b101420e441b880a106a274c40909d113ae20484ea8893101c2244451880e11420acc1e902b105560f481548897101c225444f880e113a3aac7890ea91dee3c3877a8e0f1e2c3834aff81fa42320e9c1e503a5075e0f281d68ef31e1c3bc47778f0e1dda3bac7870ee91dce3c387728ea71e243a947518f121d423a7c7890e9d2b7e02c8b62899f07a42674ad78b5e44d2406c06721c5084e10983e3101a1f9e43b87e690270f8c2f791191025202640483e2950f0f8c40a8812950b070c0634a6f80aa038c04e441f880a107a52fc0f903861b4220fc499083d226602e8a848fff14143dcc569094f10e4250d0ed09ad0ad625385f509410abe15783e9056901063dc80410c5e33aa3dcc78f008218bc0148cb2880322643ff40418f9201020d7c2030c4101065908b530f1e2c940d78cfb19de33dc3ac87b901f6100403384070f1a1e2c02047b999ee0fec1f68337163a05da200c1af164a33ec6778cf70eb218142fb852b19ce1e343c587870c1217fc24e8ce30b122c3c2b48b5f17de23f456b805f16ed06be5a9878f0bee17fc200863b0b121824592849d0c22183c0d78a5f14de2bfa200cb5308021e3e3c6878b0c12181430f87b9085910062008b2507da0ffc15985f70c1212942ff878f080e019c2288b4704a51e3e2008b2507da0ffc15985f70c121294302852b0f1e34c45888b27150d1e3e5b78a5e8803100430483ff00be1e3c2038adf05362d84221824f040e0bac5998225001a031404380f695bf2b7c52f878f080e017c3c6878b16da2dde07d80419656187c3048605008210b25b6c4070c2a1aa46238b6b8eb234d23c7cb250c12)) (q (ReplayFast.packedGroup 6 0x16223b2c78d0f122a72349c6630cc22c122f4c0690e121e343c483f507da0e2c3d285e914da1c2c58d8661156517a63c48b010cc21ec45574539800607cc17b44e1835a1e6c202878b0f0e03fc02e800d02ee032419f918b0dd90cfe03487590956004c64d41778c120ffc27040698e1206b43cd917d0c120ffc1fa83ed0eca0e2c034817721f60cfc270c3430102004407b43438f1a1e244af433f8e120fb41fa876507161e6c8be81ad00d205dc02e80ff018a03240bf918b09d505de0b9870907da0fd41c580ff06be18242fb84a322a2076419f82df041605dc259834317ce30141888bdc8967101430483ff01e62cf44a9433f8bee0fb40ec860907fe0fec17a830f066e081c20d91410a060cfc1a1804701e90d0e3c38343166e2b121a1c7870cc6298219fc78b0f122fac60286dd10d2425c11f86c716d501a638483ed07ea1d941c5853905be17fc2fb858901fe01f403d879b080a1e343c587890f0e181403480a500ba0034255806b09f21b34259808901260afc19f869313e217a44ae893f12ce2474085834310050cfe431885b0a7a2bcc26d895d067e24fa259c06b00f61e343c487870cb6022c04384af057e1a4c431853d09b613844ae44ab8f1a1e2430485ff08d202048a3865a88631e6c202805d001a18241ff841b231221ac0f0c03b01ed01a607f879b22fa1e1c30486050bfe17dc251914103c214bc19587c110d62b2c562846900d2022c2188d0883c32af403e807b0f0e1df4194812d026a1f044c58a3715962a8c56281e10a8a17242cd84b30956243e579883e8a731c241f683f50eca0e2c07f81ad0f36082c17a886b0a722caa435c40507fe0fec02b800d0026003c0b84765835a1e2c3c38765121e1bbc17c90a101fe03ec435490f8eca1c240d6879b080a45f43c687890c1218142ff85f7160e2a7c103832912ea16242979141094621ac07f805d05ee00340c5890f0a7121ae2ff87090bee1624302852f10d61e1c5728b1906d231cc6318509184925d654f83290f36081c3b281ad080a45f43c687890c1217dc1f6810319f614e43ec87a503aa267c3318a5509460154062800d12bf021c044865a8fb3081c29c878d0f1242ac3ec890f8122024c32d47d9840e14e402b85f707da062c0c183dd03b114e63c687890c1217fc23491030cb50f762ff87090bee163c0ad879b040e01ec0d6878b0f121e1c1fd83f5014a43ec0f8808100d6457c18686c509b2450459180bd02de14e41ee895f13e21b5426d453980fa01ec3c58787163e287c4b383610fb10f7603e807b0f0e14e457583dd069225d448787d98b4e06744f88adb0fb12bae03e807b0f0e2124575891d10f22b6c4f84b2380ba060c04280c4953f2c1c3b287090f3645f430485ff0bee0fec1f6833701f62c8c142899f0b1e16248a88521094601740e18a9f21f52c8e07d879b0eca45f438481ad0c1217fc2fb8b2322a2148425184eb0b1e070c87d8b3518f52c8e65587090f0e17fc2fb8589195e267c2b487c11632297c1b48c54960f1d948be8709035a1e6c3c587870bfe17dc0b986ed06561624281899f0cc60a1483f8a55195615a420c84a1081a2c8a3b2ccd70eca31fa3d8c6610f612b3684a87f4957b2b343c6878b0f0e2af23efc0630712094a3d8c70d1591138668c84f1183d06b63c4878d0c1e194c27086550f361ec421e81ad04ca094c1768b2b0f1a1e2c1ff83fb186244920d6c79b09c21ec424787890f1a183c329843d08761aa435986af08c2463432a840507fe0fd413c81ad01fe451c00647c187fe0fec1fa83ed19e6321487b41ad8f0e17fc2fb83f507da06b41c581d70f822c1c1438c590fbe24c2583c3ed0bee075c3c38c09180a2c1c5f04b6b99ae0a1c60047c187da0fd41c585ff035a1f045b58d388fbf337c3ac8cda8f6317fc35486b30f121e34307865309c211848c683f507da46440328067088206b41c587b114aa34e23d8c78d0cc61ec43ef87c0a3231ad42fb86050d5e1e6c8a0852f01f61acc3c4878d0c1e194c2308655080a17fc1ff83f508a200342c68cc304f2451e0f78b2a99870e0c12944e18f1a1e2430786550ca61e6c202917d0c1218142ff85f708d2023c04a8083001a13843578aed01f60314297914689c3101400686090bee0fb485584e101fa07548a080c509452eae5958abb045e330c00d8baaa31f2aec649518da2fa1aa4696518b8f1a1e2c20c861ea31317dc1f680c90196017409a81d4a30f15a42504c85850e0a145f340418f161e34310861f00821824302842d045e02023cdc78b0f1a188430f879b045e461c0148c84a30f1e343c5861f0c421e3c3cd822f18f52cfe07f913a961f2bb4066489b95b6226a561cb0f0f1a0fd41f686610e162c148c38b3e955b1e245618787158a0fd41f6870d0e162ab455f918787162c240c0800c959b198c3c6878b0f0e2b3432f8ad4a30b18ac89851838f1a1e2422984550cb609d45e740818f1a1e2430485ff07fe0fd404051818c5a016c230844ca2ff18b4020878d0f161e24304860507fe0fd430f86550ca618842168461045e09e28bec78d0f0e18a4340517b8c5219fa1f0c67d0ef5078e0f1884310821e7c40280df07c2052a8bcc5a90b1d45de16886a0a2eb0abc15882cd041145ce1e981d6809301241ac8158a2e31ac42c2810109d145be008916d845e) (q (ReplayFast.packedGroup 6 0x20cc26a478f8a8229aa3c6c15f13fd1e2e31986148f132acc55a870b155d1e1e692827a8efb226c3484765891e1142398c5cb078644e236cc50309ad1a4e080858503091a3e4d78a2d02c228a2331c4d90b151826071804c8c0b18e41c48250808301043cd878d0f16187c2148b9f0082323c55d801b196517fe00790aa8bef0da411f45e98c42187c117842c8ac70174542455d8c721f7a2a0cb1702ba2862270c06301fe0632259c52109d512be2b78369219512ae19481368953003c53743ff80be093a1fdc56b09a90fd63ac8ad087db01942c1844e87bb292c51f811d12ed0b1e0338250835b022407b40c180ce094a045c263002607da040c6ab0a5d01a6008806880fb1d6436c407ba19210d2034c21b03ed0106578878d0f16182430286210c3e01043c7842d045e2a32020c4a9058e2aec040878b0f1a18840348203008201ac04582810f120ffc1fd83f507da31fc6448c971692326c06087f510aa08ec12a86550c5218ac6499101035a1d6423b807b0ff601f2060c45300d210143c587890c0a17dc1ff83ed10321f8c208843509da11cc8ab86c507ba45040478083012a1a9c15880c721320032040c4a9058e2aec64b84a900d21a3c3c4878d0ca6183c3c58621058e080c55d861f0852022c30285ff0d8a13e40608c2900322e3a020c08b0102010455d82c6895318bc045878d0f1218242ff888d0ca610c6134846887bb1e343c3917a873718a430a43438e6210d2163c0690f1a1e1c1ff83ed055a0aac31484990cfd06b66498c9b1516327a045c2c300d20ffc1f6808b22fe123424781ac81170b0c31690c500d20ffc1f6808b035b06b4158408b81160b0c316918100d245fc0d6914108360184228855b218a34b438482810c0a17dc1ff83ed19ae0ab465d8d350eb20cfc1b48c6f0b060b1c297433f8fee08fa163c4070c1217fc2fb83ff00c211442c6888f03860784063408b81160b0e35482bf8c5a2d5a045cd390c5a1e343c381ad19ae022c696867f091a45fa0d6c2c3192d022e32e806907fe0fb411b82b122fe0184316806905021e343c4848f08a245042ad85810a06346426b882f212e29c411d406980d218b40454069835a1e6c202806902ef18bc30a41758c5e09a402c824e82e7040c275406980d218ac045c1ad087e1e6a034c0690116327a097c12f03a9022e034879b080a06b430a862b175501a68be8069192618248be85f70116128c0b9805500d61e6c0528473057e01a46828cd30e1210143c383f507da460c0098275086a0034411882716121f3c3cc817518d6275c508838b02d208f40b58b19031e0e6415c83bf0b96026412c80e30ff22e8c8a58019038105d600980550fd905ce3cd860922fa17dc04584a308e601a46698d050e1206b4202878d0f1217fc5e784690102115432d8255154e0d7c4eb805d01fe05c629c800c8117022c0b88abb010105c68be870900d2334c682817117fa05d43cd808b228245f41058329197618142fb8c430a5e0064855800f174505c63cd808b2282106c103820b080a46240bb8b3100aa0b1a045c2bf22fa01a468283ff07f61f545fe808b23060204852817081171e343c4806922fa334c15f87d517fa0cfc32d8255196e3414384879b0bfe17dc1fd83ed01160d0c2ad858f0b1210dc44c8173104e310c19b8d2f0f320c44574870d04790d0e034917d19a60afc3ea8bfd067e1e6c384840507ea0fb41a1839b0716017443584ab00190e6e3cd91410e1206b48be8a3505f210c44eb4343800e2c3a19fc79b080a18242ff8469215a01541a182c7819a2bb400642bfa2fa01a4682879b057e11cc16385691a2a4544621918f004a32da163d17d00d21e6c0d68cd3057e0cfc259807d0952114c23987871a0a1c242ff85f707f60fb456584370b1e1624584882322a2221438a835f05f20bdc3ec8336857f1e1c259878b15aa01f403d917d00d234146698b790e1206b43c687890efa18242ff85f707fe0fec56284a3057e2b2c21c858f0b122c2441390fb0f3205dc11d823f127609541cd835f06ca12dc32d8b1d058e11a453a82f7001e0f7411a42bf8f3618248be85f70f0e12cc56284a30f162b5403d80691a0a334c5bc8709035a1e343be855b142229b42b185690aba08fc68a87f5020613ac87d87e3083205dc21a8ab9057e12bc2a0885e896745f40348d0519a606b43cd878909662a6454a84e10ab629b42b4823f1a2a1fd408184eb0fc6106421a840d156d13863c4917d00d2341466984b3152a1e6c30485f71532128c38485ff1592163c2c4805d02e643ec0bb80c5038617a2259d17d1a0a1c240d6879b0bfe17dc239833f0cc613842c49151096617a68be8d2f0f161e241fd83ed15a61b4c2f446639a5e1e2c3c483fb07da1c2c2b48ad31a2a1b4c8a885e99552463c19b44e18f122b24259c70d095208fc22990ce867f3414384878b0f121e1c2ff85f702e61bb42c48d150a0615a42508ac908a612a2034c5e900d21c243cd840522fa18242fb84e1094612cc33187c1158632ec19f44b38f3601a4304917d0bee17a427084a30d2603fc25987590e121e343c485ff0eca197c567870b158e16240bf8173109630123b2c79b0c1245f42fb85e909c2128c07f80690eb21c240d68405155a2d142558af5065621aa349c7590e1217fc2fb86930eca197c52a8b4502e6) (ReplayFast.packedGroup 6 0x42e0f581e503ce07a4000800317de004c0858917120a248c26e81071292045c0cf81850242253208bc1eb03ca248c0f489050272252c08b8c2692df20143c844dd97de004c1f983f907fa0fac609410b97de004c1fc83f307fa0fac6098bef139a07a40f2897903ce25bc00980030002042c0c18d2d1325042e00080030026003c0f481e512f2079c4b7810b030a266c090c15f189d042e0f481e512f2079c4b786070c0228ec4c682fb0216265c27c819f09ba26644c38981024200b45c4498783d207944bc83f903d60ff411a82f5040603144c380ab131f2e0c00c8bda931b07a44c682df184e07a44c781e5023e25e251dc1e903ce25bc0f28139026e067c4cb810b05be26324e6c00100062fbc009800f1399289637e862493bb1aa417a49cd87f207ac0f281e707fa07a45c68143005e309c09b8a25136e273411a8203018a29ec4ee4a2583d207945c68143184e04dc01783f903d60ff40828a2514ee28ec11a8203018a2a8453dc0ab17c528960f481e5026e0fe40f383fd09560b7c11a818314f62894696c15d189d2fbe1fc81eb03ca079c1f983fd07d62fbc6968923136e34bc5128baf020a28ec0f88bb89a5b000c5f78113176612ac6964d2f83d607a4106802f00a62dfa5f7c1eb03ca07a448289791a5a2fbc697898f130e080c0298981005a2dfa5f7cd2d061e2fbc00181e903ca0c3c09b8bb31a6a34b410e83f907e60ff41f58bb89a6b07940f48a25022a2602697c00103d60794697419f8c0e18040cf4d2d9a5a2ef2391c7230ef134be14080ab018a2eb2696c3f907e60ff41f5801b16fe00445dc4d2580522f0268dc6b306de1cb268cc34f0411301625f8c049a2b0d4c1a582089a13004c13a81fa8cc716a42e686629a0b0db42014cf380ba070c52f80f919bf060c66dc5af0f85335e214841a8d6f1884311855506ae1adc357870699a7012c02884c9102d32ee6548311186d32de16484b70d2114d61a485450292423c06f45318a6a17cc2984cb38812101420385d5093e180c2954caf880a101c25d849e8b3f12c42cf88409957177c0ec48b7917a23a40af88b6993f008400b8db483a3040c35a8cab05f207441e481d70a3a327a655c6b502060f3c55b81d7193f174c2754c9b8c1e325e105820905ea0be41e382cd06a60c142014c938a9e151c20e4c8f8b22163c2e78c898a324502642c5f10bfa128a63fc27304da100a135c26b04e2100a63dc3d10bae1bac3bd4c778756202a639c055054603141e7820a98df0184247844c98d7450434186850c62275a631c6330926113262cc32f0415315610d8011212607e40348c5184120f341a58040988715242974c318b5a1d4a614c1f1040d3096128825304c2096c14c8402983f08741a88208982b0904849489b84c6226a604c011045e07dc13291169137093c128889b167d301616780bf01e53006131826508e12ff631d83cd078a03021f0c3d507c12fae39787350d4a1d525f3c5db17c30f443bb4bdd87961dda5e7c63b15ea20345d8c41b22821fde2e687f69757099432c4ba38bb245ca59fc01304c6022c58f8b3f03f52e7e2b48c76971f018c1284b79921e1cfa5a2c251049e07dc0fd8b35073e2d1259fc39f167d2dae31a824e969318ec163824f168b0f1c59fc2cd08052cf62dc87c2966f16d43e14b3583f60d4c0fb4b31802208ac0fb4b2b802208ac0fc4b1f84c6004c045835303f52c762a38532963717640eb4b0f8fa6209a584c01104362c12583c2a704152c160fb83a703f12c0610e820895eb019c2264af18ad2135a237c4b9094511ae23785fd08d52bb61308b1100260ea40fd4aeb8bb61de21f0c5db07c12ba61ac81369587017c14d86351586110a572c50516a92b5612983a1049d2b4e1128206959f18d434347f78a921fda436c47d087121464368850959716ac2344abd840e2af41294ac780ce18ec0608ac3840e2af612783c515770d345594ab984a62acc1274ab7879e04d42ec81d8956b17742ef8686858f18ec1634ab385a60e842014aad8ade1c52554c21d0c492a8e6138b89153307ac0f48a98953f314c0c88c149533004454c44ab83ca07a42554a9d83ca079c1c181829533086c02549a183d607944bec29b0189242e0f581e503d2268448580ad12f92a5635a84e6951b195432b83ab0b6e1d42542c01d005236da53ac29d041529c62a38a6f8baa1832536c581089d295635982f6947f0f242e9817f03a928de35982f4946b0154071800f0952026c1ffc3ad227503c607b80f1059e0ffa516c6e71a1928a63189130943f0e9c1d08cfb0a5d17b62f285eb0bda1c341dc911893af175c4eb4a11819603242ec8135079e01740ea49d787a21bac3bb499f8c76094c12783a105aa09fa4c5c55906ba05624bac2dd01ed259e2ac815492bf190c33786a092bb1a8449fc7530c6224ee8988754923b14a48a046bb8d760eac30a86310ea5226e02c824f078e0942446c69510d60f5433f486b8d2a1a0a42ec5ab0b6213a240cc6950cad201e11183210411010602090ee814701040514803808231423fdc0411a3515ee020857a8ff301045d847f7808221721edc04107b51cf6020873c8fbf010440347d9808244ca306c0410c19100e02084028fab0ea459f44178a0a105a3e0c25f049d1ec6020824f040e082c12f834d08051e9631b90c28f37))))) (q (q (q (ReplayFast.packedGroup 6 0x78c0f581e503b6079c1f986011382246c1db811d14321d5428686bf0d7a27ac507838d0682042429f8b730bce273c30c8a1505921e44402814b0062187450145e7805e0b144b7814a8a1b079c08e8a1903c6285c1a4854503ce285c3c1860107e61d4c3aa86a503ca27041db81eb123622e40ed860b07fa28a437d86a110fa28541648a87071e0e344e989eb02461cd431c8786824717e41f587190f3a435208ec1e503ce27041db81eb1236078c30587370726047450b81230e5e143416082bd0592274c4f18a150ce6431a286c7370e5e15141a487810bf2076c1f58a8710fa1bdc367877b0c620f763598732862b1abc08182f90dd6179a08ec737023a0516397812381b6349a08ec7370c0e17e41fc83eb023a1dec3bb87070c621a94399411d87261e040f281e713820edc0f5891b03c6036c0ed860b07fa07a436786e50dc627bc09e8115067a31343b386a1142a0b2440491610629036e2fc81e503ce0fac0f4870901b61ddc3bc81450dbe1b94371813d07ba14341b481e3023a057445c8a1313de048c37c411d83ca07a409e88c11482299408e86f9a1ca30ba286c1e503d204f45268b0d15c6048c61e43dd8e1217e41f587770d9e1de430083f30ea607940ed81e90abe15b42b386f90f3e1e343c0897702be20441ee8a4b0a76210441d850c92ef07940f4813d03ce26d44f6896d822a30f237cc1e503ce25b20a2c0db0c020fcc384875303ca079c0a286f912db058c0b0870f138d1be638485f907d61ddc367877903d6079c42186f91022057c48a84b7095a27ec33889f48df31be43cf487183d6079449082c9149d210e0f281e714a2057c4fe478d83ca079c3c6481183d6079449084b7095a293c3388a468f3f07940f381e912da057c4bb46f98ace157c2e2c1db03810d9e26d8191028d051638485f907d6036c3bb86cf0ef218041f9875303ca079c0a2836306ce1be42e28789942e057453445c583c61b3c0f581db03ce1e0c1a485450dee21c443c887d22c22b6c543878903821e7c0ae85c90b8a06dc48d8a0b14260c5415e867d0dd627623cfc65d03d607944948cb7057a299c3398a328f1319740f581e50f1205744948cb7095a299c3388a5c8f1319740f581e7123632dc2568a150ce2282a37cc3690c020fcc384875303ca079c10988b91a42333431a879c842705742d38a6a83c707940f381e912fe05744b941c18f060d242a286f8828b19740f581e503b6079c0f48a4d12862c5c4fc8995162a1e042d383490a8a1bdc43c887b15b632dc589867116061724256884681b718041f987090ea607ac0f281db03ce182c0f489310efe45f48af8a4d12862c5c4fc89950b96169c0a281c105820b2416282bd14422c4c53e8789218e186430d8675162a2bec5818545006212d4056884303c61e7c0c880da8383079c4fc860107e61c243a98b170b4e0e740f28a4d0b960f0c0f4899503d6250c3bf81db03822a1c43e82131626204458a861715f612d42a18812902307a44ca87e18a8a1bea109c1db150e21940f58cb7128507060f28a4d0b9607a44ca81eb12861dfc0ed8345069229f458a8619162612dc30e869115f6218c2a18846828b18041f987090ea607940f3893122fa457c4fc8b170b4e0e7452685cb078607a44ca81eb12861dfc2fc81db0c160ff432e86a11626198416484b70cbe1e2458187e10426127425180a522fe210c40888130f3e452c06f8145038145fe29d8543161a106457d47e183d226540f5894303ca29340ed83fd07d60ab415880a50fc22b8c1018a7d005e0d14674c0df0f3e203a109c60107e61c243a9917d22be182c1fe865d0d422c4c32f81eb12860b243ac81e5149a079c4fc8b17073a0f0c0f489950efe076c1f58ce9056607f41098a7d04062b8c08a833d1012458418b4213859200bc1a2821299d32c0c32e912f12f20a6c674802919611f8608a833d0fc207028bec1e503ce1c44386878ea2bf07940f3870b0f1b1e34529512f8bf2182c02f806709450bce19586af0c620bcc68d82f485e71abc19587670dde0d5c195820906561abc3b386ef0c62455c1bd82f3160e186411086150cfe100c8978407080a182c24f515786561abc17c8d1b80161852179c36f1a360eac1795147844a08240288625069e259a89ccc930c191d162d58744a26713c4760512581fe0db417b511986d60bdc0038250a2130d542a98158a1df18d43414669850e19a286ac77714521dea867c135218b17640ea4af58c762bd2861c2d501ed42b631a82a104a542ae20e84bb22814266355862b0e6942565a6856d2211423e22784b908a141fe31586a50e861cca69cc09f0b56119a3cbc4090f2d1e5600180010f2934d61c182c69a5f177c3bb4d2d860e1aa43654c13802203525f7c60f09d52aee14f828f08052a8607f8a9d85ee0d2c17c4a7b878a07ec55d81f894e312e4358885d0d6233ac53884e894ef13c426a4a3b8c661142504c5690e27135486a8712939b1a9487e47f181fe1fc24cdc1eb03ce0fcc305860107fa119c04f898d04f52666001809a93270ab4062498d83d6079c009809a930714241fa492b925600c44c149878a0604e24c0c1eb03ca031a4bcc1eb03ca252e24780c692472fd42c18bde922f03fc54e49058846042a26ec1e503d203f4504419f8dfa1b1a090ccc508462e4a08bc4f117e9) (ReplayFast.packedGroup 6 0x79408e879f028a210c2a2834903ce26d42ce88bb01b606dc3c6839d037106ae30583fd0ce21a820a2c24303ca048c45d811d03ce06ac10a81450b7616fc52583dd1261090e0f281231176036c0f383f30c021dfc3c08b7d12621e44529421583ca048c08e879f0a86290c0de861710e207940d581eb12421874511802f068a03843d987e7042906f60f281eb1242079c4da860b0c0201ac0378471148906ae0f281eb124212dc25a8a4f0c2e290a0a2c11d03ca079c09189b50b3a076c4238893023a07940f38123136a16743cf80db03ca079c4da83f30c02168452987550d7a29240838c1a824704743cf81eb03ca076c0f383f30c02057c2e08915024624c43bf81ab13f612dc0a287530eaa2fac31b81bd10861af435f89f713d2165c29f8109107e306441b856b09e506f60f3811d02be06ac2e081e5024624c43bf860107e605143a98beb0c6e1e7c1a4854503d6079c48a89fb096e076c30586010df621ec423859908ce27ca0a2c123028906ee3be87628357079c091811d02be22d406d860b07fa1a840db813d8e5e349a091c1eb03ce04740af891503ca182c1fe812313f61a84339867113b6032c0558bf68247079c08e815f116a1e7c06d86070bf20fe40f283eb03d2048c0d588430b8e0f744f6813d022a31343b383d8835719740f581e702be245425b82c90f0a17043cf81db0a8a217c0f388b50b3606dc4ff4123823a057c0f385f907d61dec3bc86cf0356210c0dd859b13fe1c6409141bb823a1e7c0f581e702be245425b85c10b8906ae0f3815f116a1e7c0f281e90b8e0f744f6813d12d9048e0f388b507e618042cd859713fe27dc35c8754823b07940f3811d149a048c58981ab07860efc4988673155d06ae0f3811d13f2079452688db0c160ff40918b130d4206dc2a0839d0b4e19740f4899503562c542a28349076607ac4a180db03b606ec49885cb0ec6227444f8847150e12b415e8b030cea2aba0ddc60b07fa1a840f5894303ca29340ed86730ce22abc58182bd0b9212b440941b9974a1bea0dbc3f30c0224fa091c1e9023a26540d58b150a8a0d241d988db03ce27e40f5894303ca29340ed83f30c020ff416484b7036a15043a987550d4a048c0a383950732064c0cb8ad9151e458c0178a7d03da43f413d412391b6079452681e70786048c4984147836e12dc164881307c606540cc853d0f8e136c0d98146836f0b240db41b5859215141a4839d036a06de0de81bb036e0f8c29e87c706cd06d61ce85a7096e0b242a28349102617bc0dc81b50f46136c0c8824283570ecc08e88db03d226540f389f903d6250c0f28a4d01b6181c1fc81db07e618042f081ab068a0cf41a08a7d15c62b6430c85c7162624c425b85cb0b461d54383861d0a821b3c57d85a70a861cc22d1c1e9132a079c4fc81e5149a076c36086bf161615042d1853f16f10ece08e88db03ca293406d81e707e618043bf878116fa24c42a08719127506ae08e83bd0bc206ac0f4899503ce27e40f5894303ca293406d81db07e618041f1912b0f8e2bcc2e18a7d005e20f458583b30eaa15042d385a08b8704741de85e10356170a1dec8db03ca29340f383c3077a24c42e38ae28bc3079c08e89f903ca29341f98601072a0e7456c86f90a81170e0f4899503ce27e40f5894303b60f8c286861d15f514363e3853d0a861baa1d9c6bd0a82169c39f41ab83d6250c16282c914fa1864589411d81b607ac0f281db03ce078c08e815d0722230449481ab0bc217ac2f2853f0a76150c2a28a6314ca295c53483b307ba24c428685c3150e0b141648a270c36299a2e1c1e5068a1874513450d8c0e0fe40f2889f112a1d8436787070d7a1e1a1eec6070bf20fe41f586e307b3435438343b383ca23040f383b3077229042e389308357079408e815d03d624a4460839103c6036c0ed81e707b2289c01782c5068a0f74498850d14ce1e1425b85c3076629042e38a690356038485987b283570d14162802f0322052c3e287e90355170e1a282c5005e0f8c2f3853d0dbd14360f581e51252076c30583fd0d4219c43398a5d019628cc25689ab076a2dc467443dd83c60d140f581e502ba24a4162802f0722076c30583fd0efe0ee42f38a8707c6064444f853d01c2178c25b876314ce197435043d983ca04740ae81eb125223040f180db03b6079c1f986010a1a0f741ec833d06920d045208a69147a186453384b70b8e24c437286cf0dce29942e18761113a211c10986f98d7e1d52372c1e503ce057446085c7126207ac49484b70722181c0ed87f3042629ac3978d3b0e7e22444498adb108e1d7c65b45c78c0e17e41f586e521aa34321eec11d02ba079446080db03ce171c1da83b3077228cc52089310406201437c8679101217e41f583dd0eed20263b38d268df317e41fe83eb0df120161f986010ea61e4609187548df31dec3bc82ad0d5618e439946738c160ff433986a08b8f04740ae850d03d6079449480db03b6079c1f9860b0c020ff437c82c1057a0b243478a3314ce257c350861b0cba19d43398a5714ba24c45f584b50b8e1d4c3b1821313511be608e815d0a1a07ac0f289290722078c0ed879107c6201429e86eb14ae1be430e8a688f0f1cfc53546f9823a05740ed850d0722420a375c031096a052c36fc19101c114360f287850f06299c30c8a68823b)) (q (ReplayFast.packedGroup 6 0x1abc09e839a87c702ac5ef43b381b606de31486950d0106762fc83eb0ef2067206ec1e503ce061c0db80dd18d90d862498a3a857f1abc1cd41b7846e17e41fe83eb0ef21ddc33c81b722ae0aaa0dbc1e503ce061c2fc83eb0eee1de41538c53036e19f415f86790c2906de374841f036d0afe0f581e507c5067606e819b83ca079c0c38c6c81bb1aa406e411d9a4619aa06ec2bf01b603740f281e7030e047446d846d0c2a190432183b3151d047615f80db01ba08dc0f281e7030e31d41f981e906c2066c386811d0c52185400588b1117223ec17b880b181a041c478411d846e0d840f281e7030e066c38680db07fa0fac6348759023a31c437e86ef0656314c1568285119e2b2431f8614833707940f3818716ea0fcc1fe81e9134e23f450d8615096a2da42d3819b0e8204144498add0fb60c1c0ce806b00da09e454d44b581b607940f3818703d619143238b2f013e1e845db411d83ca079c0c38c6908da17e4305870d0eb231c408e8615080e101447c849d0cbe23a208ec1e503ce061c63480db023a12d411c8661152e191c5b2411d83ca079c0c380db0c5a31740f584370872114c32f8b65142a191c037811c896b08dc0f281e7030e0fe41f983fd07d6208c41388310f3208ec25a82ad0656428437986d918c112d612a80db03ca079c0c381eb1592278c322806d023911b606d81e503ce061c58c8b1311b61854316862918ba31a4330865f219504f61fc83f307fa0fac203840902790f8e00480c6857f07940f3818718ea1aa406d83e307f20fcc1fe83eb057d0f8e67d8307189d0f763ac86dc87b318b41e0c05b08c2113a1d9c25503d6079c04f8bb700e201b44f940dd83ca079c0c38c7503d60fcc30080dd07661d4435480db07e607940f3818718ea07ac06e83b307f20ff41f583c1057f31842b482bf18b9048e316861481bb07940f3818718ea07ac1f981e9123624344a189630e1a258406e880b0246256a06ec1e903d624340f3891b03ca061c06e893c8783040c67d880b09d10ed63548b5687670ecc387870b128d0ece4a2871112d1090e3058601080e119a10ac1e503d603120e0c1eb03d208bc02541bd845e07da06dc1e503ce061c06d8c6483771bf430f41b98dfa18820dbc02918b506ae1418342828b11f41438342827b31842b48c5c8247041c606411d813e2eda06ec1051819036e0f581e503ce036c08e80dd02c60584488812313860b2425b8145027a19740d58931077206ea0d5c13d0cba05140f3811d01ba058c0f581e502c2244409189c3096e1e1445981db07e618040db8cb710c6211c2cd8597138e26f43a987550e321ae209ec0db07e618040d58755027a079c08e80dd02c607940b0860107e61d544e383930b3605140f589110246270c25b878501b6076c5bc81b783ce079445981e912d614ec2a289bf07ba27120d5c14503ce047406e816303d607940b089110246270c25b82c90f0a22cc0f4896b01b6076c0d589c70b360e4c39f8893108e14fc29d8545137a26fc4e286c107ba26cc49883410bd906ae0a281e7023a03740b181eb03ca05844888123138612dc3c281e912d6076c0d586bf0d8627144de83490a8a165c89441ab8c020fcc3a9814503ce047406e816303d607940b089110246270c164878503d225ac06d81db0c160ff41f589b3071a0d040d5893117d60ee431b863907c62a1c29e889f0ec619844d882b1014a136c035846d04fa26e4038868e8357079c0f2860107e61d4c35288b30e3218520a2c11d01ba058c0f381e502c222cc2fc83eb0b7616fc2b285610b7a26fc49889bb042a079c08e80dd02c2058c0f288b307e618040a28393071a271c4d986bb0ea9051606e811d02c605840f281e70b7e24c42de89bb0cfa26c41da865d03d225ac45985bb137e0f744e2834903d6244409189c3096e0b240ed90da8247047406e816102c607940f3860b07fa1a8409185bf0b7a24c433889ba8247047406e816302c2051409181e503ce22cc30583fd0d4206dc4e383930b361e0406d81db16f105160f281e903ce25ac2a18545136e185c4e2412381ba079408e816302c2079c459860b07fa1a840db89c707261e0432e81eb122207a44b580db03b6178c25684b5137626dc0d586750c2e24c44d889c507720af41a4908c81bb047406d81eb03ca076c0f383f30c1618041fe879f024622ec4da892104860514421834901ba178c25b84ad149e291c35081ab0cea257432e8931145e1e341e082bd073a423206ec11d0f3e0514421854503b607940f38123136a167412180dd126216fc423887b06921bea06ec11d0f3e051442181e503ce048c4da859d0bf2076c1f581b901ba1dec36781c081bb090c08e879f028a210c2a281e503ce048c4da859d03b606e42f787a303d624841ec8a47076619cc51782bd015e06f406e43b383ca048c32e8243023a1e7c0a288430a8a079c4da859d03b606e4423886307650f6632e8243023a1e7c0a288430a8a07940f38123136a16740ed81b9108e218c0d583b3949e21c434843678dd2185210ac77b0ef21ba410a86370c2908562fc860b093a147c67e41b98246079408e85bd148e06ac43885bb14961e7c0a288430a8a0d240f5892103ce26d445d85f907e6182c30083eb03721dec3bc86cf0dd21bdc43d850d148610648a486370f3a1d5439941b98246) (ReplayFast.packedGroup 6 0x7a40f3896b138a0d242a286fb03ce07ac0f2891110e621e45798adb020e271c32589f11385035e01880db01ba07ac0f3879f108615141a480d7122a038408289f30df621cc43c8af315b627c44fd864b0f1a041e2cd8738820b07940f389b50b8207ac48a879f069215143c181db0962166489440e183ca079c06b89b50b8207ac48a80dd0f3e00c442183490a8a1e0c0ed855f01c227cc258912881c303742af81e503ce035c4da85c103d624543cf8031108615143c180db03b60384439887b15e6211c25b89fb0c96193c3c689d10e81038606e879f0062210c1a487e081af03743cf803110860d242a2878301b607ac0f281db02be167449080d70f1a03842b78567020a29143258a4f096e214c4f84105896201bc41f882908ad03860f281eb1242036c0cd907f01ba079c37d887915b627c4527864b0c9a027c522868f00e22f5206bc0dd0f3e00c442183490a8a2122018c0db033641fc06e81e503ce00c4070879f0212057c45d853b1262035c8af81051492041c610410583ca1b0451c81051841035e0f281e701ba036c83f80e10212057c45d853b126216fc3bf81eb124216743cf81db0d7a1afc5248a390a7e041c1a080d682130374070879f01b641fc0f581e503b6079c45a8915136a14ec2e089310efe066435e86bf13ee27a42cb853f0682042406bcc210ade15b460c84f30c5a0f0441c8837175e0f7c41f80d7029506660f281e7136a0f0c2e081eb122a1e7c0f4878d22be166c39c888b1122225c56d87610ec61b3c32e89f113f6186430b85611395038606d907f01ba07ac0f281e703d205840b18911116625ac29d89310e2216fc1dc80e1138e0e4c39d888b1122225c56d87610ec61b3c32e89f11386186430b8561135903860f281e903ce25ac35e86bf137a26cc0848c208063036c0cd907f01ba17e40f581e503ce0fac01881e301c2065c3c2846d0eee24c41dc821312360b244f8819910ca216c579834507260e3417e8a1884271e1406e81e303d607940ed815d072224a416489f110ca216c5438af3068228f435f81b504261d021a2c1db03ce1cec5438a1906820bf635f89ea833307940f380dd01b641fc45c853b126227041db81e303b60d8c8be86bd0d7e283c4f58341021244ac88582fc81c300c406d819b20fe1bf4070419783ca079c50a815d14cd03860f281e701ba17e41f587771262078c06d81eb03d21a5430c861700a603842a0802f006a2532070c1e503ce273c0ae8a268063036c0cd907f01ba07940f388db0a7624c40188b130dfa1592018c1e5149a079c06e80db033641fc46d853b1262172c3bf83bd03d6250c0f4899513f2076c16484b713e2218c432853d032e29f430e8afb0062150c0708199108d065e017834501c2065c543456583d6250c0f4899501b61a5430c861714fa1586029802f0a832ea45d38759174114ee2fc83eb0a1b1de43bb86290f3911b637e819a833b03740ce8b14836b03740f281e70f1d066e0cd8d3707e618043a880dd01b617e40f581e503ce0fac0da862d0c5e18a46838cd50ef215bc1b4893113f2250c58b839d0b4e1d044488adb13e22c4c32186411442027c0368bd0836b066c69b83f30c021d4406e85f903ca079c1f581b50ef234ac498917d0eb2457c69988db21a106d669b8b7b07e618043a880dd01b6181c2fc83f903d607940ed81e707d607a434a86550ca611b435786b50eee1c1c68b89310ada45f45898b15149a27e44ca8943036a2c5a236c3f907e6182c3008615080e002c23482f704ea0c320cdc60707f2066c38386b308da325226dc47915c911b606d862b0bf20fac39a877b0c0e182c30a8695080a17a20cec1e503ce1e220cdc0db21321d9c35580dd03ca079c3058d2b21f2101c20291491a0e33c423c88b6827b07940f480030271037606d80dd20fe066a06ec1e503ce061c06e846d18a503760f281e7030e31d409e8c710bf20fac3bb80db01ba315c31781eb0c16110c5ef819d050203040db8c6909461d6426d8a60833b036c0f281e7030e037462b862f088617e41f5813d0eee067414e81b6833b07940f3818717be17e41f5813d0eee31c406d80dd18ae2b7c5db8c7503d6182c634875909b62a2c42a87e3033a3174251843512ae01bc50644db88e611f44068c5c88db07940f38187004211b21f1c6950cfd06760f281e7030e036c06e8c570c5e019c1f1413d83ca079c0c380dd18ae067409e829d18a60a840108bde896b18bc868413d83ca079c0c380dd18ae036c3178c690bf20fac3bc813d096a44bc1f144b583ca079c0c380db01ba315c56f8bb718ea07ac4068c5d096a11f45ef805f018d12d606d81eb03ce25545a18b0314161c34036806f16822a4c3288b2888db2f7c0f281e7030e037462b80db0c5e017c1f1c25104ca313a09ec1e503ce061c63a813d01b6037462b862f0f3a31b20cec1e503ce061c06d80dd18ae18bc63a83f907e60ff41f580c104a63174003805f17be0674634912f08fa0ecc2b48c610d5a13ac291851f1846009c62d43b383d6079452e895501562afa0cec1e503ce061c06e8c5701b618bc129800908d903760f281e7030e03741d983e3033a036c2fc83eb096a1ddc0db43e383d6079400488c1119e229c06283e2896b0674236c2bf01b50ece0ce80dd03ca079c0c38c7501b617e41f583b30eee))) (q (q (ReplayFast.packedGroup 6 0x20f607f8efe9077040c7a947e1802e35f2098c4990542107c0988b5c82f305e43f046f988c61be224bc497090e18323afc54d0ebd20e62ec80c6906f095459c473f89321fa4716873f1b7520d62b58835104e2db443048298ad6204e21c90ed14ed20462c3844e901f00646aa480b875e1cb2404c0070b452016071809a9007107c24c82a7160e2d1c5088047083505e61db82a1093205e45ae47fd88522d7a3fbc83310dd168e1ce85a28fe7123c1ce8bce8fd3001c20f82a7160e12643f3c3b901991f860038499076e107c15080cd079243123edca3f16b91f1637887bf87a22baa289c4270a2610722d1cc6f091e106c2d191408f43040c3d047b3879207523cfc1030f3d1ec622984a88f4708945a3440188020a2a39fc73f2149105620a88608f4303ec78d479f81f603fc7834791820603ec705478f8bba07523c6c7670e691e26278877e875b0eb4128478789e23b7a3c2c0ff1d591c76003871d08a11e0e2c384508f0300a48ad477f81f63a923bec0e301310c86190820a8ec70a6c0ba475f81c6000c3af4761870a09423afc56104af095c027473f81c6000c0038cf709511cee2f885fd09391c3e387804a8e3b001c38e4731804e361238ec0e30e3a174c0634725859e100a38ec0070e391c862788ee48e3b038c85280c70e330f4c0ea471184d212a2387c15302aa155c027470d8a8e13e2385c5f10bf614b237dc099013a16e489d46f988ca183237bc5cf22f11bae290841c8dcb114422685cd0b561632050c099176a028236fc0030852014236cc1e703d60262339c3a9074e19cc1f883a9074e03d404c46bf8a8e140235dc32d0f251a461e680408d1f2b5c050467d8c0614ca33cc3d50ddd19ce05084c50131117e1e2840288b7116c22f467189163222330c22504110ffe1ff809c8c9b0f14326465f8e420e943a8465188a2423c537431f863e2ba4104464d878e082a325c5f10be61402322c5fd0c061402320c34f02a918fe273863f09d507661e981d88c7f16a428046098a1e109c20e46058562081a13bc27704de100a2f5c1030bd517be2b584368bdb0a7410345eb86560bd22f4c48d0bcf11445d8844c8bcb0ca40cb45e3865603fc17a45e182060bd22e5c3692101171e1af83408b8b109c28a841c8b8716a42d8844e8b83144427345bf870a0d022dec47319ad13862c084e114e211422ddc55b0abd169e214841c89ff0e0c49c44fd89fe17ec27e45a586be0a04129445f88be18322d1c7f708a10a4612e8291049d168631787b08b3f0f14682459d80ae200a0e0c0110381166e0338b488b330f1c59f459780ce267a2c9cabd0415164614c820681e3430c0784567958e082a2b2c28d170d158600786088abf1ad40b945438046327a2a0c003187d14fe030894a896703f4259453d8c5221aa29dcac3160d1436165895e89e718a444644e18c6e29b2258c05f134112ae07d84aa88db017c4be44578d5643721efc29d159d0f0e1c184e08783018c66143bd88122112109c63b0425057607d815c81bb0f2c06e43b9879e433a1dbc05f21590e76030897887330f5c697439587ae32aa1c9ca9918a90e460318916871f152c516438d899625d21b1c0630c090d760818a9486930d744b340c18c760302024c55700910d1635a90a086831ad467d42fd880e439a160c1f70002094212bc35902a9084e033844e83c70ebc0edc5b30ea506d634a8620833b0c2c0fa419b873e0c320ccc36b1575065e07d82f482c7164c2f8859082c30e841f4837704f1057e19a820a82bb1abc19682f482971aa436441478b5a1d42084c2cb0555041e1d2871d0ea10416009827503ed03860a4831722c21efa06ec72501b717443bc40d78eaa43e43a8403181b6066c06b80e1020a00c41cc8395073a2a3c56c8b170d861944585840f15f900c606b81e5020a29340f380dd01b6066c83f88db0a7624c41e18031033a07a44ca83490a8a07ac4a1878303b6041c54782c12105041e06b810503b603740f28a4d03d6250c07081e9132a00c40ce87830692079c06d819b20fe236c29d8931078615140a38b130b96193432781b515fa169c3a084b1121d0416070803101ae067406e81e30a8a0d2408288490369041606e80d703b6036c018819d01c20e440f1834903d607940ae892903ce066c83f88c10a7624c41dc8105032e1e0c325864d14b61a3c04f806f05822f5440783690ffa095a082c783059212dc48040e18062035c0ce878301b6066c83f80dd03d607940ed81e703d222e44fc891b12e627042a283490a7624c42e580e1071e0e4c1c689d3143227ac32886c3140e283c859859e81c304140f281e701ae270406e80db033641fc45c853b1262172c4fc83b7006206740f48973069215140f5891b0f06076c08382c1059203844e98197036a193c39d8a0715e612c42d2883e820f1e0c0ed9082820b07940f380dd01b6066c83f80d7117214ec49889f913820edc018819d03d225cc1a485450f06076c1b1917d210603860f381eb123627e406e80db05820b244e9864d032d035e06d819b20fe03742fc81e503ce0fac06b816102c622cc07087110a1a24c2070c0dd01ae05840f281e903ce058c4b58031138a0d242a2878303d6244406d819b20fe17e40ed83eb01c226e425885990df621e443d8adb108e27c42df89c312621a543bc40e183ca) (ReplayFast.packedGroup 6 0x273c6e381fb1a1208b40b1904f028609cc71c81530ada069c0c8897290e73f0409380191b95200e0058edd1db627dc76f475f81fe002c7c88f8f13ee23f236fc11100061b7c278880316be006400f896f004a1154214875f172621f46d9480381fe3db409380191b251b7e75a80190dbd1996040800b0cca200c00c8873113e18b430a88090d52240600f8e6c913f04440018da5113e2652439c00b024e0b84439862d0c2a2024354801f1ac1200e08880030032200c6d4889f004a3ec2401c12705c225d23f4c0251d9d1cfe00c89f88ccb03fc040800b085e1cfc33286150d5e0ba435486b309fa1fa40b18019106a15ac3cc89f306d23ffc0938df68ccb200c5af8019106a15ac3cc890109e220a453b801f12de11cc417802508aa220c4b1862b0852259c6d586651b61259e001887b1b7e243c6a149638006001c4fd8981085236ec43e8da8920320d43cc801916be03fc08889f50c56258c1b48967085235cc8408d6690270c1c0fd480381fe04440018803003227e43158901102611cc0128cd71716363c43e8d9093f33dd40938d9a900703fc0018ea9181a21f40128eaa8e7f10bc07f808100162e040b1880309e21cfc30a86af05d21aa417784fd0fd22d7c00c856b16160da42148df68fd33e8c7d28fa71ef214242b48d0909421154708473f89e218a44fc8b5f003225bc00f802508a611544fd87e90e7e225c6dd49fb8852357a4fcc629000631947ba889710fa366c00d8f8693eb3abc5af8019085235c24f9c2ef0d5208f458582550a8244ca401c019001603fc00f8025100618a430a86a91da61fa472648039ae2392c4018ece8d1f0f6423082750d1e34224adc5d70ee51efe35186fd0f7d1e2618889c28103256c040878901f6002c4f98f3b0c5a18543548f4293e727d407d800b13f227ec31688b31012185435786a91ed23d9c72c856d06d227ca4fdc0fb1e32049c1708d83003624e24fcc0fb00163d5c7b289f78c5a05f24fac0ff01f6002c420862d0c2a1aa478649f3850e211a4dec285127715b41b488478eb20cfa3c4c08112b603ec3c480ff108e15ac53b882f1106425c27880fb105225bc5af8455085224ec4f98f14927703ec49d801b137a243c6c449f39e3e3c844e78f250ccb0da433285f6927703ec1708f331c0e243e1838d08908f000c611883d024e21f46bd801b1e011e26605884900062d7c2148d63108e21f400d893087c70a042fb408192b6002c00386290c2a03ec07f8b810d520bbc04081630f1213f41f188411e763d6c2b689f287c7002c4ad86290c2a1aa427e8789000e03fc07d80811702058c17786af121e2434239841b2282152429785d707c5243e49d8849121e15ac4f9c3691615256e4ad894493e303ec422495b803603ec4ad8f1c928b03ec4a28f2e921b20a4409890c93df03ec75149ed8d2a188a4a1c743128527ae00c8db893d3008473749e3804239124a1c6cb0d8e170c4a149db8a12270a366c74b0d99276600c8db093a700646d749d1850e17da4e7c00b2309272e88390be90e31d0c438907e938f1d0c36549c58c6e44c24e1c56907ba1fdc26b49c188aa38b24dfc01b1b2d26f60938d40913b006c6b646df9ad2049e44e85a7045e049c36f49b7800621ea4dac21d03ed26ce316879c93632e440108b82935b1a8c37249ab8c5e1e724d4c0191b4d268600c8dc8933f09940fb4995804a3eb23afce611c2a1d7c6d0497f804a3ee24b5c62912d525f6001887d2126087430581f70a1a06e24bcc89d1b7525de00c8da892eb00946dd41b3836605aa4aec62f12b925be2b58c670bdd25b644e8ff092d7126420f869512d31ba433f490192023df24b3c003113e35945c2887c8ccb199438a485b8006001c42d4963885235e2254c2750951258600d8de492bf0a14865495d8006001c1328b4492b722746c349578f3220d24aac0171b85204e2b48812929b191c363494b9afa005c72749478ad640a24a2c0031e3a30f443e49438aa213e249fc0fb1eb124f62eb87788dcb1bf437286c70b6613e23e2c7c50f3924ee07d8e9e8f8b183c0dd86fd08321bb63e286ec83771bf40dd862505b6328a49cc0fb1e5524c607d8e9c925303fc07d8f0e908703ec421492181f63c5248bc0171afd164e14e86350b25245635186e4921b03ec486490f81f63a9a372c6fd0d91020624686330bd2450430a86e50bf2181c040490d81fe3c42420c0fb1081240644e8d9c91fb03fc7c948fb84c607ea47cc6fd0dd9236e31c8252913b08bc214889d0dbd22ee2b78436826704cc10442e18006087410482e103f122e637e81fb03c71b240f186c6916f100c55d837d049922d6133824c8ebf169c214875e916718dc86048b18d6643f244fc429228d22761a48624912f335c3368d3c9127126466b488d891e335a43ed093043a07e462881f690f7424c10e8281215d21e668a804090e700640128db690b7087442d47bf8de21bb43df914090e31cac435c3cb0ef5219644d82630db1218e24c82a718d62c1a42fc30b03f5216e0fc81f7160a08241038d15059609f41e6899b04d505e614d8592826304c40bc475f8ebe1582172c003000e098c58f81fb05ca0c0c55d824c8bd318cc2f4485381f603fc781484981f603fc74c484781f63a6a422c0ff1e1120f607d883c908703fc785484181fe3c1241fc0ff1e19)) (q (ReplayFast.packedGroup 6 0x32a4fbc377070a1dda4faca7b05ed27ce35384e892e70f3416884028a1b08740fa850d2125225e008889712e634f4117864303ed27c628a8159026d195e34a86570ca60ebc2d987508ca3151c32849ef8b52151c2e6860c939f440c31149c788aa10da4e2c34b06a21b1a4dbc425214e187a4cac283050e40b24beccd71b4125e617d88fc8f7b1ef4086497781262cf245bc05d116d25d60018b229093017c424486580b22192270c63709c125ce00891168643017c190480988122d9a2f5c6ad0bd51d8631c876085230164148478380ca202229dc0650f0512c6258853a92db003c5f949678ab60d7c0c64125880e04924b1c4052135257602d85e8929b1a94315843e82f312c402f817892871d0c395493f88e2112a49cce4500223542198ceb7002235aa190c29b09620c841984931891a4502494c01f1cc92436214862491670874082489b90a63f4a43dc4c7218d21ce26385490859216e66b85a7085208942ea86250a9614ba429c4071389212631c885a9087016444d4841845e00440fc41bb99ae10a40dd47e980be09422d1c00510f90cc6313829b06622ae227dc6950a7a13cc08482ab151a0b340fa440d880e456212cc48f2281064e03085a28103002c04081930fd2096443988491082214c278840d12521414269882d105e206c85c82b91702210a206c00b21fe18ac4f842b988f230d4206843485171d0c8824259857213c415c8259121a22cc439828b09f615ac53b882f212e26da27dc7e90326000c27d850509a620bc84b887a89f703ec27d4259916621cc3f48193001609644988829005211e407d8f3314523cc2498c0291271096612c88b2921b1fa40c980fb121913ee0058f5509f624fa486cf1d139e3c82459c0810fd2000c459893101f630cc43e48b381021fa448684f110e624c407d8f451e923ca44b7801b0042114c22a8d811ca612a4704468f8006001c34742598fd20962439c00b1166064a145c7e901020a2c4a6894301f61fa4439494d8326251600588b085171fa449089310fd20a2a4a1c0fb1e7124c604087e901f63c5a486c0fb1d41219631c886491fb18dc47e49018e86195247ec6a51285227e1848b2a912b00a47d447639cd61d8c70e47119b461c4470b485b89620a6c2218627049e0dfc1118ab290231a944e348098c6e20423c1c6370f051fa60138193101218ac31b863901023f3c42d87e89013009c0c980810016000c4048003004a00647d59155226e36d2404c1fd22622022439c003185e21f40148f26907f20fc7e0863b1fb520fe317862d1f7920f67d4862f1f610cc619882a30415202680d8fd319e221f23bfc4c30efd2006312877f85b61a823afc4930a791d0628283f4833f1a8c0cf43bf8d461bf436242e98c5a18cc35041938326020417480ff0006009c7cc8f6f216e08740128f8085d303fc07d800310a620fc41e90b7043a00a4780419383260ae604082b90006009c75b8ee5216e08740128ec8857303ec0018ea11d361dfc85b821d04b300a4498419384b2009c15c825909e203ec1df82e905c21d7c3a081931e7e18a407d8f411e7611e4486475f8c5a00a44a242e981f613c415c83bf04b2002c00e82e90c291d060148f3685d303ec00182e90d5207e41178d88877f3c540c98f2485730964013828b81f60a2c35480fb0016000c00e81771e3a45b46c3428b9ec631144ae8f2084b313c4040800b000620243af88730516064c8398fd720da41d435483070f3a1bf44a681fa832715b45ac8369105e1c4c3e69097217e05a42fb823d032a064c15c874122260962145c50909a620bc012801f212e0a2c7eb887b203d0a2e269882f212e1f342b683690bee42543898169047a0fd41df819503260ae43a0828b10022252439cfbb208a42dc10e822f20061e2600d8dc48ebf020427888090f121d7c357889e8f130204278880910e61e2407f84cd02c603ec36785090a622d3c27e86a9113f002c30a862f1f9e0b843f44873804a21cc17082fd0d523f4a439d017194a25747d548458d5e0bf23afccf50ebe41aa404c0fb0016000c7a88c331e2e3d247a68b59216e2574354839b105e087479c8f4b212e172c7944803845e04123f4c025202d1e262b6856b20c51d7e4ae8fd48e7f089431346e58ada418a040c4cd010117be3a1865285cb14243c44081810203ec37282e505fa1fcc35489011e410b9637282e509e2002c04080ff0bde18bc30a86a905de2b7c7ef8f791c3e1b7e22a896e8bdf17bc36f8fdb16be10a44bb46e5810203ec2a086e505fa1fcc354896d1d2e005c6f846e58102150437282e48a83002c31782650a821852372c5ef01f6006401282e112f117be00580fb108a3d8c3f484b58d524392172c00b010212d400382e50c5e185435482ef04a2099476042e5801622c407f8ef913de3bdc757856d0a12135c41790b91d7a1cfc07f8eaf18361fcc1728eed1c0211542f744b58016020425a800b01021abc17e86150c6a1b7c3af87e91006144c83b8fdb060e1b92401cb5f003200942148df11b7625f46d447e989e203ec61e8f551ec220a44b7847d08aa3c7472b82e51c191d7e4f787e906562d8439fc01f1c951b7e07f80fb0e7e2112332c56b08710206040800b0cca1b7c3af880310e6227c316861510121aa400f8e88913f03fc08880031f7a41340938307216e) (q (ReplayFast.packedGroup 6 0x178e00283fd07e609e400782ef0b0209ec30385f907f2182c300830d0c92185487c8643048a162431f851f0bc610b411a86228c930fe41fe83f304f2001400782ef0b0209ec5c686070bf2182c30087070c92162437086430c3e10b426e8019184d1b8600286148c930ff41f9827b000a43e22c0c3fd07e609ec13c90f9169110f602b8431848a18ac1778614848b17e4300858f16910856112804a838317e40f281e70c0206140c183890b1101e630586010382300410a81c1048a019c3058601180210c403c8031048207ac0f280c5012910ee010801f1855025663c802117c501e630586010382300404a824500ce10ec4c08be30ab6095422983f907e60ff41f58125001e30445dc80790722313a218c0950382091403384070c16180460083f307fa0034007827f02ee182c30081c118020254122840700ce003460883eb07e60ff41fc800f177200ac30385f903ce0e4445884ab0d6a1abc62791011546322c2c68c990a5e06442b68509142501e60f581e7032201e43d487cf02ce029c0598918812b0704122860b0c02300404a843b171a019c0f581e5002e031c5f143b584d23232122c1c10c1618042188466812b07040188245076a0254203800c876b070430586011802005409241c183ca079c1f9860b0c020fac041846903820ed421d843d006216040c28b688b0302042c080f9020230e400c8b988b0300c41f983eb16d10ed60e083f307fa020c13e86490c02182c23481eb03ca0ed4003808108a2031c37089230b022e6400b8bf4924717e4300858d01fa263c00b801f17111b860ad81011246005c5cc43b587e60ff4041827d0c9218043058469076a1b82484c02517b51b865b883fd07e6020c13c81ef038218043058469080e09f432786490c0e0fe430a86230c4210b438386e1228100d601a890896e7005c0108b9096e31804305808308d2101c1f983eb001a29e4220803116d31e941c54b4f880e17e430086150f4a1ad42c641c181060ff41f981c104f106ae24982ac810706ac5a7808304ea090c04a909116d12d2601886070bf207941f9860b07d62d225b6cba9003231325b4cb69001a0204656802117e92da64cd81eb03ca2da424980c696d307ac0f283fd07d6264a5a7c1ab010609d404a824305c200325a4c38b01fe16720d5c1ab07e60ff413d8461190d06ae12a84530bf2182c300842f08ce11a413a82690c92193c04a808303562d3c63e8c8116ce2d245f1849f08f60d0c140868296cf17e40f581e50c16031406382a709392d966208c2f028a2f6a5aec5f903ca079c300858b0b121c9c0c142ef8c0e17e40f283f30c1618041f586b30d6a162401882ef0b3a0e2a5a7c405001a08560408103191506ae300860b085e11a404184670c9e1924134827504aa114c1f58b4f042a0424341847318f231f40d58be2842b1804305842f08d2020c0f581e5018e114c3058601085e119c234827504d2020c12a8473042a0a041a18c7c969f07ac0f283fd07d60ab40628255169331f4648814517c52d165a28ced17da05146624b4596822d0e0118be896832cfc5fd8be5050a11e41a14b3f88f605141a1828319692ce635782f4965f06c40b24b298d52422a591c21904112c662ea852e82970c1c0a54a0d8d6a040c1e48a0c962f2b640aa4b15980a014a589c5551a192c2e2e8855e9607157c52285470baa14ca3a7c74f0eaa15cc2d98a4495fb14cc31f4afb80c20332579c209059a082a575c62b1a252ba610f8ae38526081a56ec74f186229b43a9487f8ef621fc2eb855e95b315342a984e695af0b6407b4acf83da1b2a564c5470b661832563c62b0c62328a561c05700b6163a55fc3cd078e0f9c1f2830d0d520be20e9c3cf0276074a55ec36f14a91b9655e8f950dca416a55ecabd20ce15bc7cb4abd8ad615a47cd4a79880e29e2558c05b00192abe00881f695370b4c13c4725879a1c9254bc2d504f12a561e2833681e7132c0794a9380b2098c1264a8f84b6089c0fb49f58d520c1c4fa4a8785aa07da53ec50909a529c61d487c294df0ea459b4a6d89ee27ca22fc34b08bd29ae354800b192d1d861498b868d230d2c3b0869121c129a63a1862b20fe1cb42e885a90b150a961528c5894cf002c30982f505ee0d343ec4a53866a0822098c05f026200324b0ca53205200444b04a638d520bda529c0130006343c52982f505ee0c641918a6314ba424a531c21d03e9297663f839694af0ca41044a538d5241e2528ca4f1efa3dcc2b48f70949f44342b7856d1fb12936191832903a9110e31d84071562110a525d1390949292631d806706ee0a641294a478d7e29124a3c94720663e142b79020928f251c2b685691f05251e4a38f8a948b1ad408184e88ca3170c3284a43897a19d48bb4a418c5e2eaa51ec0670c76093a51cc30703e928be0818a2e94671abc294832d0de528be291832d027d285650a8162945b003c006431f81f60c7a513c6af06561bca511c81f1443213454543ad80c60eb40c14a1b9da613c48174a1986360d5409b4a178a6214bc2a4841a942b16342d58af4941f03fc0c18a0d879e0be2505c2610606094430781fb00060bda3c7c0c50f1e0322503c4ed12dd178635a85e0940709fc317825293ff1abc17c49fd865208124fdc38300c609323f6c0630fd90b7635790e481e70b7407949f983aa) (ReplayFast.packedGroup 6 0x178c30380a9095617e4299855f09f61ad40818409001a108c1fe83eb040e045c15844238d6a10242f181ed0682108c30a44fb8d6a10241f983fd07d6004c13e839b0562424a21ecbe9002e2e4a08bc009022d0b9e00c8b92824300645c1411793761852054c0a9024210f408b80090002178c2fc83f30c020ff40fc8b810b02162413e803105ce0e6a08bc5e30152264c0908009000e045c2fc83f30c160ff40f686490f522e045a4890504fa0174314849f09f5264e00486a9137605f2484c32d026d1ca622989e4887b045c4c681eb03ca17e4305849d07fa0fac15680cb124d048635a85e30152001c000811703d607940f48121026e0bd40f6804b087a30ac00c8b90887b00a461980191729108e0c08729120904860f581e50bf2182c08b80a90d6a10f44dd849d07fa0fac15680cb000e09544c984eb02420fac05481e903ca001c09c81eb0bf2182c08b849d07fa0ab4065860115861ca452a890917ca108c65a490983d607942fc860b022e12741fe83eb055a032c4848423005233b24ddc0090bf20fcc30083fd073618c413e8ac3169104864dd80290bf2182c24e8ca91942048465a49bb8bf2182c24e8cc519c20484676499383d60ff41f582ad0bf2182c08b849d1422249c4c6c021004632923e4c02917c910f635a80a900121852054c1170c0e17e40f581e503d210f4054898d018a260433d80fb026e04e419687c90a55263608b898d131f32940138c2a931b045c0148025186502a60548bf1022e008c67040a98bc6045c1f581090bf2182c24f898f0152249e5f2802917d902a6054847b0687008465240a984aa249c4c680a90685263649a8453131a284a49ac1e503ce278405589ba924f07ac0f289350162249a4c7c117131d10f608b85f90c1612744c0843d131f2d0c662443d8bc6263c13a85f90c16045c24e898107fa0fac156825503d6079c4258993024233b465a8bfb179a11ec1418a308243264c1fe83eb055a07ac0f38121087a2f945d68285146327840378934887b0ff41f582ad03d6079c21e89e1126a284e03789999a4a2ef24c9cb4117da0514676498f8bc60fcc1fe827d002607ac0f3809b08a617e43058117093a260412a898f168a331a4c7c98f19da340c59f8bfa931f212c0a28b4117d9212e654802117e1045e0f581e507e60ff41f5899904fa045c02a89891325045e4258905022e2fe44c78bfa9333212c4828937880a1efa482c5f907e618041f589049097045c20283f307fa03fc5098937133209f41cd86b50d52212c02e8bfe9333178c12a86070bf207ac0f281e70c16004c02b8963013616740c18be913322fc2509c0ff022e10142f182550c0e17e40f581e503ce0fcc30583fd004232a46508cb5146209f400980570136284c2ce4a3187361aa465c4a2188e62e7a50ec4050bf218045c0839b0b120bb40184a13830626662298a1c931f008465a498983d6079424c80c6926f07ac0f283fd07d60ab45fd892380ba0312425c5f903ca079c30081850b122d7487c45818bf218042c48b48822f10142fc83f30c020ff41f581170b02015402e827d10961ad430a862b120b0e2c2c780309097045c2c0805d07fa0fac1f9805504fa10142fc86010b1600c41c587bf8d6643e22c0c117000e09542c085e30cba17e40f2860b03d2128c5f48be5050a009411d8bdb0fde1fd426e891d027204dc433883317ea300c281830f09a61b6c27686f502962ffa08bc2550b020ff41f5865d055a07ac0f281e9018a2fa45f28bd7050a08ec3fa8833004a2f6c26e80fb17ea04e4281811709a516062fc865d0c1602942518581123a10ea321d0f904f916062fc860b0cba029425184050f7e160486386430c2a181c2fc86b50a5e45023dfc5f90c16197405284a307fa0fac15681e503d2137407d8137084619243d482ef0f7e0e1c0108ca9195a15a466047bf804232a4656856b18a51ea62fc86010b160e1c2c446498bf218040188a550b11108e21e85e304aa07ac0f481f303da012c211823b0fea1f8c16f8021006232a42ad886c8b030fac2fc865d0ef610f430580a509460ff415685e304aa181c1fc81eb03ca079c0f483370b02262449a89e114622b145528115186e2d94624845300de1b4c3ac8bb3158231341d991450e0d10f61fc83f307fa0fac21e44238bf2182c32e80a509460ff41f582ad07f20fcc6638b9321ee11f414484228bc70fcc1fe827900f20ecc085458187f20fac19b81eb03ca11f44258d0b19762aaa21ec287051243da211c1eb03d2262449a802f14e50ece0f581e7000e2662177c1eb03ca24dc1d9410b87fa0fcc13c807903d6079c085809b001210f413d412188f211f45f6410b87fa0fcc13c806b04f6181c3058005001e0bbc5c6858102160484216890519c1048617785f90c0243e42c484dd003230da085c00507fa0fcc13c800f00020bbc2c0855b04aa09ec5c6839b00d617e40f281e70c1618042f1810b0c2a43e4323824503060d7c0908423094645042c485030ab6137426c851f0d8a1bd463e823d0fde1fd443387e316da10e4648807d08fa300a211c1eb03ca031c062847308320a0421c87bf2196207c6688cd914423372090c5f903d60794305841b08e6128c0628281219631f2085c0010c0e17e40f581e50c1610b424e810b018e108c0908bed19da0a1c23e8acd0475)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c36c8269048600320d5c42912c1035600e8023082606ac10084ab01aa00a45c840d5881212ac06a8011005231e206ac0fb0956025406a87c8840303ec48441ab81f6160209ec1eb03ce003c04d40d1818a0a8424e4095835612ac09e80d100aa212c0f581e7035602a4068809f08a604f402a860b0bf2025430381e501f616740f481390a0612ac1008c5317ca008c65284dd16a632b2100c1eb03ce06ac05480d1013e114c09e80550c1617e404a860703ca03ec2ce81e90272140c255834309ba00a4100434380422f7c5a98bf481a312ac0688bbd1232034409e84ab177a06ac07d8095006207940f4813700522f0426e82ed0012108c87c8bc8827b03ec2c080fb0c0e17e40f281e9068604f409c800d081214aa09ec343035607940f380fb012a061425580d10c0e17e409e852b148a266400289050c0e18044cd91850a010d0e1f081ab03ca079c07d8095030a12ac0688343015207ac0f484dd0272140c643843d177a32b404f8453088910f60f581e7087a027c229867b088b2d4c627443d80362dfa1f0c0d106860fe41f983fd07d60f8420290a3001e2ee21f0c1e903ca03ec09c85810956034430385f90a561024851800f133103460d580fb012a00c430385f903d6079430083fd07d607a40688139026e045c48284ab0b020bb421e8981018a0f84156863113121cac2958409148a1ae4280443d812a00c40d580fb01a2045c255843d03ca07a409b82ed05be160448281390c0e17e40f58601000200244b0804b0852185430e852b0e3e2cec522411783ca079c08b443d868631e400d8b8c8507006c5f240d180d60d0c0d5860b0c020ff41f5846909560aac21e8be3190e11540f58c79171a31f414180d1126510f61a18be303d207940d580fb02720ff41f584ab05561804305806b08d202a42fc80af093e128c20c867512c10d0e25581e503ce03ec04a843d030a0d0a21ec1ab015203ec04a803103ca07a4000843c86870d0c1f581ab120a1acc05485f903d60794305860107fa07ec000800500262e0423482ad018a128c87c8bc9015e2fda1a1c095006203ec0f281e9068510f60fd834385be04da0d5c09500620fac1f981ab00ca0e2c0f281e901f604dc176863716ad06ae04a803107d60fcc0f281e701f606141c58637080e07a409b82ed0c2902560f581e507fa0fac25584a1012a018406281ab018d0256255809509ba0804014809509561374485820186862fb204ac0fb03ca07a44c384ab040210f40088094887b12ac21e802100362e0a21ecb7317c9080607d81e503d208041878136840303ec2c08200841b101c31990d08403128420380fb15620ff425080fb07e6080413e862d14f22d3a100c0fb07fa0fac25582ab0942101c1008be5177a0834222800c841b101c07d80af08820032100c5e301f60ff41f584ab05561284203855b001a111c222802117ea2fa426b882d210e219c36e875704020a143438bfa840307ac0f48201003608340258b82815f07ac0f281e7087a27240578a8900da277a057c0ab015e29622f1c4ab197a008460144a181f612ac2fc81e503ce18040f485e30b1616243f8805d00ae04e428184a1109524660108bac8943156c48c8cad09422ef248cc55b00422fd45d684a188aa12822f1c92709ba1ad420484ab03d607941fe83eb1232031406385e3055924660f289270d6a102425585f903d618041fe83eb00ba163c48c80cb21be0ab248cc4dd0d6a10242fc860b1231178e2f18614931b0c3c1af8344924f12ac26e8927095613744c644d189e21342041c1eb03ce1b64041809a92c307ac0f4804c926b092c30a492f8bf2180403181250b1d24b6054809e9233437c24e491383ca079c03181849217008c5f249098c0e17e40f281e921a51ea603281828cf7006c5cc4675800a000c00085f903ca079c30084dd0cea06145ae90df0b1119d65fc89048c87000c00085f903ca079c30080310306162a2f1c5f903d60794305849f0cf603122c0c1e503d2242221ec1eb03ca10f42c085e300e6247c05a892c8bc707ac0f281e7122602d4488458183ca079c03880ad00de26ba21ec43d00de24d221ec1eb03ce24bc0398918820f17e40f281e70c02002400584090b120612054c0a9020e178c173c32b1601041e2f180a9153207ac0f281e7020e160421e890500ba040406280c703060614255828108e60d7c2ad864321960b9c617464383ca079c083843d120a01742c08101030a156c0c1835f015207ac06282810bc643ec0f98b671312331c6858961108e340a21ec5810812041c2f183f307fa1ac4081843c8b0302a408384230d66178c32182e10b01190e083842301521acc1f983fd16ce002402a86428b030fcc1fe8405087b421432144238bf207940f38601120a162407f811780ba0612083c5e301522a6412a86070bf20fcc305860107fa12ac2118405022e14bc8a0847309461ea4018835f1702160413e8a1d073618a410586a9020e19d4329845312162a9c21e490b97e2005c5cb47a98bf218045fc8588822f02a421184050bc60fcc1fe83eb02061ad43d4820705620e6c13e8013022e00323d4c0a9043a178a324c47d050e2a2a211c0a90956108c551801d1865108e2f180a90956108c30385f90a66182c24f8a99004e2e545f68cf5182e33940a18509121513ee00c8c328847) (ReplayFast.packedGroup 6 0x41c176839d024203440f581e508da1112223c06118c5048609082ec887b007c5ef42ed820e03442c080d10bf21804109858d003e10f431d86b5087d04861ce834280df07ac0f281e7145626bc037891e820f08dc085812105da241408384b5088e2fc48a9867b09ae2e5a33dc011190d135e00c80d0888f08dc48280a908aa19ec21a84d7104e111c3cc8d1c8cf703fc0f581e508e619ec08b80cb0ab60a0486489c68cf7034433acbe300322e0c54c802517c9135e0f581e7129e2a440368a04888f08dc4828107015207ac0f289230bf20fcc305860109462fdc314867507350bb6068801f02160bb4223867b047e1fbc42686b90c66135a35ccc0708e6101c5fd8a8b18061abc0918bf68cf712d4068802700322fb466b8b82888f111c0688633003e135a33ac6590d521d4226bc2ed080e05f45ff444785020bb42238287050a2f948498be2888f12d45fd42ed873a06ae068844700320d0c5ca8a991901048608580d1096a04845d681ab05d9111e01380d0835708dc0f581e5073a24145e180ff00ba045c06380c50ab611cc14090ca824308dc06885f903d6079c300809f16922b0c054813d03560e7409041ab8bf208dc5a48601158604f4068802703562e52085c35f0cea0d04081810b088e12d45f1830717fd12862c080d082170d7c33a81030062042c000892f0bf21804068858f00c216041af867506820344250836909ad1286627830718d9042e2fc860106be00c40f281e70cea040c0c1858f02161ad417e410b86be19d40f281e70206060c2fc86010062163c068810b004e007c62d839d17bd042e1af867503ca079c08181830bf21804018858f01a212841b4801f180e0e7408544a18942034233ac0310bf207940f386010b1a162407f87a88bc7007c5f8459d81022f1a255c025177a11b4255411f81a207940f48119023e25ea041c0831919160600f8be889af007c60344b5803e0342255c01f1759128600f8be9073a11160138cc4887b009c5f642ed804e2f02085c02719f1034604a80d10206178a068c09505da30dc068845303d6079c22a8bb3187a027c13a810a88771a9c1cd42ed812a30f431684070c2a02543548c4485070404222424b853a2daa068c095049602540688c37073a0bb20c0c1eb03ce135a09ec00f095604f2068c095188a07ac0f3860b0c0210bc06880a903020a0c04f82ef226218ac23342ef8012001436c4283812a0604068842f015231143058601187a18ac3a184690cb1060621780d10152025462281e503ce24140c080ff030a0004141418181a210bc48280950bf218042ad8589086e040441387990302111c125c43b17b5060604a8c450bf218042c486a7120a041c61781eb03ca0d7c0c0823f0502092c0628bda8507204c613424b812a0a1c6208095073630f2068c09501a22f6c21e8095049616046268095188a10144e6424b880a034404a8c45086e207c42689cd012a31345ed842f188a17e430583eb050631042518779049611f42508c48849710142fc86010d4618548a0851f0b1200c412582ee894307ac0f2875914c22a2a141c405012a12d462240d1812a128462281eb03ca035402f8283189a16040688989018e03146208473050210cc40f884d15161f1462440d180be10bc06844a1812a16745ed828300be12846268581188a07ac0f280c7018a11cc14082a10866310440f884d151626ac624428380be1014141459d812a12846268581085e17e40f581e50c161804052859d0b1e19d420288c1114e127c05688e88ceb025462286438d5205da2cec095085e041c2ce81010bc7020461c459d812a018c622842f03821a9c0bb4581812a156c2b78569184630e40808912894302546138095188a1d0c21781eb03ce182c3008b1108d22902176c09518660bb400e84a08877025400b843a89f7147c51344dd84f21962222c1e503ce1112085c2690215135e04d84ab80f21b62041c1eb03ce004c5888082888f07940f3844689432a8c615444780ba060a06ac05f01a911162c18065030910f60118c3288772a8c21d43e1880a22c21a1c2ed012a263a06ac0d503d607942368095131e0354176c025012a00a461940d58c72101489880d503d6079406282a1181211b463c8095004a311206ac1eb03ca11b406a801b012a00646154283880e0342121c6b3070a0be2100c385068906ae04a84fa81a317e40f581e50c16034406340d5812a2e240f581e508da00945c840a78bf2180420384090b15025605384ab03560a0c06a840501f6025402f82ed001906ae00b80a681ab029c06a84ab00363292053c09503d6079c0538b110402003c5c640a781aa029c5ca80d50356035404a80fb03d2079409b82df0c0e17e42c081390a5610246408011216106ae2fc80fb012a0e4430080310356163c0928011190106ae30385f901f616040f481e5027214ac35a840921fa0252053c0fb012a0e442fc83f903ca0fcc30081e9080a137409c850303560bb412183430022029c018858d14aa273418640a7812a0e442fc860106be0e142c68c8b012a0e446278095072212ac0f581e7193a15b484a80a70042246c54f8bbc868712ac5b942ed800207940f480fb026e1374202809503d603141ce864305da24d2121cb8300222f8a0d5c1ab012a03ec202800d00be12ac4d8420181f602540f581e700b2)) (q (ReplayFast.packedGroup 6 0x3041638bfd00810b8e16f82e31a25210e3178265133e094412781fb166a0b3433d4813a2e604fa305c0c50c160332265c4cb098a196a3fdc06304a2093c1be8371051a034222fc55f08be29123fcc2f905e2183c08382508fbf03fc17b8aa100811f2635980630f26116c27f46d987ae1b623e2c7670c621a0218bc33b03fe0c5a3d4c04521e51e361bd873507a20be23bcc5cf09451d461ea87768e7b006c6e84725803637722a9c55306851c6e1e281e48dab0e9406840df996e1b5406f403180622ca237cc70301a91bde09486d98bbe075235cc795111d1a4e2d884b789820352053c4c5014d037e25b80de8a371ab428d84ea81af035c38d81468d2339dc4ca90068cf70e7c1e380d08ceb0ca435481eb09561852328c69522f5183623c895e8c1712fc56b45c387e20f94128824d0c6a0aca211d08f0a420d0c247848b09ca170c2114607838604da300c5d90a5517e67948f350a0a3cb2242c48501a9075e25c809c83a7074c0eb45e9a2663fa22f3c7f50fa205a22f1c6190d8d168e169865485930b2c15640df8592037a2d0c5cf2281154e00490de80f704e409f855300f5167e0e1813882ff28bc29180af02fe157a2ced1510966148405185c50b9e1404855857501a9166e2e985d90abd16661c182f8875b0dc41d6459388fa288c21c45818eb216022c5c541024916061b48285067d15ee1b4833e8acf1aac318878c823b0a1c3ac811d047d140627386f709d513ee20486b121f1138e202800f021608bc093912d09c310a402744d78c6e064a25ac39f01a100c601889f4895700c453544a1806221e224bc0310e4911b60188ac888cf00c44b9445f8062194222dc0310d21111601889ee887b00c452e44318062117a211c0311495100e01885a287fb00c437c43f9806221f21f9c0310b250fae01888b687b700c442143b58062179a1d9c031092d0e7601884e0872300c422d4361806225721a1c0310bd109de0188276833300c40cc426b806209aa177c0310b3d0bb60188c24850700c463f424580622aea10ac03114f507ae0188c9a83d300c455c41e78062166a0f2c031156507060188598837b00c45e741ab8062159a0c0c0310b4101060188040814700c4051413d80621fea090c0310af5047e01887f8823700c41ed411780621cf2089c03113a9041e01887de81ab00c430640d18062100a057c32d13fd02a60308360814f023c861409f80ba07248b54095801e254a041c1c3111204e403dc34f02b101ce35884e280df11e457b406d8ad210da018c06d080e00c431686150d6a01bc01881ab012a181c2fc80730a5e1072037c06d03560e74214806e80f31aa421f403180da00c4305860108e2016c041407380da01c6316840721a101b603886010c1600c423481eb03ce01e488d801300da034400c8b8c80e301b403880d103d60794012801900de11b45c840718c161804018846708d20914315807905de01c489886010c1600c42348013192901c603686010c1600c4234818100aa01be14180d080db00c403c86010c1611a41778467027a015c02c8430806300c4057863721ae06aa018c1eb03ce00c4036806f176e027c08d80a880df01b405783f903ca079c1f983fd07d601c4031806f0d260ecc2ce407180da02bc0f581e70152027c5e4828b17a101be0f281e700c61a4c0e0406d80da115408b406d815e034408380d5015201b4089807100dd01b60f381e912e207ac0f4898500da241a038c1eb03ca079c03889b900da2492038c1eb03ca079c0398071122100c60ad80af0bf2180408b807b06be00c42c5835f0d62056c01880a701a20064090811f21f22e72090c6b101a2009487c8cb0823f1ac454c90f91919045e0688019004a2e5c6548a99190d01ee057810701aa02a40688019004a01ec5c88c79021700440de407b83d6079c057810701aa02a404f860703ca180408580c5018e2d9c140847300f6115408b8bc9219625342ad856b178a1404522407b8502034400c807b17262a6463e410b815e041c06a80a9000226d40688019171a00040f581e90429041e068801f0ce902be0f581e7020e02bc0858117023e0482141c019003e2e0a090c0d103d60794255411f813e046e58883b4822f07ac0f3892d177d02be08580af120a03440f581e5022e11b408d802518a5046e08580af120a045c0f581e508da17e4300858f0506048408f85f90c02163c06881e9004a32b44a38b530236267208fc1eb03ca11b4068809507f20fac08186b509d600941a1811f1982147c2b7833715cd048608580af120a045c0f581e508da0484068428381a21154090c0251951045e068811708aa178a08bc5f90c02163c0688117087a07a425a8bf1180e04842b7899c824303445f88bf502362d4a08bc0d10bc617e4300858f0d6a102448280d103ca07a408b84b517be15bc52d81131339045e0bb8d26815f042c08385f90c160ff41f5839119ba02a4663845502420a0c3bc811717d20ac425180ae822f0e446688cc701fe17e40f581e50c160ff41f5805d022e26042ad8473093a10dc40f80c5109a0a041568a8b09f63362141c10b050601744c48b6706850a0e0838391094104861c884230941042e083810b01a207940f38121072203fc1418065030a156c17684470b010bb666e8ccb01a233444c18cd9080e33544d98ccc8243) (ReplayFast.packedGroup 6 0x7c48b489186b23462445c01f0032355a438c47d16a90f261e480c49073001c8a088390e311dfe312877f0c3d2006400861e90d715c406a40db8dfa1b8c37883d101b521964c482f8904327c409f48118d3618823c6c577045a08a4068412f879e04ba11ac2cd040608d23b6c2cb059e1bea10ac2f7042a2ce23b4c6fd037218943a2c4c70859035e2d680d6884703f4211433d94d2025a070c33d01c1029e31a80a68e730d34499408381f2020a04fc5f5013d195e31486568e4703ec391471b8d661e322cec0fd0b391c2e07d8a188df30de4507443d878e10f2347c4070d1d06b626081ac806b177401a46f781fe2082371c6a311f105fe07d817e8b3303fc2cc459f81f2167a362c011151d1a4e1b58a0a8d1b004c43240a381fa028a32fc34d0e3517e624c841a8baf1ab449145d38a9e1a4a2cac5ad0cbd02be07d80ae852318d4148457786161d2c0cf44b580220492222c999088911ae37986ef0e1626642ec854b01a9118e38280d087970f4c1e68136877f17542eb868686ff17542eb867e869300a472f433b8a9615343778137142d097e063849b04bd0c4e34e80d4856f0fc415642798bf209e480e8507206109e6284850b202909be263862084bf122406a41ff8bae21aa04bc0972309047e1e38040822717ec3018468812f1a943a188110d8a0d5c2e983a7012e0b5c068837b012e1a943a18695077e002c3158d1305f1025e352874310221b141ab85d30012044c203862b0ca6025c5678283020a188c26084690b561d141e5894282270e9c315825f01a20dfc39689cd11b5025e3a1862b0ca61a943628703077e025c20385d310220d5c089811f03fe188c215826f04ee11a42f885ab10e109be35287430d8a18ac3298409080a20441ab85d30e06047c0ff862308561b8c0058005074e0fa413c8465011e0ff402584b50eda1cb4218834883ff174c3a1862b0ca61a9436287030812002c202800510220d5c30e82d322061194231808f07fa1b8c02684b5131e0d2208fc62b0ca6047c311810705a6440c11a83fd0c9a1db4396411f880a44fa089c7430c56194c2028407074e047c54b9103022611aa08fc27704de0ff427985cf0969044e015865d0e8618ac0028009074e1c2413c910307d20adc165862300961a0429e84bb0ed232bc08980a5018a1e3c2ca88a90dee044439c888b1122458456d868d11ae231c468833b03fe0eec1894097880e20442e983a70d4a1d0c36283570c56047c32985770df227342ae81ed1396025c13b8469070e1d12454c8ff01be22a20f6c3a7020e07b404b49cd87aa01024e5c00b00120a0c0828b3d07960f5c0c14097801600241f483cb07ae09e404b8182862f45841dd83168df3101c31587430d4a1cb44a183810b5609dc23445778e8618ac35286c510220d5c2e983a7023e194c23184c10aee1cb41c489ce8aef18ac32984c108c615dc08386228aef0f542ae89ce823f18ac3a186a505ae047c06887330e5a1db42bb869d0df11b8e2a589cb12861b8c43a49cb8b56173406a45d3851618ac3a1865509861a9436285d3077e1a5438188710b5603522e9c62b0e86195435286c510220d5c34f84b50ba21cb41bd887e896b250c83f876d096915662d585cf221d0d262ac8349027e174c06a498f8c561d0c352898f0ba20b7c396498f85be41fa06ec103065a02bc29180dd139517ae2f5832b131d272e35a86f29393173429985fb0b1d26ee031838307821f7c1284723880a0cb435780af0e46185243fc301060a0342361c00f12c50c562c2917112820e1c3c986c321d21cbc1e88631062a21fa4dcc06106851f5e2b689cb16b1179e3eb83690bcd26d612a810a8d1f016c009868f001926c64018f2e83832b7c0e08174935f26bc2028f291e26210461d49af9e660c1c789499f86fe03424cbc0ff0d5e0e0c42540a78542017c12780a70191252602a80e30f1d155616683cd04060ab2235c46b13da06d4260855508591c9e0548727076d1c66063871901910dd620486ad073502f61ba872c806b101420380bd093d00ce1e780d0805f00bc01a8948805f00cc01789968f0f1e1c82941ad807606b24bbc3a912ed267607e86b50652266e4c782f4933317d4301852c932b00846ac449580060cd424a49438d4a18ac4a149938bc2263e4c483448fbb01942bc85f50be20ef43ee844a927f15e42fa85f108be157c31685d5127d24f637886ef079624f24c4caf30416345433d42db87ee303c1ad82db0c49261e030839c930b12ec26480c69303107458c841a83b3177406181d892f703f4288814f02750e8e35c8a5f07461f0a33ac0fb0ce925ce07d86af092b04ec4c586f0890b12542424133826610724b8c50509a5258626985030b4d257e582827c92bb14a4498495395da1bea4a7c1030061253611481f692670cdc10b80d0925f0c64591492d85fe0102493c6032229241e35989068ecb01843b2492580aa070c07c892501a2047c667492580aa0a5c07280c49247000c48fc51f123713ac48cc4e7228242ac2e785a919260352391c60f22821bcc2ed83cb0cee1c8a3e0c62f0f8110c61cf843092271554383440388061852488c2930409242e41790b9166610e2484c3e507e20aaa483c38510970bdc42582f8920b06340c283a3167922de25f80d490fb12340de487988fa115421a484b8696))) (q (q (ReplayFast.packedGroup 6 0xdfc19f8b5b14ca0d943458859037d129e00d8d8f0b4e335c2818473094d29ee0128efe94e700646c749459ed625147bc40d38a42034a4a2cf730d4e009477f84b3124522c64a286b308b60024458445b870a116c17b43b38766107248cca7312463daa259c521096603f448c4a739ef210148c28f7494df04dc5d1813a912f3e847b88f9f112e29ae10e8b0114d3424c1e68221925e0a0c51c415f94a6057c0ae80af044227ba05bcbbb016d2986357832b10c9292e112842913d928be4f68b13036926fe43f8a628e4714a439147c183320ddc3e048979f0626fc7b88a4b080a004444b808109c70034008822f19ae138c69e84e1017203ca3c6c011006115de2bb878d01a21a7c0dc45138a2626b24dfc9bf1f0516de2db8468887b08744978307129e28e41a08013087a424a22ec55f06ba03741968a2f08ae117244bcf7114c20e4c44b4873843a18844398aa8912f365c44b801d1f29298644b8f9500523e0a069c6a701fa246406943b38766106a52ec1030d6a148448c84b293371ad44cd4a5b8c9645e244bcf9d1ee23e843cb86a7112e16746cb80191e09292e0148f94923f1ab448f49b3880e26ca51dc027003a00a477f8d8f1ed60cd43304a3793120bd212bc2570099280e88f80d09373136438644e58a4203f4272496980523b924aec1c9018d24c66a584551bc121f630181548eef337c0c6471999be1b421d9c50f07651ba62ed877283a712f4340413983a604e22e9c2650fd1154e876914c89230f1c156445d8b3645e21f6c45d07d90ade1e382b707150e960808bef07d9076e1d281da8907120c24844dd8d6a040c48d41218a9e15241ae4073824201ca262c5ab0b6213920efc0d50a9615440ef403985b21314044803901ed135635a81031095123627584e50d4e192a22ec60f09d11106030886b01aa112c1c8885d020211020f2c6b503c9079e009872883cb212c4ea836b06ee07940f344418e3203dc8b483e921e106ce1b485f721ea06ca1f1c69d06b50d9e1408ad283c3223c02e8899018e0b3c0f0436186d211021a1c0fb0386017452f818305e20ea466d405b937218cc24686e90f4a016c1b3841b12ba45041b0887d0ba6140c2a9861b19ae11741a183e31d0e005c6e543e387c63fd21a1c633091a1ba41b3836110fa154c20d895d0ba6186c22e834300ca3dd2224c4d5217a10421b3c36106cd11062b68ad0884f0d7c19f43e38ada0f8a1b3c05b099a1234319840706ce112449885cd146d0f8e1b48b4d15a220bc3ab909707c61a1a1b3c05b099a12341b385f11262083450b4367891a0d9c20d854912610d9e2468633083624c426085531495016e2208777091a18cc1b384491476106c260893100b6203421386e9080e154c238861508ba17c430d8969142d110624683671476106c49885490c66112402d880d084e1ba44ae85250ba6116430d845d1fc90d9e2a984410686123420d806700b61ba431983670c3611760fb8b0514050d9e498848d0c66101c33f83670ba511062138fe5084e0d0c02d87a500ca24c42e6858d0b5a1104033863308ba194c34b84dc946f434450b445d8f4a0d0c0328427126217342c685ad088218cc22e865894570be41cf82f488bb109c1a187a512621734246841b0a92019c51b863313720e9c1d083f107ca4474178852f065211723bbc4270aa63f922e9c7a5091a18cc341867f14561d4222ec77705561a1a213c5d3091a109c20d85f50f4a123431984c70d0619fc8a0851f0ea1109e22e8a45084e21ae2bc886a88bb123420d445988ba116406a45d3891a18cc20d89310a3213642e9844894b3130c2384a4b81aa11c42e68448946f001c1a14a31894204224a6c94d01a11c5e00b8e84896f106c8a08525096d1ba600083428aa71234319853d0ca21a5451586e90ea2154c38b865308b2117420d842701a91ba62468651080e24c4374839a945718cc1bf89309407062413e82d70d0508ce37f8233036908661e683c507d20f94501824c842f085c10c80d082f318bc0bc438f871e0d44489841c922b1aa4183814b16520bdc48a87051529289e35481eb052a0c6419180d110fe0bdc50ec3a50d9528661bb80d0839b018422380a9092616ac44c80cd039a1632509c103130d24d635a8103080a082c49a82f894230a3c14f80410cf61fa23d9c59b0f6504a609480c4941f0a341b580d0941715441ae4a058baa031a4bbc5250b411f061b5805f0f8203423dbc06708bd1e0e28c84f701a902de43f89cc80a30004028804b016e0b3c3db472f8d660be4399872f0c6231ea3a7c1030e9e0eac55e4587800600041c389410f06161c4bb818a9223087c48849d793ae2f9c8a049ff948a04041a08a6f031527d623d87fe93e3003c39441a9835216bc536486590ca0bd236ac3c70da927be1a9867a8b93010c09b41bf8b9206fa4f0c3550081277e01d84c901ed27561a683530bc108d61a682348a5b152429648a987d222a240cc62910311ca62038ab08133026404d82550e51273e23e82872195273655e8a3713970c640684999a11e113c22e80d4931f00740148d9e926703ec48b449189220352491c0291edd245e0128f1691ff00a47db48f980523eba46dd1811fc9235e04080270f4123460138faa918f0da408e48a985b21e3a445c8a9004a222a454c8a91ca2006c6a948a98042) (ReplayFast.packedGroup 6 0x1db61c988728e5f1a8c45c46bd8d5e246235cc34d14051a2e16688a88cdf0fc43b642158d5e0852211c42322a116b62f885ac8cdb18e434546498532283a30bc62d133118165dd89cc8b4317342d045d381fe1cba2d4c62f0ba5137e2d489b888bb05fc22e43a58b060e9221dc4090875079608181e489b3102484844b78c761eda251c4051355111626c8444868f0b344f74035897e00d219dc5f3067507760ee834688df0cb44b944198d4e276c48d83e38a1e1ae2043c635010d0f7e53a89d707bd0d6e2cc89bb079a0f020d7c0191b650106020842f0d6a167420481af1cc205dc73441af803e3c540bb8f1c808301040d742958032367a0d7c42f0d6a1674512411d88fa19244c6811c808310bc14a81bf133a1374081861b06d2247c35a8041035e137c1ad41af89ba1064239810313360c8c18c85190a1e247c4ce86b5046e10bc20484a3190a11bc25e8c8f148a1af41f18acf1cd10106081899b06460c6448f84dd0a32143c4ce86b50836109406a885d0b5a010426f84b7035d010628c850f084a035411b866d0c0a343430b861d09ee0104365461b9ce2007c79246058cde186c34f86048cdf196c3108a1f04ee2a6a336c237085e18f421f45ad8b5a11b4522435b88320d6c336843e835f106c0d7861b087e19bc10341af835e31aa35ec17d136e188c31e86bd1406287c32d4041840e010432d464987ba21443244adb93a63c8a14ac10313360c8c18c84dd156e1464287891f133a1ad414a841b084a03542ba89db148a12dc2da818706da280c10384670c410a56081899b06460c6426e8ab70a32143c48f899d0d6a10bc20c8295097a26dc686862314062b561829124852b128c06a82950aea0bbc06881a5030d1de607e90ab0ef12b3e7f9811d1fdd2b1e72f80171b3d25564aa8e8094971484855915101fa1de63bc848d0945203e00f880e944b397c00f8f1284471c1c68682230411276e080857514d904c652589da810f101409884990bf2017c15090ef0192093c263803b010e430a430c7f710c126164c281e0924b078450b491d8ab615ac0df838714bd21ee00d8de2907703ec012883a8fe3376400c8f4c8373289443d81b88e33017466b86c301860eb438c46b98a3224721d1c6b90b6a0e8a09ec89319ae10a409e472b803637322d8c0251eb907860e181e08ae716c427c451f958e06d2243c387128201740e18cf307521fc21d9c79312820d2c192892485b71a6c13f413d890e1ac41d9851f027a15cc53685b303fe0b6c1ad41ff8e5607fc39947c58d361f12566c473105e114c84b8836959311cc22988378a7a20dc40c49038036240a3d5d09f0f5642ea481c0251b05240602f845a9017006c6ae46898c560a2c48084530d12240a2b3c6310d561d9c40585668e9f41fc0ff89428cd31a24334472fa222161418a89410f260e1c397834b061a1d243a74ac78d82025a562c4790cc92b0e03d84e68d331a0434383bf0d31159e3b386ab0c62159c3aac72d0b5a1d52560c74906192a263158a8889c3003c66b85a709c2175407784a2957710141cd445b8d66116a19ec6a5067929561c28a549573009478d4ab3804a3c72558c0251e292aae44780930d71161e03280ff0b0d2a9601080251ca5161e20385870019029e24980a7088d2a8e00d8da8953f398c02d8e6a953317a475e4a97804e3c522f4c4ed012e17a2548c39b1cd12a3e1cd8fc0951321fc34b890094f703f41ce471d880e1c7484e499580362652539c01b1ab51c9e31b84070e4d29960108e909487006c6ec4a3b8e860c3251bc0251e8d28b60128d848e4f1c9c30a4a2780be0a845b5493d86360bd2144c2890b2521660208252896f1c1c686835705e90d9634a865485b70b6c56341bf86ca12dc0df8219810229820c0c62f0536017c5b0817515aa08640c047ff8526317a3d1c2770f6112de49e8365037e225c7bd84b71efa27d423a87ff1cb63ddc23982a70a7a3dd225bc5051eea2164269882d105e206c85c801d00460ae46c78e5b0f463dda232c465096d276e1128ad30852335c521862290c717e4431861b168d25165b18af0927b0d947b78f7b1eea02040df88971ef210143df8f7d0d5210fc33a839b03d63bfc7bb830f13b50d967b9810306ca247c51d8f6e8d331a6424f49238656090a486c0fb0d660ca451b8b2690d318bc14d805f18b22b540c0484f80b228b225bc485096d1e0e112890c8dc7021c1b5824c89bf340426f8609020613743c18a268d171acc68d868a86cb3dcc1b28f791efa3dcc0df86e31ede26745324825904a10e2371c6a7037e225c2ce8eff1eea3dec204843b1eee1a9c0bb8f6d0c12040c26e899b0a06146418783dd10de21a442786491cb61b8c2ad8a6d123b035421283b28dc71f8c21c847319ae29ca0dfc1bf1ed5116e22d82428cef1abc49e82f88a531bf43518529128906fe49181be8a531a8c21f891d0a5219dc3714945923a14a43764923928a248a532c0271dfd25163918a7a923302bc196893c91631024356817690b313b404b8f7888bb148c22e468b9162090a30fc6890c3d129e00d80291b2911d623c87fe86cb13ec7ba41bf837e3dea19fc6a9073506fe48c8945099a058c44b8f6b1efa29442538f6f0ffe27d4282847508f2396c7ba8f7708e63df434a86290a7a194414082a10eae0e643a88f6d004a)) (q (ReplayFast.packedGroup 6 0xa47098f6b09223acc7da882b09e21eec08789791f61287e4f78a0f0b0e29e4032841311fe246c1a4830f143d246e01484911f7220b4433891a93bb21fc4ee4a1f83862812507c3290cc1281609b813f029e00dc502852a889f24142274a03a12e42e421c855b14be0d7c1c3823f050a3ebc2b48fb893df224c00e898f0cea36b24ebc40702463c724e6c30f123512467598fb709e225c21a1c1c315f6158c16782ad06f20f341a140e5880e223c0e1806515f6158c04280e50922060a4ddc0191e3d26e60118e6a8bb311e40af8fc708ea2b947e48b251ed9111622285330bb206124c6c0271e351aee23c8ae511fd183605786bb06be263430680230ad239c24dbc4751ce126ae0df8fed14a21d644cdc3691049263672f898d1f71266635d819a931b15a44e749778046009c727434980460d224b9c0271e31256e0148fac92a700746d24935804600746aa491f8e06200248dc50507b9245607f88fb99c60ca40e1914311110d867b58faf06c23eda35ec0271e3d066e35e815d015e1bfc37e819a917300a47dc419783861aa407f8197111204dc1809134912700740138d7c911700a47d94881805234a22cacf7b13a239ba0d3c3a9034d11861b487d686c314143ac836087b32b7c23083d904d2165432c45ada0020da47bd4459863a16b2226c62d00c2120c22c844c81bb040c35a852301ba13aa41cca5f038625dc41c4425861e270a0f0c42503c120662b4875907ea2d8c41245b78d2a16dc40c48398b1216bc0c1479b80323cf23c1c01b1b4d1d861bf84b28dd7070c30541318a3204c2374d0b9138d1b9e2b489c68dc713c454c467189e23b0a333c47d173d18562b485928c13137428cc5a70cc21b9c3c1450d80ba01042b19141018e072450b44e189e21f5a26ec0bf0261133e2ad879a890301542d585af1009119627886de817f169c2148cd7017e19821f1c27708ca1962098c0410b4e10a466b813110b619841128ad3025a138458a407d803e3c6a020ca5d0082040c48f4041899e010435a810300fa246c24083e30bfa182421f84dd0a1a3d9c00c8df4899f01f456d848180fa049c2678fb7004a3c8a03ec48100fa14640fe80410d6a040c48d83e30a1a009400d8d888a33049c03e448180fa01040818405024e1ad448d86090c2a0f8c2fe84dd0a1a1204799450d820613dc48a44dd925e08748498761087a1c1c31082a301a20c0c2864223925e0c8c45c407d80fa088c20286b5098b05dc559422380fa137402083e3044617f428c84050d6a05dc26286671f6113162678fb084471ad4020838309fe088c0d284c48ccf010402f84d9053624d43138a4d018a0c8c35c86e315ad16b618082f480fb16b403e801b0c3f00946be45ad8b5a01f42e3cd9f00323c4a2d6c07d00821ad4081891b07c617f42d6886506460c4420c85c700323c822e3c0410d6a040c48d83e30bfa16b420c8dac834b040c02e857506da06940c544198d6a13dc18286ca8623219418c86b915c6034209ec2930d16081a03ec10300821b0c03e84191126169c66b8503027a11cc18880251e3238147928f1f08aa1d64142888108690c4670a8fbd1e2a3f0c7e48455062210d468f83dc80fb040c02086c30832224c2d38cd70852140c09e8473099e384c7d68455086a207c42688671f723ecc03e87590dea187c33344cf8852335c2d38041132602fe1128ad3099e02fa290c01100be098c07189528a1f004c47d44e588e6108420d44b38a7a1d443284481803236fa220c95b0dd24502211c7591559089e1138aae88331824020848f032609642408cd70c1e1464220422382021064020415b8c5a064a069c15b01c620e4639847312920a0425740bf817e014a020c04101a6143a09cc3070b8d0106020822301fa148428781270b8a12cc85586eb0ce221ac09c84e5221201240fc42238b06019457f842281a7049c111888a808325cc020898d1caa034c749498d808225cc4c680251ce92636111850e8b6f16dc32a49738042143c1118041024e005c6db49298022253a32bc9191f61143e32b81030d6a13742878519123212047f880d510d629b248cc62d087d12062408cfe8ee7256c58587728b77160c032845e8967000c0008521096642ac37591510c1e122c21185830b7621aa45dc0251e491de648986208caf0104732801f1e32034c7ef459d92523c6203fc89100fd035e17c8ab7030d028e2af8a5b06b9010606b86a7085e167402080a303fa049c44540d79232035c45d842f1496396206bc9191176195c6778abb0d4e18a406b8e588caf22ec48c865701a6395a32bc9191d2d0ebe317835a81470ebc48c88bb0146393a329c35f0e291316550830c875f24641d7804101a600947274485804a3c821d7cff1085e25cc2ce860f01ae454421785210ef1035e8a885c501fa14842028695090a131440c86570ca60ebc06b84e492e722ec72c89198042010245dc025008122e62b280d106060dac1a048a98706018c1e1869319bd21ce18c832317360bbc068830305ed175e31a835a8b77155c09c40418082088c439411d823a0a1c28185bb0b25088e202821d0c122c0410383f90bae1ad421e892f0c2a088c4db86210a1a0c0c23348738082049c52e888a89c7004c0184127824e138a428c4551175138e202801109c5010602084fb01461ede734801f1e39) (q (ReplayFast.packedGroup 6 0x3eaa0d3c47d0202010420485ff001a385c43c881f109a007c78b81a703fe3f520cdc0630082066a26dc9c7161e42fa251c63b091e1d942d08a14891b236c00a4475a17e43ac57c4423802a46047ba43f5905e220c57c43ed803e3c5a1ecc5691aca29dc4178da91b5a220c56f84a306be2be46d743cb8ad2005c7228a77105e39a4441862f15be09a41af87fb15f2201c737417982f23fd21dec0211ce10e962788eb2870b16bc2c4403781f2223c44c8563059e00dc1e582ac863f056c7fa421f80363692100cc1d1f5506060c0806f13710606037888b00de060206ec9bb1b5501be0878103012601bc4808977021e040c049806f12020374100406f80de25dc037810f01260e140e8834902061ad4194831f068a28ac1bb836701a2087c49a43858d6a166406ec329069101be049806f004e00746be873f110101be049805f070a10bc08780dd133a0e941de81bf005201bc4118885103e213423c82371f6e108c545883d0b490ef602f84092146040c35a838309fe070c5508a5f030615d453883a9048a25d21d2c99d117108e61f38238870b043c04983850d6a10240bb8fda870b043c35a82fd01250d9e4fe831f0c91041e14d859909fe27ec19181070c4d060604981811fdd0d865698892833718ec0cd4335881203f48ac43218c5e0f62121c01f1ce1066e0808583077a423c25285d50919043e087888b021e066c7fc809304860c844dc4243821e024c3178fee8337043c445819b021e024c01188491cd5066e0878fe70a0a066c7ee80931ff627d42b48af1105e3fbc85c89c70ec6222a0cdc10f1116024c08784431371043e46b819b131a066c087423987ee0c6c4ee419b8126066c11c890112ed08e60cd83670f76009c19a419b86ce024c0888243033604441218239074a0e140df836100523eb45728fb686c30444121886906c10e1602f811104860e0c0e18a5f030616bc2c485cf070a3f7c7fe84751ffd0e96088824308e611e47f18fe10a0a3f7c3548385037e29445a683f5105a0d7c43389cd05f10e16354859909fe158c44c8325059e21fa1b3c02306ce024c31d8407070a0e947374385920e39c431d8e6d0d52212c1ad835f1cb615b43a043678126211404984431102024c0488443120e00a47dc8fb71ed61d64282856d15a20d7c1f68fb48473008c11c43619fea3fcc23a8fda8123101c03390a30c760e0c69a81c303060eb40488cf28487241c3e481bf048624041b08367065a393c0108f1286cf0d9c4ad8ae50f990d8648387c9037e0e144918b2706c113060108fae892b0ca45b043ed8d52212a1d2c79d1cd90d9e23c847f1cc90d8679184db1e3108e611c8e6e866b3c6c7918f2508ea3c6211cc9b71cc9024e46b8092821b02047df40938126043435e899d1115024e0498a97012604344ce889482af10248ac815707d9069e291833514a61ab424a415d8d4e13d42e04093812625dc04986e30691024e049810d02ba224c0d3802709f63c720d3c881081242742f5802708f23c947028f2308aa459440f884d03fd0576052809308f210bc08684090d6a11741b0899d02ba174c0df8029092211548b2881d10461e9c3e78eb3213e3ec412a81a70ab642fc1af8239068a0d04575868906362b020aec42f08ba11e40ae8409213a10bc22e86b508f20e8c2ad80291f723edc3ac882506be3ed41a0830519e50d86306810c82bb06fc0148fb902ba3eda0ffc3671515069e31586b119d613a43a781ff0b661afa0aec7590ade266a049c1a712e6069c4bb81a7021a10240308093074a427449f87bb130e104c0ae84450ab6009c1b08eff1e463a6c0c883690eb205a48758714888b291458e855e8127160c2af8a450a8e16ec31684c10b06157c52285470d6a018420986cf1606146c222844b0126103228dc58309d213ac2a385330baa1f72260cff30a363fc42c1806113b61bf424180d5089613043bf41a7834e256c371c99d02190e8e20483a309d1069e08681a7133a0d220d3c3a513e204340528061130e0fb406e8773133a23fc45c87590812069c1af802909223dac75987950ab61b8a3cac45f0c5a3ec20d3c409068200a42488f6b1d6606441b481a714011b8e38a90eb217d1ab601e813a87db01842048583038624141d183ec874b0e944a9460d933a263a1d2c3a50219055e204858302ae1e5224ac6ad0a4612521d2c01d081236b46d486a70245055e55581a3074a055c2888482821b043435e810d13de283c445410d821a2634086860d0dc61eee53088808dc7009c23c8f2308ea2b947928eff1e3a1acc3c9838715d61d0c79046bb9c424274737460d804e3c642eccf210d52275a248ce5f213a384a1b0cf1913e238120aec0271e490436086810f93de283c47c410d821e04342ec8894821b043c21789ef141e0d840df8ac50ad61aec40e882302ba0cb405787bb0f9e0bec1af802902d606c409b8eb3028213c4086436193de043c50786e30c1a11e424890b9087215a445c83610f9b27a47db46e388f2280c4cc8491905e00a424842b98a0a0ae21b0c5050dc60ae6269882d105e206c85c82b8821f27bc0878a0f12b5043e0878895141e27ba087c10f0f4a066a087c9ef143e27c4507841300520d247098f6b06c201842068fb9021e1acc2488eb3061e0be44178191140a0d7c3e68b2e821f27c450788ff1236) (ReplayFast.packedGroup 6 0x123203ec0ff14c206cc7f486a910ca0c8c56a831080f308ec03e403f807e01fc03c807104860a564f18259877a00842788b9f08e6006c66b8d5484873ee41d286671cbd01e603f803f00e2065c05f8071004239a431680791cd9065e7d6810d8cae1aa47da40bf8042399201fc07f00e200fc05f842f037e043475a8fa9105211cc00d897c821b10bc52881bf014a1014086811112fe0da441a87d30f32172c75990bf010212442e3410d823204341b4819512ae172a0cacfb7074a0fd208ccec51f723c9407d84f112de115400d8e230d8636c2086c723106a3c4c3cc85ca817f00fc03f8071017e3f14354883f087d02fe038819500e2043408c8295032e0a5407d80bf04b2223412142598ab629442b687650c5a3dd205fc29504b2090c05f848f0846103212cc55b14a209642478061081a149428a844b0722005214ac31f1fc5090e0df85811fc1065e77f89bd1e4502fe2c085ae807f01c403f80bf007e3ea45588fc90ad23ad421780ff0e463f1c53b882f1106065c57c403f817e01c403f803f12fe009410fc3a5052a16f45cf403f817e01c407f807f007e1c8c7898f251d3615a400d861f0d86381453b80e5a1da271a01fc0bf00e201fc01f80e51e263a6c2788b9f08e6006c66b861e832f0d7c0cb40e580e2101403f80bf01ca0a142b4842f01fe087c01b8473173e10e45118670843f0a140cb835f108e16ba0cbc1c300ba297c0c185a1070903961d28b9f08e63ed42b18899006e065c1678325055900fe05f8071080a454c03f8ec51e4a13c407285031112167c18d841d0aae00fc0ac40e59f72134c00d882f1b62280c2398036817f01c403f80e51f7a02fc78a848f003225f2072c07100fe03940cac02502333eb40c9860f0cad039603880e5021b1c8c08640e580fe01c40728fe1017e3c8a072c07101ca043678c815b1e390396038807f01ca02fc75c8fad050a13c410f8759080a00dc239866b10aa20cc4b040bf891e02fa072cfe31f72123c45d80bf81fe03941a1407f80e20654217807f017e29440868fc91cc2110400f8920821b046410c842f037e20d43cc810d0b2a4002086c3af0a1221c473840bf81fe298411d80bf1f9239847e38f1508fa14243dc40bf81fe08ec53080bf1cde007c79140bf81fe08ec05f8509021a20644e1835f061e0bc41058abf22e9043612180bf9c9e3c94143861480ff065403f80bf1f920434220ca611f8e3f143548865061e0ca44e185091e2902fe0388119010210bc0df8a51014a101453088350fa602fc2d68ec3217e1aec4e940bf817e0ebe1b48982823310bc0df808114c204647928f2306d2206208cc8350f320ca4596886505021aa42fb8ffe80ff065403880ff14c211042029153075e01fc80086710ad245345cf890b08e60064286803b1b5d01fe0d980ff14c2142405f85690eb21ee44e184730232450450b807f0b9a269a05fc0bf13b10ebe0d980ff14c23c9479188191e420d7c3548a6310ca0c141918310836710148a980ff11f60ca40e18b4b04110656038819508860ebc7328fe31f7a06fc528828706d215ec0d988470eae3c645198fe0875f02040ca83ae8887065407f823b0b3a03fc1d7c0710476298442d880f0bb108ee1948b2d22ea193455f82f0832b01c40ca808114c206b47f18fbd1fc206fc52883690eb215ec4c18281165a3c620d6ca61081a064c12c848f00c2183c20d88650a920ca41dc852f027a14fc2e681ad089506560428fe31d7203fc5308fe11fbe13c43548865061e0ca478c850914fa1fdc1ee408581fe298402e840522a6064c12c848f0c1e106c28688650a9200ec194852f0afe072404f8085030901c60c08071075e3eac0ca8c2d126624020cac1811f9a065403883af1f563eec6168fcb050a3adc0128f170036247411d8da2875f06040ca8fcb00e23f3475b808109e229847e7862b075e3dbc4b784531fa617bc34f80b6875f18ac3598793070e250418c8d1303bb0eac51d41958302226c038c1811f9a3f5c2128fab00e20ebc7b78c2d19063adc0ca8fbb09e225bc7e7845308aa006c38841958ad20a141b485cb0af612bc4e787f50eba1d6c23b87d1106605a40b58b59032a13bc01281dc875f06047d58eb708863eec7e98fcf0d520eba2e0c30510fe091412e89fa888715a4142801b1b4630b411dca77105e425c85c823b138e10dc12a87b11c2d01c60c084251f5601c4616420185960acc5fe8abf0ded01c621281811f963eac7e68fd71d6e020427882011ede15b45ac882f1fa6425c44186a91f9e172c0388fbb1faa212c11fc35f15f108060c08fcd01023f2c2128fab088606047e5820100e23f3a100c181084a3eac7dd82851d6e3f340408061080e3f5c7ea8759004a3c5c0e18201006e11cc335885510ae20cc3cc8a7712ce08fa100c181084a0802221c091122d10960c08fcd1fae02042218fcb14c23f547e986a90cea21945b78424888706042218e63003e332478b8a0f1b45110e0c08eb71f9a13c40408fd7088629847dd8fd50b823dbc1b4856d07eb0fd45ac45c183023f5c7e6808114c23f543ac84071d6e13c42e08fcf0c5a2b4c33082a3065205f43ba853116de13f45a845c1810217022ffc0171b45041e14d81070c1e0f022e9ccc91b4517066d188fb194d16ce02084fb1f9d16be00d8dae8b4b15bc26d41ff8042))))) (q (q (q (ReplayFast.packedGroup 6 0x4f67f6812f810200ea092c0371ff5043e3d88436820f0a9c58380a9092618cc57d817b156a04ba01cc0390819037622a91868167043c7e6403b807601f624a810700be0a6c5b0862719ce0c8c34581e901a2183c1b582f7074e093201dc07d10c600ec042c0371fcd00ee03e8863006e3f0c7fd8ebf14c202147ee8569007606fc1b488350fa61e6485f85f71c3a0a043618b2d01b900ee2b488631ff210140d991531e3e14243dc801915e211cc6d5890b00761432042c085035901f6059807d054e2c1c1948d3082331f8c419841515ed02563cd8dc880f3025403c84aa821b038c007870e817f038c007804a8167043c5838329054e0d8204ac17d00f207aa03ec4251fa101e6191831900e30bbc4df406f8ef2188a01cc06109260a9c01c84468093244406840478c0610ac075864100a500fe1748622807b0c2c3654039819200e41034037806e197401e806f0b6500de01e80410cba01bc01b8e6303fe00fc01e80410cba01bc01b8e631fae3adc0818409008e3dbc0e880491f9615bc2ff886d109e29844118e171faa1f3c0c885930162059a024c6b50206010442581e506ce0fb2023c03f007a010432e806f006e398c7eb8eb70d6a040c0cd838300c616647e582b515422674191832b08fa2c5c78b87751faa1d640d389a30286368a01fc03d0082197403780371cc607fc01f803d0082197403780371cc63eec7eb8eb7020629847ea811d1f9627c470b80471ede0da44e88191118e1fd405987d102c9011e35a81030082267428d403f807a00dc020865d00de174a01bc03d0cba01bc01b86b5008210240bb8fce806f00f4020865d00de3f5c75b810308123eec01b8f6f06d200fc7d585cb0fea1f44038909d1c2e42fc012855b0ade3c5c2af8fcb0a22147403086171f9d00fe01e80410cba01bc7eb8fbb006e3dbc1b48eb7020610242f58fd5007e427470b84750ab615bc2af8a451f96151c030899d127e14ca01bc65d00de00f40208fbb1fae040c20480471f560a1402480251e2e05fc7ea8071012a00dc70b847308aa0b3a038c65d007a01040378c1c809300f4020865d00de3eac0818fcb02ae245a023c65d00de00f401f804115a61984151829306320bbc0688341060a3f4a01fc03d008219740378da3133a329a01ec03d007e197403884051fd2190c7f2403d8cba01c401f83e10cba01c4023803d052a1974024803d008e02fa024c03f0c7600f432e804700e210140be80211cd900f632e804700e200f421782430102182432e803d00f2011c038842f037e2b1c5af880f12962cb41948209009229ba01fc07d0cba00fc3598071080a43e47f2407d80fa1974038803f0232008449b8e6880fb19740388405007e1acc08c90f91566043432e80710b4e140c66b8473007e1acc20290f900fa049448e843910463af441884d082331974038803f00fa04343598609080a0462086c65d00e200fc086893715450496359840521f23f6a086c10d0cba00fc03886b3080a086408cd0f91f6104360868ac70cba00fc0388405121a1efc3db410d8cba01c401f810d126e3ec2086c65d00e200fc04086b3080a43e44868bbb06222af4060c3051fe101f632e8071007e18dc86b403d808e01e401f807100fe00f430d807d144a18ec069885b0181034e20290d0818318ec03383b508e606ac140856d0182034c040812481a718ec2028015003e39a40be832081833a6c7918a8b15c229da03ec0670c763aa47b58eff03560ed404084f1050211cc5308f7b14fa2b84545403d821a03ec09280670c7606ac1da832914de122c104803d01f606ac1948a6f22e62244410404780f200fc03884a3037e011c03f807d0182101406986af0989034e0de86430909030602f84052146006c3fe83d9002901f60fe80250231011e03c8071007e128c0df8a5100fe01f40608047043e3c4a023c05f053604f43138b6116be339c19180d10f1e0dac2648047116a2b5a060c1791f7101f639184951f7206541af807c80f300fc038840500f207f40af80c100fe034c357872302ee1eda069c3bd0ad2096406940c1870603fc69a82010181057e01f807903fa018c1c180ff00e210148a987f3107201fc0af8197002a08ec7f881bb037908ee1c180ff0c5e1c641e041bd9e3a0b947f94197870603fc56f8ff1032e1aa453183050b322a841228337038e25d20cbc38301fe1abc88e859915420c9c2e0415f9ffe190c7fa407f880a01fa069ce4505123b0a03cc03f070601c403c8fb9032e01f61d285691f62453456f882f0dd2384a03cc0ff080a041c53080790fda186c03e807f09ba005440783cb1af901fe7ef86431fb501f603c80ff035618ec5248d35037a0a3425081d90dee0eb44e5407980c60e0c07f8329165a082414c87f8807f01c401f8fed1f7e01f47b980791f5e0a142e587830fde21341a18feb0b7a2a2a03cc03f1f7e01f4038807f1cce01e400f87a080ff3fb47b983691d7601fc7ec8a5109b6386402a823b1fd6057c5308f1b01a626a211dca511fb23fb47b983691356211c239828122821f9c105407f82b63f9203ec03f01fe01f473384c100f301e4733407d807e3fb4038840522a601f47d7807f1fb208ec0078e1908aa0c7c7f583438e462ae218fcfbf1f5e0a142de82cf91b22a2a11dc07d0f063eba03fc071080a454c2478cd7091e) (ReplayFast.packedGroup 6 0x3444ea89c51472099456e439d84b608a451c40a3835220240d480a3005206a41f681030d6a010420490e5087237f4772894f060e00041a0869306be0ddc1d18ee103ca0e721d1c0411dd23b8c2b78851104622140128af91d420e8c773443988121ad487280410872110426a84b7108a0d7c2ad801b1bba375c23a8dda888301041a48439003601046ee8dd9027304e42d2443987da010400d8d44814724a4051439d9472096c132846303c5028e08186b50082210440486c506060bfc0688377068a212c19283270146272420c41a9873a06a44948041005241121cec1a9125201041ce80291f310e760d4892900220fb4081804100523b94720839d20e610e482f8a1314c910e608189290082004477283ed1c820e74839845512520fb40208e411dca10240858b8104aa1eac837439d86d2169482f840d14c90ade0688283044d06a602081a9094d06261148a3904da1ed40c480c8835306a4014801b07da040c02084091a8a37646b5894f16520c1c1ce83411ba20d7c26d855b0abe2e040208c7b128637520d4c1a9008210e20d4c0410052448c02080290e4a110c012828507da07f400d865d020601046a28dd91ad636040c88307035211041a08ddb0ee60adc3ac89e68887006c35a80410812375c1cd8dd48883148c237443980521e2221bc04122cd10a602b801307061a4c58f859915260dc41e680d0884b0f1c20743ed87da200c009894f084701041b0441d883201044e480a288332914325823a882b010457e440f81a209ac11343f580aa428a1f6c4090082040c1f643f386f20be21f6d08505190f8e008822f12be042a1f0c4f112dd0f7e02e80c503861c3a0a0c2551d1639247478cd309e242ec0a087bd0fe90ed6752888f1d610b2602d848f0a7e03241e982c884b3000402084990bf2107c1da809f1885036e35186fd07be17ec30182590a9211c406d86ed08950f7e4d681f10ed10e760008003073903962b480e522990f6622a83c2879700946c643c389e20ef62a9806c876b070c20285f9093226121d7c1130ae50e8e29186a701b613aa1c2c62d00ca0e1422843919dfa1b9c77743858afe12ca1becca3197e2bd21b8c25b03ee0b34126426180c609841b885c286cf0994085428980be091414440f180be033406284bf01e10d8601490688513094c144824e869300a439e432b84ea0cac684434386d215bc4f2432b8c521a5454642f38ed60bca0dac9ed122606d218fc02110150c46010801b1ac10c2e13581f685fb020479e42f38eaa1cd2178c01b1ba90bbe15481cb01890bae3b386ab0c6234442b381fa85d300947b142e58042006c6af42a58506253214ec02915490a6e02f9120851b0084146429585ea2a5417b428d805229ca144c25b06fa0342140c04109450966301891e849703e41d140db8d46036a121c0411301024607c809084770104222421f80aa2012105c74d0831082631585ee840303fc45441ff80822c0a0abc0f902ad07ae351845883d3003c24041d182061e120decfaf007700ec079417d881205f20ddc0f3037606f41a48e62837b10140dd80371cd639a419f8e6c837703cc01080231f5600dc7d984051f6a0cfc7d84195881e45320bec6b5073505e631985ba81e703cc0bc8e670082398c0c086b508122a42079c17902fa03cc0118fcd02ef10140bb8fe482fb008c020813d827a1ad4020840907363f3a0bdcf1b00823c5a0bcc21902fa06547278179004e03cc5fc8e6282f305f40ca8e4f004e05f473880f3032a393c737865d153e05e4732817b1cc10656040832910ca1aa473641798cba2a7c7328e630a121ee48c3817908e6114c3fa88371cd105f6011817d01e6065400f81bb0fc20ca407f82a515e627747e980ff0652219430782a515e6338c2e28d0101a20db417880171b520e9c1d583e30b6d06ee26681ba832b007c0de87e1010206520dec4cd003e06ee330832910b63c5a0bec02301e6016c319840702fa3f4a0bbc33f1fd103ce07980371cd503ce0c0813d01e605da0cac329032905de01b81768367060409e41a7948e157a0bdc509034e06fc5aa8b5308e611541ef817b1bf106b635482fc835718ec1e083c303b220320d3c29d0c6a0f02098c6a9032d03ce0798130833700746b04197880e1e2a0cac20b14de22440ac85f30a9a204a0bdc05907e505e62b487e31066251421c4177802e36aa099c29d0bda29d4125865f04a504b6040906681e7010428c85a7044a1984214885b026604b4029862313e203ca0b3c62b08fa0a1c3448255189605143f78453109a19a42f7416584aa279205ec62b0179050e01b8ebe820f3d1400c8dd08073041c01c403b8076050c49b814310c6057e01b8fee8287059c0a1803b02ca057a0a1c1431fc9059e0a180b282cb002c5c0415f921a18c45a38b0714c22eec3ff86950d7218143a483a70ca9050e01d815f0286002c01b8b811fa1050e0a18fd282bf060401d86b30c62346c48682f3168e057c0b28531030217a427e8f210a0e23bc5c041658c6202dc3a186970b45057e48680271e39050e3ff80b6827b00dc7e840bd8e9202f2097c50510c21b7201dc12f007612c4042403b825e00ec4318084807704bc7df803b0286041c58382eb065604f20a1c12f016504f601d80fb0a6203fc09781bf027a0da40b18fcd0f4229447f5850b1619)) (q (ReplayFast.packedGroup 6 0x101c0fe84f120ae38ec3eb80211f223a1c21c848f025a09f20a0c0d700ca414206dc0a301ae036c0a08029024e41120a0c0290c5a26540c9904481b7415406bc0d70026036c3548307121e00c485b81fb01f609c40f181d1047a036c06b8013006203ec09a916f01b7028c06b80130d1e101c0108e9707ea0ba206bc0d70146050435480db03c206d4008801b123235c20f0c0a301b6050435480d703c206d4008801b123237ca0f0c0d70146036c0a083070d52101c0da80030022298c1af84f10036009448c8d871a960b943eb848f1b3604b60f0841a81b7036c0968011066104b606d814100ca00c4014812c81b7050418380d7014601940da800100060044531835f0262036c014801b051a04d46eb8ddb050a24ec4238dd51b2a156c31681c3089d036e0018b29060e298c1e28011000207ac2bb80da836b02040184141863e049c18f80d7014606d4121801100ca2104117810b05f600a40108140848700441a141b5863e00440518407108208bc0d3878b041a06d412183e2863f028c18f80210036358400d815b1be10d0e040840c866300a4392431f8052290a167c6330152111c24982970b56296434142598c6602a42238493055216ac34387710b19090e34d82290d6d08f6397861d048507462fd85510ea634b206bc1f10d52028c03280d703a2246483e41d181ae0194014906681af074409381f1060e028c0e8805b00ca08f40018a6306be104c00d8025063e37a46c280d7050a211c2ad8de70c5a1d9211ec065006203ec00d8a2c83a30ed40f8417f80ca0fb2051c065014605fc824904f1db6020427881d10d520c1c0188b2914c6004c1e2835f1c721f5c44b904b084600c40088dc700323cea0e8c0a3209a05fe051817f03a202040188011047a006c6b4423d82fe074404080310022028c11e801b1b9d08f6278808116520c1c53183c506be00c400986a900ca15a4504914d0e6e20bc69686c7138a42e41d789c71c760a0c32d86191471074605180650052410400d81271b9105fe0bf80a30e56200c82a417f80ca028c0f8878720b215a48a6882f2172271c71e40a380ca0e440bf80a31dd6020401880111139028e1c8817f0146004c018808103a1028e1c8817f060e1aa411e808109e200c45948a6300220d7c1e282cf14720d34051801b1bca1f5c12c40a38022028a167c39102fe0204594830714c60f1401880110036240c11c82831bc109661d18896847b01940e880110036377a0e8c83b006105fe1c8830702fe0744040803114c6004c008835f004200a400d8025066234fc6b189391af21c8c22a80dd0ad235dc03685031046107c4428af91ae507460328ef303a2243c77841d180ca37fc22a81d10022006c6b741d1860e00c40fd81d104aa0d0a0bfc391060e1aa412c808100622ca4531801300220d7c1e2801b02fe28e41a6823d1a9e11541f083a31b3908f627883c31412114c49887370bc6196a0bfc01b01022ca41838a63078a0d7c018801109e2095411e87f5106645340bf8df304720a0a12cc39100ca0964009890f006203ec2d84259872210cc21b800316520c1c53183c506be004400084130d52019400d8025063e35246f78d8508aa169411c872301ae366412c84391bd2034414282cf08e6062221bc065006203ec01287911ebe1e7c1b485a488670e441dac065076a00441f6c02922b90ed6032803101f600a451b439187220fb40f880130102258c010801b024e35821c8c39107da049c43d439187da07c42198e031dfa0e444138799080a037400d80210a0635d40128e4d0022107c1da85cb1df510ce219801b024e37da219c3d90036049c6a643ed83e20fb42198969005241cc1e184530042006c8348e91095237621f6c1f107da10ce014905e87db25a41f6802920e50fb61ec80291c8107c60f88065024e006c6f543cb85fe2caa0f8c065005241920d3c2ff045a07e20cfc569229a43b4219417f80360f2a09ac02922cd035e6e987231bd9028e00d8d4680cb1ad408183ed014610e406b8065070613fc03182010b322a841838a0d01a2096c1b889fb03e209141688ab70c7e048431140d782061ad41c391710b0a44444ff8b3701ad019635a80a308720fb4081802902fe16ec2c180650c5a291449f8b37030a04d402080251e9105fe01480a302061ad4020819f02fe069c4a78929060e37141a08379084f006479c842384720a0c125c3a31471069e0208029033e41140bfc0a302fe0c1c1a08379129e000449486b508720fb40818041034e08e414180d114720b34375828c834f24a421b417f8d6a028c21c83ed008210240d3817f20e6417c838839b20de0a1408e8759084e3a420d3c04102ad067e0cf89290845067e35a81030052028c21c8add033e34b40d3419f8052010405183ed02061ad40cf824b00423a32125c24b0386137c561419f8d6a028c21c83ed166e040c56e81fd0846253c59483070002067c37c827c834f01048344157804a3d3206bc05d01ad04d62c18a450abe16ec319806502061ad40208157026a2ca40d3864510ba12942254427849633cc2ad842684fb1ae419b81f507ee09f221cc30322490e8e0f88229224a03420d4c325027d048e2048122814701040d480a300520e8c2df83071f310e8e0148041014606a408186b51f32253c594830700020d043498377073a) (q (ReplayFast.packedGroup 6 0x57e01981bb02f6124c0148fca82973ef4203815e81d304f4266803303761abc087842f01d201540bb85d70522289c15083b7037e099c13490e106be0ddc52780d1063a1bfc37886ef0a061d5c5688ff481d310bc01981bb0d5e05dc2eb8635144e0a8402f83b7037e05841d0835f02f611cc33288230f9e052c0d88215018a03a413f823301a105ee29e82db0d0505de019816980523eea09ec03303761abc087813d02d205dc7df8fd90bae18d415087a5014f0734249871d014d05a609e816882ef00cc357840905ba057a0b4c03303761abc0b48fbf1fb2175c150805f0f4a07343af859704b21e3a0b4c03303761abc204817d02be175c51382a100be0edc0b083a104fe0b3c16a845d0f1d057e3c58fbc827b10bc019802902f611747e6409981c6003c02a856f06d20262087c10f006606ec09e805b091e05a48c0815e82d300cc0b481bb010210342478cd7002905a6019805b0082021209ec0330376043c202813d02d202040c7909d006e05da0c7c033031e101401b81431c3a3f741ec8125230a3fba0c7c033006e3fda0bbc01b1b5505a609e80330376043c202841f093202040bb909d02d20cfc0198aa282d33fc45c0816882ef00cc20281771fbe0cfc7ed4177806606ec20f8503080a05dc19f8e1b170203747fa417797f206ec20f8499080a3fc40b4c2bf0d2a18a43b0413d8066043c0208085021e00cc0208176821f00cc014813d1f9a043c2038fd30d520802087c0331f9605a404081bb1fa608a40c7812d04723f3c04b827709da0a2c229896f1ede043c0d9422980663f2c7e981690376385c22a818f1f9e025c276896f090e3dba0c7c033122d05a601980251e2e3f5c7e981691c2e006c6d18fcf010208e435481bb01c601547eb8081046e06cc75b822907860c943d1416980660f6475b413d805200cc09e410f8766121a04cc099031e05a42f387cf04aa208c087422984520be211ec033037d07a60b181e9034e1622114ca2b048208a40a6823c84830aa41e4423d8716034414b8bd282b305644c585170de108a640a86070715089e030844d0ae2185a075c0d501d6097a10ac01b042905ee0198029004a05ea10ac0330052368a100c0330401084e31685ba84031e2c0d941898022028c0c440f183860eb407887770512090406b41f395ea084c2b8848283e3099406b862f0b52017c127828f048a284436a819d148219541d786190d99078e1e6867883a318c40e841e184d6089c15641d18e8609d41b241ab8d8a2c7c13183eb0a41069e02b80e3093625720c4c28310be0ada06bc30901ad05fe35390e4814708ac84440a18022210a032c0550ef900ce03280330142028c003c30702fe23f40008007006105fe35983070e861b1c04b890f12ca0cf41bd83af05161c1414140a3814605fc0f880330142055c0088081081a24dc14e417f80660284014801b126e37620a0c0fb028105ae014904082af0f2c07d812d17960ada051c0330142028c49b83cb02160a0c096802902ad028e05080a31a120bfc1818013006624dc152812d0269028e01980a1126e05ac051802900360d243908d450dbe3652051c0a1006624dc051416b8066028449b817e82830bfc49e40a181421e9401940a1806619b40a080a1060e210400d8dca8283028482a40db80260c2a050c0a1060e210400d8de100660284183884103a2036c590840500361acc1728081210a00c45948a63179600041af837b0e3e27140688229031228e4239825512622a9a050c0a1003637c207acb8101ea00140a0816b034e06ac08541d183e20c1c42080650036379a0dac22903ee0b5c03740f58d662e04002800b034e2f2c0da80f501a106d611488110d36244c31141ab85d60dec08f826b0f8a045a0b5c6b3170218c43b38009000a002c0a08d11034e2f2c1bd82df01a2115c37782290d36152c311913d0cfd052e2b5816a81eb0dec07a4141800a002c10a412d86f60c9443b40f58c620bca06dc02905e1028e014828d090e459a019c033060e1aa4051839d01b609942a0862f14724464531822d1431036e01983071082028c35480db000603ec85b81fb03c61c0c11e813481b70e7418386a91652298c1bb836b01a2271438281db029500ce051803306ce0c44051803304ca16a43e082ff01af08b40fa40bb87062e3a019c0330143049c1b0403380660b92048c0670d2618ec1008d350782096c1e980d1125a1bdc18d8b770afe06aa019c0a30066024414083608123028c01980a700ce1a4c31d808b0402265c69a809107820a240e3825b125a0df437b873906a21882019c2e50066028c045806520f641dc7218ef508ca3e8a019c0a301160e0c02f869319e6080401980d701b6091406180bb063a143409a408b80b21a4c131801307b6143c58f808b0c1e10a437d82d901a20ddc549829f079a028407a82f90bfa1f5206dc3830002166437b860f03e6094206bc38313f60f04307853880670e0c031820106e21a4c01986130fd900ce1c18599154200ca051c0db22de036c18386a901ae028c032812d1a1218b40148141010200c45948a6306be0f1448c8e371b8a3b6482384f10fae109c7c64141887e4102096c0d70146019409680130e5203ec17e8081134104b606d830701ae019401481412086144c76e80db01022ca41838a63078a0d7c35480d70146) (ReplayFast.packedGroup 6 0x16240d18182825b01940058bcb025a103a084c61100ca0f6c204823312121092058c129117a02c446440d987a2036409f814f10e903661eb83d1026d026e2028009080e003c24f85fd097e12e41ff809a81871024202853104f2229446a82bd01b20eec20087ae806b1014004840707a600d406185dd0212075c24f412f880a101c15a80e30e76002400780c50bba127430184b9097628d45e98256821b10241198009001e038c85280c707a60ab43378563021904a6094901308fa4062094c47f08f6409208fc409143613f447840ed803e09fa06fc1811f55029e204800b080a0024063813f0baa14aa04ec4090c26101400480e3129203140a886d908d501962048233080a002404e80df01da019408f81bb01c605443c783370252029c0718151081208cc00482ad07e20b2c0ec41298016184c3088a1103320bda08fc0ed013a06ec309800b05f228ac17a8009034e1a2c1f480bf129227840ec406581be01940d0820080cb0fdc005861305ea0bdc03281ba81db0274005861301da04ec18d81a105e903b600586130012184407682f905ee0c9408f885904a103b604e80ed023f037c087840502d103b6004800f06ee0dac06880ed04ba1bea06fc1bb025e0274004800f034e0fa406f811f017e19bc094411f81c60024007816081bf07a409781a7013a002c30982f504620fdc1f880e3014a101c2048233080a0024015896d03b2047c16b90a5018a177425d830d093a197440886c1074a037a0f4c40903790766071800f0df504a60718009025225220d3c00b0c26069c17a806580ca0d3c1a680be80cb0f1400787d901a20e8403241a781c600241cf81a10cf60f2406841a186aa0d4c05f412f881204bc0de416d875201920a8c00902a104be2048233025e26bc20288d0825f101c04e81bf02da184c00582f9061e10241198405015e3eac7db818115ca04bc23987570ca23ec20b6c407081208cc7d64151879a0f3c06240eb8812101420382b50d22232204ec1bb01d60fdc04e80e3001e08c41ef40eb813a002407180c5038e002c309800f01d60bdc55080d103420e9c03240eb813a002407180c5038e42942ee8bd30c2618441ad8409080a101c007838706da05b4068821f00ca12e413d849d07fa193c34081510732158418e87010a5a1bc204ec6130c220d6c204823300160024203800f050a0a5c1fb83ef15420aac1568387034e07a404e827b01d6087c0c283fd0c9e070c0ec81510cfe02fc3a881ed069a2ce2075c613050a1024119861106b60fdc15582ad034e2a8400481a301d502763098285081208cc308835b07ee0aac15681a701c62a84004800f013a446c2dc80eb82da03ac0a880bf068e299a14bc613050a18441ad84090466003c14b82ab01a20db40d087df00c90a5e0dd8405052e06ca15ccec7200a400c80582b9201d0a161e682848337007c012827e800703cc0018219033506d60da806f05a230a2160c92f06462a1c068428d8436295a10cc307043a0b8484981f509c60e5c531400381e60fe410c80f300062ca410e8a6884ff391c1668e7504fe39dc27882c11d024534419828d1cf90b0610c82cd1cea09fc73b84f1059e39741fd8833051b0b0414642cf84fe39dc2788e79070e0864160907f099e0a32166ce7904320b346ab86a91232453a166c27f1cee020410c878d03750ae627882b8857f07ac15f42c184fe39dc04081eb1cf206ec15fcb29064e15da146c6a910de09fc73b80811cfe0a3473985051cf206ec0188b29000a0c3c1cd80070dba39ec3ac8e80851b39fc202828d1cf60cfc73c428d8d520a3473a827f1cee221c0408e79037624dc1838e8105ee1d642b48652851b246473c422384460a34100827e851b0b9c07942238446086213ec0d1138a2772111c27d0082088c146827e84470104079892f0446087415bc06f05662aa409087448567303c5058706844703cc08182b304462ca2159c2b104fe010408780291d050ac621e80f284830ca45944069925e086c120806884330acc0cdc19b1d2203cc10c8e97056e2c0410e9093079a0e3c51782b10d3e188210cc19b1d22010410c8e948337066c159c2b31cf9066e079839303350ade079829f1d2d0ace0198e6c853f08742b282650c5e0b045808291886207d2144c37b06de085a142c0ff07e509fe73e8041039a355c13ec929037509d61c980f284e300e40794269878e0b341594267933a00ea131c5590b1a17448bd41cd803a073212fc695041105361aa835903f103e607c8606805f00bc4958a7e8267019c099413b87ce03ec18d814d02762c6c09b41e58022162a029c6b503ca040c0908ad900a5096618d897a84a7017c3e0825314220bda03ec03b00fa03ca122c0371f65090e1b9899e82bb1ac40ae864509d1057635884e919d6192c23640df91e6037c45140fd81fa0572120c70f19a621f440b4233872600ea03ec10300f908a600983f881930174064421580763ea2100c0330375073600b8e7283630a841db8727092602a40e687da831f36ec00c8f2e81d3008c074416187e20b4c37d410d87ee0b34086415f803a359a0a5d01b012e407a09ec01d1b7503a600f8f28814f1abc0878033037604f426680e90296175c31a8a270542017c1db83a121c20d7c0af829106ee034418e86ff0de21bbc2818757014e13347f18a5115a1)))) (q (q (ReplayFast.packedGroup 6 0x49c6d9815b008501361cd90168097014c0268fb5009640e481a807708aa01ca03bc053207a01d4817804d07863b4a029c04b2072014c5fc901a80a7014c7da804b2072009c00e80f51e66055c6df404d809640e4046805b203601d481780811f6a01dc6df8011081a013203bc04b2072023402d809a80eb012c81c817d206901ce1958e30809f04042be81c90da1012e7da804f20360134047804b011a01840398f3314f60274817407380ea013e047804b011a135c13f81270115012e81a804b1b7e007480d8937011d012e04c90350096114c22a84a91c61012e81a8127203611e4008808f086a207c40e881b0f4e42a4117810b100609547188077019e012c0278557084210ac61a84110a0613b40398a1a8133010c6df80991c62200c81a4099808636fc13f8053201a11544da8144811f028c81780412036023c13f8099011a029c19a90b4814f028c8178041014e406a04cc0a3205e010480d8099014f00448714099814640bc047827f207a3b4c029900d0082406c00e8dbf21f63e241b480990b4a38c2051c08f04fe40f426680a3011a3b4c50d808107b22e7c71884790026258c80d40a3811e09fc04ec081081a00446df90350c5a064c04d408f802e36fc01181272035002e005884e8117005c6df40539f6a022c7188053011e36fa029c053011a115404e8f890f9240f4051902f14360ef204ec455013a028e020809a813b3b4c1f0902e811f0d9c81a408b80b2004c1ed808b0d26184485181ab01da3cca03ac0272035014e0298075205d014e029903480eb40d4266808f120e40f431d8075017609947da408f810240ba03ac0751b7e1c24047809b803a406a047c281008501d60f28fb480a70c8471880670c7601042dd845f09aa406c7698f890af2014c12a8023003a009c51e827f1b7e3ccc0cc8259044d014e04780670c76010480d819108be156c85f87cb004600743d3827f1b7e427c03a8453019e014c0f9408f86be1352046cfad008b409c046902101021e345429013008a3b2a046c0412026409c4948a8480f7002c577406580f61c3426f85b503090116020902109e202048139023126e3eb4354803109c60c1c5948a632052049c71483c506be36dc00c87d71e56225c11c8283074607d2021c01704fd00d6005909c801f003c006800b801e00ac30884090466019401983db00160f9c19c822b029a2cc40518b2b017e13f450d83571462232c45688c511ea0aec2a2820f0fd61f1c0cd8148801701940198409046610143088407006a011404d853104f2027413f800b072a0f4c02182b50bba029a021c4050c22101c47386870251002e0328033081208cc04e827f080a00d404d82790a6201144d8800f117e002c47380b5015a233445283cd11aa045445787a90086237c0fc81f7219a023c477840b11c5002e032809d080a101c007800b093e32bc077808c80171014203809d124e102401a809b0a6208cc032803304f222fc02289b10016184c00486110b9e176c47b811f078a235408a8155115d02762028035081208cc0328033013609e429880450016184c0048611080e027415483d507a60f1c08680ab0b9e047c47b40ab880a00d4204823300ca00cc04d82790a6226c4071804502a2235404e83d3117e045445782a9021a101c43e849c813b038c0228151014a101401a840904660194019809b04f214c4035802b214a2334061865d025d026e02280350012026c07180ab018a071c04e40ab8136038c022815100ca184c202840705520f5408686f3045e1cec08d896c814f074c24f409b80ca00cc2048233006a066c4d8404d804609fa022c13b00c900d6032813b006a184403283db006610241198405080e00ac1d880a704fe01140e281cf07a60f3c1eb804d01361a1c09480eb119223b446988e705721b5c143903a809b09fc0888409080a18442038cb30256180434385370a9604a447588ed11a622ac36980e0808b00d4204800b080a0364055804d00ca00cc2048233006a029c13f86110016184c2028407001e02c409f85c9026e0cec0fb80450a56023c2f884f901b60424343812911ba238420588e481b7002c30982f88163101c13f83e5080a184424b8687016102ae01a80a7001632cc0d4404d80ca00cc2048233006a029c13f800b0c2610140048611080e013409f83cd07a20f1406d82b50d0212f424f85cf023e233c46080ab114d036e2028611080e1a1c096404d806a003c06d814f0a92013206dccb300ca00cc204823304fe002c30984050012184420388750a56173406d811f02120efc096c1291192228405588bc823f1cd40c6894681b723a446080ad114d029e00580e30396054409f80a70a9a04da01ac00901b6038c01a82ef00ca003c135840f02da07ea01ac0db021a04bc203840501b6043439d80e30c2201941ed84090466002c0078035023e054409f811b045e25b208fc61100ca0f6c204823303c10436308806507b6043206dc405080e047c15a84090466184403283db055e00cc13f812911921b3c088802b045e036c46183330576084446983170fc9047e032811f025a04ee11780da825b184c2028611080e0ccc3b786990de5047e096806500661024119861107b6002c3098009080e2424084840f07aa0f4c0f183330de6149c09d818d128e1bf408f413b8812002c004840702c6) (ReplayFast.packedGroup 6 0x19c04680bb02560c1c7c28e2b025203ac766800f06be169202bc62f0d5204bc1f383f707de015c180811502660d7c1a887370d9213b4389400d801a019404881ba801b019402d805900ce003403a827f009607c4815400d880a003203ac017024e36e2032cec90096016480a8067011a405c05e8e2708aa018e03283e11f01016602c804100c609fc06b8fab06ce150a031c0d702160164266806306be16a405640638082016400788b100ea1334033808d00c602b203ac059099a01d405640d78082016480b4075944e01640208265202d016602c840900e9016602080df00b2012c35380bb860e13fa02cc04b027e016402084090046449c06b827e80b31024033808d0046007409d827f001e035c05d81391acd003602c8013001904fe02080de8277008c085827e817700740708d4280cf019c05d40ab803a405a012c025015504de0128294826b00941204133804a09f2097c02504a504b601282be825700942714129804a295208fc025082901e60128078823700945614071804a01c208bc025137d045601289dc822300940f5410d804a21ca085c025120104260128676816f009405b4103804a116a080c02510c903fe0128a2a81f700940f340f5804a077a078c0250c0903be012850081db009459440eb804a298a018c025006103a60128b1681c700944f940e1804a421206ec02512c5036e012840c81b3009431f40d7804a304a01ac0250069034e01284e6801b009400640cf804a0be2061c0250d4e13d4364854b09cd019e033807c817706b40254069851a01a2050c21d036902760ac8152813308b41d1408380c20b22039c53b070901ae209809880430084074404580660112005c0250015015e0128a9c8057009401a8274801f00940258fb9001e1e346e1400f9f72007480f800f00e638d2007c02b12aa0274046845500d6007480f8041206600ac02580191e6e171400785291f16015c04184731dae140c21a80a1188d027681b802b003a407c0ad89548117009402e9120801f003c71a845507c23b5a007c025001e407c20287fd12aa42147dc400f8046003c02a827e80e70094009812712c62552007c025003a003c6e1405b80b6022c06180bb004a1014842809d1bf613c40678453138229042d4873706be28240398e34819f13c41f08e0f06c638d42b4819f09ca112204ec08700be115406787e9049e0d7c147809d01a6090c06b804a81a700942178405210a010402581f1206d0276202856900da208c0258831110a1e7453b809c819f115431c862f1d9e13c41de90368187024402d408b80b6022c04840bb8fe60232048c0870489022e13280910fe602340258025053607bc1328405210a304c76784f1010e10140dc90fd011502460128405210a304c30787f3011a012c3ce86a5011613c4767408b938225bc7c390371442015a02dc1bb00b61014048808b087d0246354804a811700943078249048e05c202dc1bb04fe022c00b80bb011a009451e805b058e09a41af84b51a86010448380911472370c6c88d6714361f5a05dc1271a8636ec6b384550c5e13c405d896f1b21022e01281bb080a01644c8407582fe01d2040cfcd00664052012c081004a030c07d81031e5a00cc3d040258102030c08180250066022a012c0c3004a02040818fae8187040c170803a817f0e7c50e40a189e240ca033c56500ce18ec14f821d02660df40508b0105220b1a050c21d0c42305460f82ec80c700cc80c901d038200cc71385410c5e3b2405f8f8100c602846da801920363ca407881cc817f15bc23a40b5816a406a05ec08100b205d456f800f1b6a073400c819904723ca205ac90f1f5502c663b8147148902b60de809f80823eaa04bc41301bd01ee8c2804a80af0104202850d013e106c8a084c91249002631580ad12821e4c1a587c90b0e1acc1c380b10012077439683d100ae01ec1d3811705ae0c3410483af012d01ee32c865509862b2a02bc7930c560e1c3598941069602c40ee872d07a202b401d80b5066e0b8c03d89410f260d2c13b80570d6618ac1d98a890dc219cc18640b592821e4c1a5827701621acc31580d3016a1d9c54480bd061902d60d980b18c561acc2018965015f00cc02540098c5625043c9834b0d660e1c07f907f0e6a1ccc38d87470e920c3400487c300260a92004c38701fe062c0c3800900ba177c1ca8b81015e1dea056c6b3070e03fc18a858502ba1cca032c45500c902ae06b86a906f2092c0184065a03613c41de806504fe3eac040901f0156018c130868d06c615741c4877704b60f4c00b80d1113e36d2055d01f00ca09fc7d584cd200602ac80f842f202e34240b3814b075e097c80c40aba006405c0b3862b0e8640641b281d12206147a032cfab085e01940558f2880cb02b480b805d010213340e183c300ca052a055c08d01563e0400c8db51f5602b680b804b010200d4713845500ba0f0c80f814b03120f940e38381166e060a055c08107c211540cd80191c4e00d46da4099826a0262053c0191c11028e046810f207d02767688af91da9026e01182228133009c61d408b93d63ebc0938027202901de07d823880e70a2c025405388aa427c3d688508087133410a8053024e36cc00c8f27008602347638127080a171480480730a064504041847310523dfa039c0dd009646148084053a012)) (q (ReplayFast.packedGroup 6 0xc8c18c830301a217ac18380a0807f17f42fa858f0475005600a83450bc226240108097007e00cc022403f809600542f08047060e060200ac0150302011a00ac015015e00cc4948047004204f2015c3931552014421640158042025c020899d0bd60c8c18c805301e61ffc068804f068203c406280650f2e00ac10580c30c7a036c0308483002a031c57d80e7040610b401f40658bd60c64029805b80423fc2027c323063217ac02980f30ffe034401080c0808f011c4c9804e808f013c2f5804680a308741378aa8808f013c010831900a603cc02d8ff100570894569802b06460c643ff80d1133a1ad401080970f2e21fc10580b701d2011c061863d00a224fc06a405b809e0c8c18c805301e61ffc068899d0042025c02d879700f221fc10580b70172030c31e80db00c2120c00a80c701ce0224435844a80b7013c18c832300a603cc3ff899d00b5015606580cd00aa2b5a02dc2b30d6a008402d823500ca019c40040658082048421684bb099217d406489f880b701bc032862480a700840208393043a086415b404f8082013c01981b2809f00840209016808b043c7e04021808a013c010843b14d60602010c04f011e013402d810f048a0084047804f008a1ad4494803101da0c1c0958a3900020d0403b806b01360f1404b804f009a155435a84fb00a6182c1c583b9017e45e42af4077809e0c1c0108a3913aa1ad409681368043013c02286b509f6025c04c803101da09cc29c83c505060e2c03b80208133013c047804d00b6043c122404f80b6043c02785eb0095024e05d80ee809f01140be808f012626740c0821d009e0414055409380b6043c025408f8d6a048a02dc17d011e016c02280970132024c494804a81330e4c0c0408f82fa016c04b808f1b660074022408f808a06042f586b5008224bc53582b30eda2aa409080d880b700a4022c0450066010404b8049821e3eea022c045009222cc020817d03650126022805b011e10bc02480990d6a17942f58041009e01340d940998d6a17942f5809880b70114024808f085e17ac4ce805b013329ac027405b808a2674024808f085e17ac07987ff13260c8c43f804f89f61072024c0490632264a024c6b5011e10bc05580f3009217ac02d83f1224a0c1407f81a506da0e9c1d582b3009e026405882030c4a01bc0908312816303242658ad301ed0266217804102fa127434e809880b71ad402d80b101a103162cd8a3f047502c605587ff01e5026627d8041013212e41ae8c770cb5012602d85e5065224540e1870b01fe0122055c6b500b62674055405b86f2016a055c4fb087a1ad421c892f0bd60a0c10b81f501621064033857508d2196c0808467040d023e020808f04263f2c1c9899d020d027e00c8f44811f01040478897013e3dba047c08f0082025c81f84fb20c60da471f85eb20c205f482e8fcb125e29ac1598ee108ea156c3b6855e811f18b4055808f037502ae02080390366027e316808f8d6a100a022c09f008a010427d8375203204b404740458082025c80184fb203e40740be9019013e3b2405580450c5a1a3c2dd8e271f020da423a855b08be0004018808e8157010404f817d2032407404b900309f6407c204811d04fe02ac0708e268157010404f8ec909f6407c35a804b12520c1c0768db506820f1400c835f1e5216940a08f8105060092054c6a7032e013204cc5f50cf901c614982a301a101760dd80a90125016600880da80a7276c35380fd11322f6445b851d0afa05ca026c6a7009a014c494845d026a00cc046830706820d7c061812b01da0c9403b8041081205f4514800f00ba016402080aa80d7166c28e811a80bb00c409580ed0872026401280d1072e0b5c311842d097617d45f0868480a7014c04b86a708122a3a029c04d021e099c21d8fb0809b014c02e804d0d4e025c204839b0179017621e8929021e10ec0c74021808201ac010801121f5014e35384090736014c04b8fc080a700cc04b843d1e4e24a40d7404d81e60a9c6738b47160e0134204915300ba10ec2f5832300e22ba416982d9002a0324062848903fe05bc69c404d819e014c86c804d004e014c21d80331e5d013602980330d4e0104204804d019e436402940cf8562010401040538082014c079802180420a7413f405382fa014c04b80bd9f82043c7d840bb808227240ff40b98b360752029c409145205f43538041160e17ac5a387ff054e0c8c029822510fe045c27b81db0f661b1c30c80bb002a136405c80cb03fe198c07740b9817203dc34285f517b902ee02a878f019a039c24d80f4815b06dc16d8680812f003401980410366102435a90e481230034019863b0376064c0d9407d801a00cc0a14075863a1bfc084401b8036003202dc323019d014e06989c901c50036006805b00a5019e2fa8603023d0036000800d00a61594497869301a20a641bb859103de0932032c4c70d41016e1fc800c80a701f4006c04b001a019c04686a900a602ec8b7812b060e04a4075800f06be007402ccd431b2216946b3405380961aa4006841300a6175c06f405380a601640068067011a06fc2b5802304fe042c0078119110e025c31a83b705420d7c38a87570d0e11cc414815e80a7012c354800d0826019c04680df0376175c513810b006a06fc12a800f1c26014c759405980b23ebc02586a900b2) (q (ReplayFast.packedGroup 6 0x37c400c8f62800729ac023892f043a424c580806f0646119c141830303e9000600480330096006c000808d0006003c00a8033205625940958f8713820f847674003802a00cc8158ecf07b204ac7164001802a00cc025802300023b34019808d0066001c0078569000a000c0198307025603ac6fd835f004a11540b2400580663aac0028033060e03b409586a901d60f146fd838b08aa1d2c503803c800f00443158b21003d000600a8033011a001c00a8033001e00346dc800b1c560c1c07686a901d60d7c1e285a5003a3e140008025087210fc13686470265002e00a80331b72004c3c0800a801b000c01984f10ad22e7c006914d07b20f0c239882f08a620dc4418307025604b40758e2f047e38ca005c01700160002011c033009d006e004802301f6005400180050066009c815804b1c5a0c1c8b786a901d636ec76784f1002e118413f8f87004a10e43da801b01060002013c0330586012a011c0090066012c429800e803700cc011827f00b204f2008c0331acd002e06e827e80130054001800b0076006c008808d004e00247dc8029037a3acc1d283c3173e00345644029802a00ec1224011802a001400d803b0016004405e401b802a00ec00580270036005401d8f6b002a000c0de856b00763acc122882907c22b3453b4027802a001401d80bc8037023400a80050c5a101c0dd803b0326012c00080df00ba111c5148695002a16ac1314011802a00ec02580150c5a06ec01d81931366037c2498072801b1fd43f18833032a01b2005c10f0005001611b80038006001400a801b001a00a40008011001601140198027010e01f40428037024a13c40728e1c804f0804006401b801a00a4000801b001a00cc03f401b801a00cc02681ba8023003401981bb001a00cc6d48dad0c5e1aa421f812f0222009a002c01b0007000c008802d00070054001802f0001000e001800507f20014008c03300060102002c015000600ac10a81bb01b6022c06e8fbd047a385422a83e1007d000e0028003037600dc7e1801107361a5431480310002107c24c896b1f8a0dfc33f84f321a900c600a8003005f00a410a40119f82000e0098011000600b610e8b01212624bc023802100de119c18181f504e64152001c033005636cc7128003003d00ae00a9053002a3efc0199007072600546e48717002a3efc019900700560874580832f19c6424c038819d05064142015c0150129007e00e8000800700340214001802a000401d8fab000201440244001800600cc0008e270062351402b80a68003005401a8001043a2c04191906504420862000c035000200847724001803e115427880350002000c01880391bb2005427e8031008e24bc10e805700de054c1c6802f122600ac0898951005a2a0200fc01f006b00540008033011a405422a80631d9100c6008803500d1007e02980011ba2015c04f4003806608a405a90168003000c010800100663e04001830701d60de4354842f00a636d480b8025050600640a08f2880070054832842f00a600cc01880550006007c6da901d0d5e083403a854304fe0064794832d013a03e200fc04700ae376c00c8f4e80071c84019901b006210bc02980571e9a29f441688670032142410e8ddd16020c3c1ee8dd7168e007c0014055800210bc02980331f02365402b80191e0500c600080330c6e161c35984031f01000600a80010f4a0154834906520e63b94347872106d21f5c7204001804200540199015203600c40958307202e000471380eb11fa3b241af84e1001d015601980512006410c535904480a7015402d81bb00a6013a02dc20100ab014c02880a300b201247d54053802a08ca028c05b00a6003401980510375014e029800d006606ec022805480a7003401987a503763dbc7eb856d00a5016e00a800d03fa020202bc3291601013e8b7804a806b005401d80110796086c1468b090e1e01c41608204804f0054087802702d6009c00a80331b4e02cc01a8a270c6a0edc15083a102f602b424d89f6804f009c027802900be00cc0818055802a01443728fd700a73f3c02b8fd280a30e0c1db81b2809f043c0bb4027809e009c0878033009a3f1a013c05100b2376c6e08b010652009c6c54051802a00ec7db404f809e01440298055002a00ec0258131030101560288505080e015406d801100b613c44b8804b105a36ec35480ed032e219c03d830f1b7a1b743ac800e80b700446b34055880e02943ff80db07262c04070830f00aa0ca40138d6280ab087428284f112e220b440d8867004e1b6c37a8aa90eda00ac21089df0aae153c20b89591506269425682c50a69014e00a80531b7200ec58083290e61014e00a80db002206f2028c01500a236d401d8b01065200e43f84051802a036c008803b1f55013e019810f00523eec026c01503620242023c01505ce00ea022c10b04010106018804a807f00fc0198eb4807f3b1c76f8039802a00ec010ca6b0431005600a8033004201040148fce802b00e400a80a9009500e600a86b5132600e40868015007205e4026805a8073264c1918015133a17ac05c803904e203cc5a382a7008a011c01f8ad300a9011e35a8092808b33bc00a4039802a26742f580450682011c1118039168e0134144841c808f02941588045002a267435a85eb008e03c40cb841c808f2e6c00a40459326) (ReplayFast.packedGroup 0 0x2001c004800307260ca40108004800f00245808000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34622 : (runProg 6 (evenMask 217) (s34622,get4 s34622 0) p34622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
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
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h34 h50 h74 h89 h98 h115 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34622 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R Z7566 u18 18),(R u65 Z20 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5147,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1657 96),(R Z6160 u58 58),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),(R (R Z6912 u54 54) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z282,Z3868,Z282,Z282⟩,⟨Z1148,Z5383,Z1148,Z1148⟩,⟨Z2004,(R Z6366 u18 18),Z2004,Z2004⟩,⟨(R Z2835 u115 115),Z7106,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u65 Z450 65),Z4720,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1337 89),Z5724,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6612 u54 54),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3088,Z7294,Z3088,Z3088⟩⟩,⟨⟨Z664,Z4942,Z664,Z664⟩,⟨Z1508,Z5956,Z1508,Z1508⟩,⟨Z2338,Z6770,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7414,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3665,Z7605,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u116 Z1022 116),Z5192,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1818,(R Z6230 u74 74),Z1818,Z1818⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6957 u18 18),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z298,Z4020,Z298,Z298⟩,⟨Z1190,Z5511,Z1190,Z1190⟩,⟨Z2026,Z6402,Z2026,Z2026⟩,⟨Z2890,(R Z7179 u74 74),Z2890,Z2890⟩⟩,⟨⟨(R u3 Z530 3),Z4773,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1395,Z5752,Z1395,Z1395⟩,⟨Z2230,(R (R Z6678 u54 54) u58 58),Z2230,Z2230⟩,⟨Z3141,(R (R Z7317 u18 18) u58 58),Z3141,Z3141⟩⟩,⟨⟨Z705,Z5030,Z705,Z705⟩,⟨(R u96 Z1547 96),Z6014,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R Z6794 u18 18),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,(R Z7465 u58 58),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z183,Z3759,Z7653,Z183⟩,⟨Z1070,Z5253,Z1070,Z1070⟩,⟨Z1906,Z6278,Z1906,Z1906⟩,⟨Z2763,(R Z7006 u58 58),Z2763,Z2763⟩⟩,⟨⟨Z341,Z4236,Z341,Z341⟩,⟨(R u32 Z1215 32),Z5563,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z6446,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,(R (R (R Z7212 u18 18) u58 58) u74 74),Z2988,Z2988⟩⟩,⟨⟨Z565,Z4848,Z565,Z565⟩,⟨(R u32 Z1425 32),Z5830,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),Z6715,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3184 u54 54) u58 58),Z7339,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z749,Z5068,Z749,Z749⟩,⟨(R u32 Z1581 32),Z6066,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z6816,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,(R (R Z7507 u18 18) u54 54),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3830,Z7774,(R u65 Z233 65)⟩,⟨Z1126,Z5291,Z1126,Z1126⟩,⟨Z1960,Z6322,Z1960,Z1960⟩,⟨Z2796,(R Z7083 u18 18),Z2796,Z2796⟩⟩,⟨⟨Z379,Z4592,Z379,Z379⟩,⟨(R u89 Z1283 89),Z5652,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2125,Z6570,Z2125,Z2125⟩,⟨Z3028,(R Z7257 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z628,Z4896,Z628,Z628⟩,⟨Z1475,Z5859,Z1475,Z1475⟩,⟨Z2308,(R Z6745 u58 58),Z2308,Z2308⟩,⟨Z3234,(R Z7388 u54 54),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5107,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z6112,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2457 48),(R Z6858 u54 54),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,(R Z7544 u18 18),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R Z7573 u54 54),(R u65 Z30 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5164,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2484 112),Z6923,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z286,Z3872,Z286,Z286⟩,⟨Z1167,Z5422,Z1167,Z1167⟩,⟨Z2013,(R Z6372 u18 18),Z2013,Z2013⟩,⟨Z2840,(R Z7115 u58 58),Z2840,Z2840⟩⟩,⟨⟨Z475,Z4744,Z475,Z475⟩,⟨Z1348,Z5731,Z1348,Z1348⟩,⟨Z2205,(R Z6620 u58 58),Z2205,Z2205⟩,⟨Z3105,(R Z7302 u54 54),Z3105,Z3105⟩⟩,⟨⟨Z668,Z4971,Z668,Z668⟩,⟨Z1512,Z5966,Z1512,Z1512⟩,⟨Z2342,(R Z6776 u58 58),Z2342,Z2342⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7420 u58 58),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3672,Z7611,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u116 Z1028 116),Z5211,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1854 116),(R Z6240 u18 18),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2708 113),Z6963,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u3 Z306 3),Z4044,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1194,Z5530,Z1194,Z1194⟩,⟨(R u48 Z2032 48),Z6418,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7188 u18 18) u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z544,Z4779,Z544,Z544⟩,⟨(R u89 Z1400 89),Z5791,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2235,(R Z6688 u54 54),Z2235,Z2235⟩,⟨Z3151,Z7323,Z3151,Z3151⟩⟩,⟨⟨(R Z719 u74 74),Z5053,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1557 96),Z6026,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R (R Z6801 u18 18) u54 54),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3376,(R Z7489 u18 18),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z187,Z3763,Z7660,Z187⟩,⟨Z1078,Z5261,Z1078,Z1078⟩,⟨Z1918,Z6286,Z1918,Z1918⟩,⟨Z2770,(R Z7044 u74 74),Z2770,Z2770⟩⟩,⟨⟨(R Z349 u67 67),Z4392,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1221 32),Z5579,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z6464,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2996 u114 114),(R Z7218 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z590,Z4861,Z590,Z590⟩,⟨(R u32 Z1432 32),Z5834,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),Z6724,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3193,(R Z7365 u54 54),Z3193,Z3193⟩⟩,⟨⟨Z765,Z5072,Z765,Z765⟩,⟨(R u96 Z1601 96),(R Z6082 u54 54),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),Z6822,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3439,(R Z7511 u18 18),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z244,Z3853,(R (R Z7788 u54 54) u58 58),Z244⟩,⟨Z1131,Z5304,Z1131,Z1131⟩,⟨(R Z1972 u98 98),Z6334,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7090 u18 18) u54 54),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z385,Z4632,Z385,Z385⟩,⟨(R u89 Z1290 89),Z5678,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2134,(R Z6582 u54 54),Z2134,Z2134⟩,⟨Z3037,(R Z7264 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4903,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1486,Z5868,Z1486,Z1486⟩,⟨Z2312,(R Z6752 u74 74),Z2312,Z2312⟩,⟨Z3251,(R Z7396 u58 58),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5116,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z6122,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),Z6865,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3512,(R (R Z7549 u18 18) u58 58),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3618,Z7577,(R u65 Z64 65)⟩,⟨(R (R Z1012 u18 18) u52 52),Z5177,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R (R Z6178 u18 18) u74 74),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u113 Z2516 113),(R Z6943 u58 58),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨Z1178,Z5473,Z1178,Z1178⟩,⟨Z2018,(R Z6386 u18 18),Z2018,Z2018⟩,⟨(R Z2865 u52 52),(R Z7142 u58 58),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z512,Z4751,Z512,Z512⟩,⟨Z1380,Z5742,Z1380,Z1380⟩,⟨Z2219,Z6628,Z2219,Z2219⟩,⟨Z3121,Z7306,Z3121,Z3121⟩⟩,⟨⟨Z676,Z5001,Z676,Z676⟩,⟨(R u32 Z1522 32),Z5978,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2346,Z6780,Z2346,Z2346⟩,⟨Z3320,(R Z7429 u54 54),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z159,Z3703,Z7616,Z159⟩,⟨(R u116 Z1034 116),Z5227,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1873,Z6248,Z1873,Z1873⟩,⟨(R u113 Z2718 113),(R Z6968 u58 58),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u3 Z317 3),Z4104,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1198,Z5538,Z1198,Z1198⟩,⟨(R u48 Z2045 48),(R Z6430 u54 54),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),(R (R Z7199 u58 58) u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z551,Z4812,Z551,Z551⟩,⟨Z1404,Z5813,Z1404,Z1404⟩,⟨Z2239,Z6700,Z2239,Z2239⟩,⟨Z3155,Z7328,Z3155,Z3155⟩⟩,⟨⟨Z724,Z5059,Z724,Z724⟩,⟨Z1572,(R Z6036 u74 74),Z1572,Z1572⟩,⟨(R u112 Z2385 112),(R Z6805 u18 18),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R (R Z7496 u18 18) u54 54),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3822,(R Z7668 u54 54),(R Z191 u67 67)⟩,⟨(R Z1093 u81 81),Z5265,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1923,(R Z6296 u18 18),Z1923,Z1923⟩,⟨Z2780,Z7055,Z2780,Z2780⟩⟩,⟨⟨Z354,Z4408,Z354,Z354⟩,⟨(R u96 Z1236 96),Z5583,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6478,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3005,(R Z7223 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z611,Z4869,Z611,Z611⟩,⟨(R u96 Z1446 96),Z5842,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R Z6731 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3207,Z7369,Z3207,Z3207⟩⟩,⟨⟨Z771,Z5091,Z771,Z771⟩,⟨(R u96 Z1605 96),(R Z6090 u58 58),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),Z6848,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3447,(R Z7535 u18 18),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z263,Z3858,(R Z7794 u58 58),Z263⟩,⟨Z1138,Z5312,Z1138,Z1138⟩,⟨(R Z1976 u98 98),Z6342,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2821,(R Z7094 u18 18),Z2821,Z2821⟩⟩,⟨⟨Z401,Z4656,Z401,Z401⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5692,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u34 Z2145 34),(R Z6590 u58 58),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z3049 u115 115),(R (R Z7273 u54 54) u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z650,Z4912,Z650,Z650⟩,⟨Z1500,Z5883,Z1500,Z1500⟩,⟨Z2326,(R (R Z6759 u54 54) u74 74),Z2326,Z2326⟩,⟨Z3257,(R Z7403 u18 18),Z3257,Z3257⟩⟩,⟨⟨Z923,Z5137,Z923,Z923⟩,⟨(R u96 Z1649 96),Z6138,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2472 112),(R (R Z6875 u54 54) u58 58),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3521,(R (R (R Z7558 u18 18) u54 54) u58 58),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3639,Z7601,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1017,Z5185,Z1017,Z1017⟩,⟨Z1796,(R Z6202 u74 74),Z1796,Z1796⟩,⟨(R u116 Z2672 116),(R Z6952 u18 18),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨Z1185,Z5501,Z1185,Z1185⟩,⟨Z2022,(R Z6394 u18 18),Z2022,Z2022⟩,⟨(R u116 Z2872 116),(R Z7173 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u3 Z520 3),Z4760,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u89 Z1388 89),Z5746,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2226,(R Z6644 u58 58),Z2226,Z2226⟩,⟨Z3133,(R Z7312 u18 18),Z3133,Z3133⟩⟩,⟨⟨Z680,Z5015,Z680,Z680⟩,⟨(R u32 Z1533 32),Z6002,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z6786,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,(R Z7458 u58 58),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z179,Z3715,(R Z7627 u58 58),Z179⟩,⟨Z1044,Z5236,Z1044,Z1044⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6266,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2725 113),Z6974,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z330,Z4172,Z330,Z330⟩,⟨(R u32 Z1203 32),Z5550,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),(R Z6438 u58 58),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2978,(R (R Z7207 u18 18) u74 74),Z2978,Z2978⟩⟩,⟨⟨(R Z560 u67 67),Z4822,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1413,Z5824,Z1413,Z1413⟩,⟨(R u48 Z2248 48),(R Z6708 u58 58),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3179 u54 54) u58 58),Z7334,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z738,Z5064,Z738,Z738⟩,⟨(R u32 Z1576 32),(R Z6046 u18 18),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),Z6811,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R Z7500 u18 18),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3826,(R Z7686 u58 58),(R u65 Z226 65)⟩,⟨(R (R Z1121 u18 18) u54 54),Z5277,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1953,Z6304,Z1953,Z1953⟩,⟨(R Z2785 u114 114),(R Z7065 u58 58),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z374,Z4512,Z374,Z374⟩,⟨(R u96 Z1244 96),Z5603,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z6486,Z2110,Z2110⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7229 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4883,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1456 96),Z5852,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),Z6736,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3222,Z7375,Z3222,Z3222⟩⟩,⟨⟨Z775,Z5103,Z775,Z775⟩,⟨(R u32 Z1628 32),(R Z6104 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R Z6853 u58 58),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3455,(R Z7539 u18 18),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3862,(R Z7816 u58 58),(R (R Z272 u2 2) u5 5)⟩,⟨Z1142,Z5362,Z1142,Z1142⟩,⟨Z1989,(R Z6350 u18 18),Z1989,Z1989⟩,⟨Z2828,(R Z7102 u54 54),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z443 65),Z4696,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5707,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6598,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z3077 u52 52),(R (R Z7286 u54 54) u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z656,Z4927,Z656,Z656⟩,⟨(R u89 Z1504 89),Z5938,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2332,(R Z6763 u74 74),Z2332,Z2332⟩,⟨Z3261,(R (R Z7408 u18 18) u58 58),Z3261,Z3261⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5143,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),(R Z6152 u54 54),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),Z6892,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3527,(R Z7562 u18 18),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7569,(R u65 Z21 65)⟩,⟨Z967,Z5152,Z967,Z967⟩,⟨(R u96 Z1658 96),Z6162,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),(R (R Z6914 u58 58) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z283,Z3869,Z283,Z283⟩,⟨Z1160,Z5397,Z1160,Z1160⟩,⟨Z2007,(R Z6367 u18 18),Z2007,Z2007⟩,⟨(R Z2836 u115 115),Z7109,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4732,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1338 89),Z5727,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2189,Z6614,Z2189,Z2189⟩,⟨(R u116 Z3092 116),Z7298,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z665,Z4945,Z665,Z665⟩,⟨(R u89 Z1509 89),Z5958,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2339,Z6771,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7415,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3666,(R Z7607 u54 54),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u116 Z1024 116),Z5197,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u34 Z1822 34),Z6234,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6958 u18 18),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z299,Z4024,Z299,Z299⟩,⟨Z1191,Z5520,Z1191,Z1191⟩,⟨Z2027,Z6404,Z2027,Z2027⟩,⟨(R u113 Z2921 113),(R (R Z7183 u54 54) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4774,Z531,Z531⟩,⟨(R u89 Z1397 89),Z5782,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2231,(R (R Z6680 u54 54) u58 58),Z2231,Z2231⟩,⟨Z3146,(R Z7318 u18 18),Z3146,Z3146⟩⟩,⟨⟨Z706,Z5035,Z706,Z706⟩,⟨(R u96 Z1548 96),Z6016,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),(R Z6797 u18 18),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,(R (R Z7480 u54 54) u58 58),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z184,Z3760,(R Z7655 u54 54),Z184⟩,⟨Z1071,Z5258,Z1071,Z1071⟩,⟨Z1907,Z6280,Z1907,Z1907⟩,⟨Z2764,(R (R Z7028 u54 54) u58 58),Z2764,Z2764⟩⟩,⟨⟨Z346,Z4284,Z346,Z346⟩,⟨(R u32 Z1216 32),Z5564,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),Z6448,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,(R (R Z7213 u18 18) u74 74),Z2991,Z2991⟩⟩,⟨⟨Z567,Z4854,Z567,Z567⟩,⟨(R u32 Z1426 32),Z5831,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),Z6718,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3189,(R Z7340 u58 58),Z3189,Z3189⟩⟩,⟨⟨Z761,Z5069,Z761,Z761⟩,⟨(R u32 Z1582 32),Z6070,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),Z6817,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,(R Z7508 u18 18),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3831,Z7775,(R u65 Z237 65)⟩,⟨Z1127,Z5293,Z1127,Z1127⟩,⟨Z1966,Z6324,Z1966,Z1966⟩,⟨Z2797,(R Z7086 u18 18),Z2797,Z2797⟩⟩,⟨⟨Z380,Z4600,Z380,Z380⟩,⟨(R u89 Z1284 89),Z5658,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2130,Z6572,Z2130,Z2130⟩,⟨Z3031,(R Z7261 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z634,Z4897,Z634,Z634⟩,⟨Z1476,Z5862,Z1476,Z1476⟩,⟨Z2309,(R Z6748 u74 74),Z2309,Z2309⟩,⟨Z3235,(R (R Z7389 u54 54) u58 58),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5110,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),(R Z6114 u18 18),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),(R Z6860 u58 58),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,(R Z7545 u18 18),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,Z7574,(R u65 Z32 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5167,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1723 34),(R Z6170 u74 74),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2485 112),Z6925,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z287,Z3873,Z287,Z287⟩,⟨Z1173,Z5430,Z1173,Z1173⟩,⟨Z2014,(R Z6374 u18 18),Z2014,Z2014⟩,⟨(R (R Z2861 u52 52) u54 54),Z7138,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z478,Z4745,Z478,Z478⟩,⟨Z1351,Z5733,Z1351,Z1351⟩,⟨Z2209,Z6622,Z2209,Z2209⟩,⟨Z3108,Z7303,Z3108,Z3108⟩⟩,⟨⟨Z669,Z4978,Z669,Z669⟩,⟨Z1516,Z5970,Z1516,Z1516⟩,⟨Z2343,Z6777,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7422,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R Z7613 u54 54),Z141⟩,⟨Z1029,Z5213,Z1029,Z1029⟩,⟨(R u116 Z1863 116),Z6242,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2712 113),Z6964,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z308,Z4092,Z308,Z308⟩,⟨Z1195,Z5531,Z1195,Z1195⟩,⟨(R u48 Z2038 48),Z6420,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),(R Z7189 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z545,Z4792,Z545,Z545⟩,⟨(R u89 Z1401 89),Z5795,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2236,(R Z6690 u58 58),Z2236,Z2236⟩,⟨Z3152,Z7324,Z3152,Z3152⟩⟩,⟨⟨(R Z720 u74 74),Z5056,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1558 96),Z6028,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R Z6802 u18 18),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3378,(R Z7492 u18 18),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3764,(R Z7662 u54 54),(R Z188 u67 67)⟩,⟨Z1083,Z5262,Z1083,Z1083⟩,⟨Z1919,Z6288,Z1919,Z1919⟩,⟨Z2774,(R (R Z7048 u54 54) u74 74),Z2774,Z2774⟩⟩,⟨⟨(R Z351 u67 67),Z4396,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1229 96),Z5580,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z6466,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2997 u114 114),(R Z7219 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z591,Z4862,Z591,Z591⟩,⟨(R u96 Z1440 96),Z5836,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R Z6726 u54 54),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3202,Z7366,Z3202,Z3202⟩⟩,⟨⟨Z767,Z5077,Z767,Z767⟩,⟨(R u96 Z1602 96),(R Z6084 u54 54),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),(R Z6824 u54 54),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3441,(R Z7531 u18 18),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z247,Z3854,(R Z7789 u54 54),Z247⟩,⟨Z1133,Z5305,Z1133,Z1133⟩,⟨(R Z1973 u98 98),Z6336,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7091 u18 18),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z386,Z4640,Z386,Z386⟩,⟨(R u89 Z1292 89),Z5679,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2135,(R Z6584 u54 54),Z2135,Z2135⟩,⟨Z3044,(R Z7265 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4904,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u89 Z1497 89),Z5870,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2313,(R Z6755 u74 74),Z2313,Z2313⟩,⟨Z3252,(R Z7398 u18 18),Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5122,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z6124,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2466 48),(R Z6866 u58 58),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3514,(R Z7550 u18 18),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3619,Z7597,(R u65 Z67 65)⟩,⟨(R Z1014 u52 52),Z5178,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,(R (R Z6180 u18 18) u74 74),Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6946 u18 18),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨Z1180,Z5483,Z1180,Z1180⟩,⟨Z2019,(R Z6388 u18 18),Z2019,Z2019⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7149 u58 58),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u3 Z517 3),Z4754,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R Z1381 u25 25),Z5743,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2223,(R Z6636 u54 54),Z2223,Z2223⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7307 u18 18),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z677,Z5002,Z677,Z677⟩,⟨(R u32 Z1523 32),Z5982,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2347,Z6781,Z2347,Z2347⟩,⟨Z3322,(R Z7431 u58 58),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z160,Z3704,Z7617,Z160⟩,⟨(R u116 Z1035 116),Z5230,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6258,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2719 113),Z6969,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u3 Z318 3),Z4124,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1199,Z5540,Z1199,Z1199⟩,⟨(R u48 Z2047 48),(R Z6432 u54 54),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7202 u18 18) u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z554,Z4817,Z554,Z554⟩,⟨Z1405,Z5815,Z1405,Z1405⟩,⟨Z2240,(R Z6702 u58 58),Z2240,Z2240⟩,⟨Z3156,(R Z7329 u58 58),Z3156,Z3156⟩⟩,⟨⟨Z735,Z5060,Z735,Z735⟩,⟨(R u32 Z1573 32),Z6038,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z6806,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R Z7497 u18 18),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3823,(R Z7670 u58 58),(R Z192 u67 67)⟩,⟨(R Z1094 u81 81),Z5266,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1924,Z6298,Z1924,Z1924⟩,⟨(R Z2781 u114 114),Z7059,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z356,Z4484,Z356,Z356⟩,⟨(R u96 Z1238 96),Z5584,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6480,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R (R Z7224 u58 58) u74 74),Z3006,Z3006⟩⟩,⟨⟨(R Z612 u74 74),Z4875,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1450 96),Z5844,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),Z6732,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3208,Z7370,Z3208,Z3208⟩⟩,⟨⟨Z772,Z5097,Z772,Z772⟩,⟨(R u96 Z1606 96),(R Z6092 u58 58),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),Z6849,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3449,(R (R Z7536 u18 18) u58 58),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z267,Z3859,(R Z7795 u58 58),Z267⟩,⟨Z1139,Z5332,Z1139,Z1139⟩,⟨Z1977,Z6344,Z1977,Z1977⟩,⟨Z2822,Z7098,Z2822,Z2822⟩⟩,⟨⟨Z403,Z4660,Z403,Z403⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5701,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2159 u58 58),(R Z6592 u58 58),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3051 u115 115),(R Z7277 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z651,Z4916,Z651,Z651⟩,⟨Z1501,(R Z5887 u74 74),Z1501,Z1501⟩,⟨Z2327,(R Z6760 u74 74),Z2327,Z2327⟩,⟨Z3258,(R Z7404 u18 18),Z3258,Z3258⟩⟩,⟨⟨Z926,Z5139,Z926,Z926⟩,⟨(R u96 Z1650 96),Z6140,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2473 112),(R Z6877 u54 54),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3522,(R (R Z7559 u18 18) u54 54),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3644,(R Z7602 u58 58),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1018,Z5186,Z1018,Z1018⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6214 u54 54) u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 Z2673 116),(R (R Z6954 u18 18) u54 54),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z295,Z3884,Z295,Z295⟩,⟨Z1186,Z5502,Z1186,Z1186⟩,⟨Z2023,(R Z6396 u18 18),Z2023,Z2023⟩,⟨(R u116 Z2873 116),(R (R Z7174 u18 18) u74 74),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u3 Z521 3),Z4763,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u89 Z1389 89),Z5748,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2227,Z6648,Z2227,Z2227⟩,⟨Z3137,(R Z7313 u18 18),Z3137,Z3137⟩⟩,⟨⟨Z694,Z5016,Z694,Z694⟩,⟨(R u32 Z1534 32),Z6004,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),(R Z6788 u54 54),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z7460,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z180,Z3719,Z7628,Z180⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5237,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z6268,Z1899,Z1899⟩,⟨(R u113 Z2726 113),(R Z6977 u54 54),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z334,Z4212,Z334,Z334⟩,⟨(R u32 Z1206 32),Z5558,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),(R Z6440 u58 58),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2979,(R (R Z7208 u18 18) u74 74),Z2979,Z2979⟩⟩,⟨⟨(R Z562 u67 67),Z4825,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1418 32),Z5826,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2249 48),Z6710,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3180 u54 54) u58 58),Z7335,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z739,Z5065,Z739,Z739⟩,⟨(R u32 Z1577 32),(R Z6048 u18 18),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2402 48),(R Z6813 u54 54),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3412,(R Z7503 u18 18),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3827,Z7769,(R u65 Z227 65)⟩,⟨Z1122,Z5280,Z1122,Z1122⟩,⟨Z1954,Z6314,Z1954,Z1954⟩,⟨(R Z2786 u114 114),(R Z7068 u18 18),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z375,Z4536,Z375,Z375⟩,⟨(R u96 Z1245 96),Z5624,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2113,Z6488,Z2113,Z2113⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7230 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4884,Z618,Z618⟩,⟨(R u96 Z1457 96),Z5853,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,Z6739,Z2295,Z2295⟩,⟨Z3225,Z7376,Z3225,Z3225⟩⟩,⟨⟨Z777,Z5104,Z777,Z777⟩,⟨(R u32 Z1629 32),Z6106,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),Z6854,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3456,(R (R Z7541 u18 18) u54 54),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z276,Z3863,(R (R Z7824 u54 54) u58 58),Z276⟩,⟨Z1143,Z5363,Z1143,Z1143⟩,⟨Z1990,(R Z6352 u18 18),Z1990,Z1990⟩,⟨Z2829,Z7103,Z2829,Z2829⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4704,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1307,Z5712,Z1307,Z1307⟩,⟨(R Z2185 u74 74),Z6600,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R Z7287 u58 58) u74 74),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z657,Z4928,Z657,Z657⟩,⟨(R u89 Z1505 89),(R Z5943 u58 58),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2333,Z6764,Z2333,Z2333⟩,⟨Z3262,(R Z7409 u18 18),Z3262,Z3262⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5144,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z6154,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),(R Z6904 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3528,(R Z7563 u18 18),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7570,(R u65 Z23 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5157,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2482 112),(R Z6918 u18 18),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z284,Z3870,Z284,Z284⟩,⟨Z1161,Z5414,Z1161,Z1161⟩,⟨Z2009,(R Z6368 u18 18),Z2009,Z2009⟩,⟨(R Z2838 u115 115),Z7111,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z471,Z4741,Z471,Z471⟩,⟨(R u89 Z1340 89),Z5728,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2203,Z6616,Z2203,Z2203⟩,⟨(R u116 Z3093 116),Z7299,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z666,Z4957,Z666,Z666⟩,⟨(R u89 Z1510 89),(R Z5962 u74 74),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2340,Z6772,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7416,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3668,Z7608,(R u3 (R u1 Z102 1) 3)⟩,⟨(R u116 Z1025 116),Z5198,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1850 116),Z6236,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6959,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z300,Z4028,Z300,Z300⟩,⟨Z1192,Z5524,Z1192,Z1192⟩,⟨Z2028,Z6414,Z2028,Z2028⟩,⟨(R u113 Z2924 113),(R (R Z7185 u58 58) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z539,Z4775,Z539,Z539⟩,⟨(R u89 Z1398 89),Z5785,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2233,(R Z6684 u54 54),Z2233,Z2233⟩,⟨Z3147,(R Z7319 u18 18),Z3147,Z3147⟩⟩,⟨⟨Z707,Z5036,Z707,Z707⟩,⟨(R u96 Z1549 96),(R Z6020 u58 58),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R Z6798 u18 18),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,(R Z7486 u58 58),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z185,Z3761,(R Z7657 u58 58),Z185⟩,⟨Z1076,Z5259,Z1076,Z1076⟩,⟨Z1912,(R Z6282 u58 58),Z1912,Z1912⟩,⟨Z2768,(R (R Z7039 u18 18) u74 74),Z2768,Z2768⟩⟩,⟨⟨(R Z347 u67 67),Z4288,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1218 32),Z5565,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z6458,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2993 u114 114),(R (R Z7214 u18 18) u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z573,Z4857,Z573,Z573⟩,⟨(R u32 Z1430 32),Z5832,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),Z6722,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3190,Z7362,Z3190,Z3190⟩⟩,⟨⟨Z762,Z5070,Z762,Z762⟩,⟨(R u96 Z1599 96),Z6074,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),Z6820,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3436,(R (R Z7509 u18 18) u58 58),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3832,(R Z7779 u58 58),(R u65 Z238 65)⟩,⟨Z1128,Z5298,Z1128,Z1128⟩,⟨Z1970,(R Z6330 u54 54),Z1970,Z1970⟩,⟨Z2807,(R Z7087 u18 18),Z2807,Z2807⟩⟩,⟨⟨Z382,Z4624,Z382,Z382⟩,⟨(R u89 Z1286 89),Z5671,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2131,Z6574,Z2131,Z2131⟩,⟨Z3032,(R (R Z7262 u58 58) u74 74),Z3032,Z3032⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4900,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1481,Z5864,Z1481,Z1481⟩,⟨Z2310,(R (R Z6750 u18 18) u74 74),Z2310,Z2310⟩,⟨Z3236,(R Z7392 u58 58),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5111,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z6118,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z6862,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3508,(R (R Z7547 u18 18) u54 54),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3616,(R Z7575 u58 58),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z989,Z5171,Z989,Z989⟩,⟨(R u50 (R u34 Z1724 34) 50),(R Z6174 u74 74),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2487 112),(R Z6927 u54 54),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,⟨Z1175,Z5453,Z1175,Z1175⟩,⟨Z2015,(R (R Z6382 u18 18) u54 54),Z2015,Z2015⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z7140 u54 54),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4746,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1359 u74 74),Z5738,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2212,Z6624,Z2212,Z2212⟩,⟨Z3109,(R Z7304 u58 58),Z3109,Z3109⟩⟩,⟨⟨Z670,Z4981,Z670,Z670⟩,⟨(R u32 Z1520 32),(R Z5974 u18 18),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2344,Z6778,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7425,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3699,Z7614,(R u3 Z147 3)⟩,⟨(R u116 Z1030 116),Z5217,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1866 u98 98),Z6244,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2713 113),(R Z6966 u54 54),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z309,Z4096,Z309,Z309⟩,⟨Z1196,Z5534,Z1196,Z1196⟩,⟨(R u48 Z2039 48),Z6422,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R Z7195 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,Z4799,Z548,Z548⟩,⟨(R u89 Z1402 89),Z5802,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2237,(R Z6692 u58 58),Z2237,Z2237⟩,⟨Z3153,Z7325,Z3153,Z3153⟩⟩,⟨⟨Z721,Z5057,Z721,Z721⟩,⟨(R u96 Z1559 96),Z6030,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R (R Z6803 u18 18) u58 58),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3380,(R Z7493 u18 18),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3820,(R Z7664 u58 58),(R Z189 u67 67)⟩,⟨(R Z1089 u81 81),Z5263,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1920,Z6290,Z1920,Z1920⟩,⟨Z2775,(R (R Z7050 u58 58) u74 74),Z2775,Z2775⟩⟩,⟨⟨(R Z352 u67 67),Z4400,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1232 96),Z5581,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R Z6474 u54 54),Z2083,Z2083⟩,⟨(R Z2998 u114 114),(R Z7220 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z599,Z4863,Z599,Z599⟩,⟨(R u96 Z1444 96),Z5837,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R Z6728 u58 58),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3203,(R Z7367 u58 58),Z3203,Z3203⟩⟩,⟨⟨Z768,Z5078,Z768,Z768⟩,⟨(R u96 Z1603 96),Z6086,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R Z6826 u58 58),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3445,(R Z7532 u18 18),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z261,Z3855,(R Z7790 u54 54),Z261⟩,⟨Z1134,Z5306,Z1134,Z1134⟩,⟨Z1974,(R Z6338 u58 58),Z1974,Z1974⟩,⟨Z2816,(R (R Z7092 u18 18) u58 58),Z2816,Z2816⟩⟩,⟨⟨Z391,Z4648,Z391,Z391⟩,⟨(R u89 Z1293 89),Z5686,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2136,Z6586,Z2136,Z2136⟩,⟨(R Z3046 u115 115),(R (R Z7267 u54 54) u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z647,Z4910,Z647,Z647⟩,⟨(R u89 Z1498 89),Z5871,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2314,(R Z6756 u74 74),Z2314,Z2314⟩,⟨Z3253,(R Z7399 u18 18),Z3253,Z3253⟩⟩,⟨⟨Z920,Z5127,Z920,Z920⟩,⟨(R u96 Z1647 96),Z6134,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2467 48),Z6867,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3517,(R Z7551 u18 18),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3620,Z7598,(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5183,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u3 Z1783 3),(R Z6182 u74 74),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z6947 u18 18),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨Z1181,Z5493,Z1181,Z1181⟩,⟨Z2020,(R (R Z6390 u18 18) u58 58),Z2020,Z2020⟩,⟨(R u116 Z2867 116),(R Z7155 u58 58),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z518,Z4757,Z518,Z518⟩,⟨(R Z1383 u25 25),Z5744,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2224,Z6640,Z2224,Z2224⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7308 u18 18),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z678,Z5007,Z678,Z678⟩,⟨(R u32 Z1531 32),Z5994,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2348,Z6784,Z2348,Z2348⟩,⟨Z3324,Z7453,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z161,Z3706,(R (R Z7624 u54 54) u58 58),Z161⟩,⟨Z1036,Z5231,Z1036,Z1036⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6260,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2720 113),Z6970,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,Z4148,Z320,Z320⟩,⟨Z1200,Z5541,Z1200,Z1200⟩,⟨(R u48 Z2048 48),Z6434,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7203 u18 18) u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z557,Z4818,Z557,Z557⟩,⟨Z1406,Z5816,Z1406,Z1406⟩,⟨Z2241,(R Z6704 u58 58),Z2241,Z2241⟩,⟨Z3157,Z7330,Z3157,Z3157⟩⟩,⟨⟨Z736,Z5062,Z736,Z736⟩,⟨(R u32 Z1574 32),Z6040,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),Z6809,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,(R (R Z7498 u18 18) u58 58),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3824,(R (R Z7679 u54 54) u58 58),(R u65 Z221 65)⟩,⟨Z1095,Z5267,Z1095,Z1095⟩,⟨(R u34 Z1931 34),Z6300,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2782 u114 114),Z7060,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z359,Z4492,Z359,Z359⟩,⟨(R u96 Z1241 96),Z5585,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6482 u58 58),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z7225 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R Z614 u74 74),Z4878,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1451 96),Z5846,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R Z6734 u18 18),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3210,(R Z7372 u54 54),Z3210,Z3210⟩⟩,⟨⟨Z773,Z5100,Z773,Z773⟩,⟨(R u96 Z1607 96),Z6098,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),(R Z6851 u54 54),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3451,(R Z7537 u18 18),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3860,Z7796,(R (R Z268 u2 2) u5 5)⟩,⟨Z1140,Z5339,Z1140,Z1140⟩,⟨Z1978,Z6346,Z1978,Z1978⟩,⟨Z2823,Z7099,Z2823,Z2823⟩⟩,⟨⟨Z404,Z4664,Z404,Z404⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5704,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2165,Z6594,Z2165,Z2165⟩,⟨Z3052,(R (R (R Z7284 u54 54) u58 58) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z652,Z4920,Z652,Z652⟩,⟨Z1502,Z5895,Z1502,Z1502⟩,⟨Z2328,(R (R Z6761 u58 58) u74 74),Z2328,Z2328⟩,⟨Z3259,(R (R Z7406 u18 18) u54 54),Z3259,Z3259⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5140,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z6142,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2474 112),(R Z6881 u58 58),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3524,(R (R Z7560 u18 18) u54 54),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3661,Z7603,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u116 Z1019 116),Z5189,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6216 u54 54) u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 Z2674 116),(R Z6955 u18 18),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨Z1187,Z5505,Z1187,Z1187⟩,⟨Z2024,(R Z6398 u18 18),Z2024,Z2024⟩,⟨(R u116 Z2878 116),(R Z7175 u74 74),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z522,Z4767,Z522,Z522⟩,⟨(R u89 Z1390 89),Z5749,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2228,Z6652,Z2228,Z2228⟩,⟨Z3138,(R (R Z7315 u18 18) u54 54),Z3138,Z3138⟩⟩,⟨⟨Z695,Z5024,Z695,Z695⟩,⟨(R u32 Z1535 32),(R Z6010 u54 54),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z6792,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,Z7461,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z181,Z3756,(R Z7631 u58 58),Z181⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5242,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1901,(R Z6274 u54 54),Z1901,Z1901⟩,⟨Z2731,(R Z6979 u58 58),Z2731,Z2731⟩⟩,⟨⟨Z335,Z4224,Z335,Z335⟩,⟨(R u32 Z1209 32),Z5560,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z6442,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,(R (R (R Z7210 u18 18) u54 54) u74 74),Z2984,Z2984⟩⟩,⟨⟨(R Z563 u67 67),Z4833,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1419 32),Z5827,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),Z6712,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3181 u58 58),Z7336,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z740,Z5066,Z740,Z740⟩,⟨(R u32 Z1578 32),Z6050,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),Z6814,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3418,(R Z7504 u18 18),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3828,Z7772,(R u65 Z231 65)⟩,⟨Z1124,Z5287,Z1124,Z1124⟩,⟨Z1958,Z6318,Z1958,Z1958⟩,⟨Z2787,Z7069,Z2787,Z2787⟩⟩,⟨⟨Z377,Z4560,Z377,Z377⟩,⟨(R u96 Z1247 96),Z5646,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2115,Z6490,Z2115,Z2115⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7233 u54 54) u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4888,Z621,Z621⟩,⟨(R u96 Z1458 96),Z5855,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2303,Z6741,Z2303,Z2303⟩,⟨Z3226,(R Z7378 u54 54),Z3226,Z3226⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5105,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1632 32),Z6108,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2436 112),Z6855,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3460,(R Z7542 u18 18),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z277,Z3864,(R Z7826 u54 54),Z277⟩,⟨Z1145,Z5368,Z1145,Z1145⟩,⟨Z1993,(R Z6354 u18 18),Z1993,Z1993⟩,⟨Z2833,(R Z7104 u58 58),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z447 65),Z4708,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5720,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6602,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R u116 Z3080 116),(R (R Z7291 u58 58) u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z659,Z4931,Z659,Z659⟩,⟨Z1506,Z5951,Z1506,Z1506⟩,⟨Z2334,(R Z6765 u18 18),Z2334,Z2334⟩,⟨Z3264,(R Z7410 u18 18),Z3264,Z3264⟩⟩,⟨⟨Z936,Z5145,Z936,Z936⟩,⟨(R u96 Z1655 96),Z6156,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),(R Z6908 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3531,(R (R Z7564 u18 18) u58 58),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7571,(R u65 Z28 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5160,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2483 112),Z6919,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z285,Z3871,Z285,Z285⟩,⟨Z1164,Z5417,Z1164,Z1164⟩,⟨Z2010,(R Z6370 u18 18),Z2010,Z2010⟩,⟨(R Z2839 u115 115),(R Z7113 u54 54),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z472,Z4742,Z472,Z472⟩,⟨(R u89 Z1342 89),Z5730,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2204,(R Z6618 u58 58),Z2204,Z2204⟩,⟨Z3101,Z7300,Z3101,Z3101⟩⟩,⟨⟨Z667,Z4969,Z667,Z667⟩,⟨(R u89 Z1511 89),(R Z5964 u74 74),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2341,(R Z6774 u54 54),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7418 u54 54),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3670,(R Z7609 u58 58),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1027,Z5203,Z1027,Z1027⟩,⟨(R u116 Z1852 116),(R Z6238 u18 18),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6962,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨(R u3 Z305 3),Z4032,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1193,Z5528,Z1193,Z1193⟩,⟨Z2029,Z6416,Z2029,Z2029⟩,⟨(R u113 Z2927 113),(R Z7187 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,Z4776,Z542,Z542⟩,⟨(R u89 Z1399 89),Z5788,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2234,(R Z6686 u54 54),Z2234,Z2234⟩,⟨Z3150,Z7320,Z3150,Z3150⟩⟩,⟨⟨(R Z718 u74 74),Z5050,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1556 96),Z6022,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R Z6799 u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,(R Z7487 u58 58),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z186,Z3762,Z7659,Z186⟩,⟨Z1077,Z5260,Z1077,Z1077⟩,⟨Z1917,(R Z6284 u58 58),Z1917,Z1917⟩,⟨Z2769,(R Z7040 u74 74),Z2769,Z2769⟩⟩,⟨⟨(R Z348 u67 67),Z4300,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1219 32),Z5577,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z6462,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2994 u114 114),(R Z7215 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z588,Z4858,Z588,Z588⟩,⟨(R u32 Z1431 32),Z5833,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),Z6723,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3192,Z7363,Z3192,Z3192⟩⟩,⟨⟨Z764,Z5071,Z764,Z764⟩,⟨(R u96 Z1600 96),Z6076,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),Z6821,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3437,(R Z7510 u18 18),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3852,Z7781,(R u65 Z239 65)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨(R Z1971 u98 98),(R Z6332 u54 54),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7088 u18 18),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z383,Z4628,Z383,Z383⟩,⟨(R u89 Z1287 89),Z5675,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2133,Z6576,Z2133,Z2133⟩,⟨Z3035,(R Z7263 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4902,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1482,Z5865,Z1482,Z1482⟩,⟨Z2311,(R Z6751 u74 74),Z2311,Z2311⟩,⟨Z3248,(R Z7395 u58 58),Z3248,Z3248⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5114,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z6120,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),(R Z6864 u54 54),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,(R Z7548 u18 18),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3617,Z7576,(R u65 Z62 65)⟩,⟨(R Z1010 u18 18),Z5173,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z6176 u74 74),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u113 Z2515 113),Z6933,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,⟨Z1177,Z5459,Z1177,Z1177⟩,⟨Z2016,(R (R Z6384 u18 18) u54 54),Z2016,Z2016⟩,⟨(R Z2864 u54 54),Z7141,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4750,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1360,Z5741,Z1360,Z1360⟩,⟨Z2217,Z6626,Z2217,Z2217⟩,⟨Z3115,Z7305,Z3115,Z3115⟩⟩,⟨⟨Z671,Z4992,Z671,Z671⟩,⟨(R u32 Z1521 32),(R Z5976 u18 18),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2345,(R Z6779 u18 18),Z2345,Z2345⟩,⟨Z3318,Z7426,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z158,Z3701,(R Z7615 u58 58),Z158⟩,⟨(R u116 Z1031 116),Z5224,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1871,Z6246,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6967,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z310,Z4100,Z310,Z310⟩,⟨Z1197,Z5537,Z1197,Z1197⟩,⟨(R u48 Z2044 48),Z6424,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7197 u54 54) u74 74),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z550,Z4805,Z550,Z550⟩,⟨Z1403,Z5810,Z1403,Z1403⟩,⟨Z2238,Z6696,Z2238,Z2238⟩,⟨Z3154,(R Z7327 u54 54),Z3154,Z3154⟩⟩,⟨⟨(R Z723 u74 74),Z5058,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1560 96),(R Z6034 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R Z6804 u18 18),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,(R Z7494 u18 18),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3821,Z7666,(R Z190 u67 67)⟩,⟨(R Z1091 u81 81),Z5264,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1922,(R Z6294 u18 18),Z1922,Z1922⟩,⟨Z2776,(R Z7054 u18 18),Z2776,Z2776⟩⟩,⟨⟨Z353,Z4404,Z353,Z353⟩,⟨(R u96 Z1235 96),Z5582,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R Z6476 u54 54),Z2084,Z2084⟩,⟨Z2999,(R (R Z7222 u54 54) u74 74),Z2999,Z2999⟩⟩,⟨⟨Z600,Z4868,Z600,Z600⟩,⟨(R u96 Z1445 96),Z5838,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),Z6730,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3206,Z7368,Z3206,Z3206⟩⟩,⟨⟨Z769,Z5083,Z769,Z769⟩,⟨(R u96 Z1604 96),Z6088,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),Z6828,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3446,(R (R Z7534 u18 18) u54 54),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z262,Z3856,(R Z7791 u58 58),Z262⟩,⟨Z1137,Z5309,Z1137,Z1137⟩,⟨(R Z1975 u98 98),(R Z6340 u58 58),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2817,(R Z7093 u18 18),Z2817,Z2817⟩⟩,⟨⟨Z392,Z4652,Z392,Z392⟩,⟨(R u89 Z1299 89),Z5688,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2140,Z6588,Z2140,Z2140⟩,⟨(R Z3047 u115 115),(R (R Z7269 u58 58) u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z648,Z4911,Z648,Z648⟩,⟨(R u89 Z1499 89),Z5872,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2315,(R Z6757 u74 74),Z2315,Z2315⟩,⟨Z3255,(R Z7402 u18 18),Z3255,Z3255⟩⟩,⟨⟨Z921,Z5133,Z921,Z921⟩,⟨(R u96 Z1648 96),Z6136,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),Z6868,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3519,(R (R Z7557 u18 18) u54 54),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3632,(R Z7600 u54 54),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1016,Z5184,Z1016,Z1016⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6198 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 Z2671 116),(R Z6950 u18 18),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨Z1184,Z5499,Z1184,Z1184⟩,⟨Z2021,(R (R Z6392 u18 18) u58 58),Z2021,Z2021⟩,⟨Z2870,(R (R Z7164 u54 54) u58 58),Z2870,Z2870⟩⟩,⟨⟨Z519,Z4758,Z519,Z519⟩,⟨Z1385,Z5745,Z1385,Z1385⟩,⟨Z2225,(R Z6642 u58 58),Z2225,Z2225⟩,⟨Z3132,(R Z7311 u18 18),Z3132,Z3132⟩⟩,⟨⟨Z679,Z5014,Z679,Z679⟩,⟨(R u32 Z1532 32),Z5998,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),Z6785,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,Z7454,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z178,Z3708,(R Z7626 u54 54),Z178⟩,⟨Z1042,Z5234,Z1042,Z1042⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6262,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z6973,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z329,Z4160,Z329,Z329⟩,⟨Z1201,Z5549,Z1201,Z1201⟩,⟨(R u48 Z2050 48),Z6436,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2976,(R (R Z7206 u18 18) u74 74),Z2976,Z2976⟩⟩,⟨⟨(R Z559 u67 67),Z4821,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1411,Z5823,Z1411,Z1411⟩,⟨Z2242,(R Z6706 u58 58),Z2242,Z2242⟩,⟨Z3158,Z7331,Z3158,Z3158⟩⟩,⟨⟨Z737,Z5063,Z737,Z737⟩,⟨(R u32 Z1575 32),Z6042,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),Z6810,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,(R Z7499 u18 18),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3825,(R Z7681 u54 54),(R u65 Z225 65)⟩,⟨(R Z1119 u54 54),Z5272,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1948 u54 54),Z6302,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2783 u114 114),(R Z7063 u54 54),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z366,Z4500,Z366,Z366⟩,⟨(R u96 Z1242 96),Z5586,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6484 u58 58),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R Z7226 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z616,Z4882,Z616,Z616⟩,⟨(R u96 Z1452 96),Z5849,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),Z6735,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,Z7373,Z3211,Z3211⟩⟩,⟨⟨Z774,Z5101,Z774,Z774⟩,⟨(R u96 Z1608 96),(R Z6102 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),Z6852,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3452,(R Z7538 u18 18),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3861,(R (R Z7809 u54 54) u58 58),(R (R Z270 u2 2) u5 5)⟩,⟨Z1141,Z5342,Z1141,Z1141⟩,⟨Z1980,Z6348,Z1980,Z1980⟩,⟨Z2827,Z7100,Z2827,Z2827⟩⟩,⟨⟨Z405,Z4676,Z405,Z405⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5706,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2168,Z6596,Z2168,Z2168⟩,⟨(R Z3075 u58 58),(R (R Z7285 u54 54) u74 74),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R u89 Z1503 89),(R Z5934 u54 54),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2331,(R Z6762 u74 74),Z2331,Z2331⟩,⟨Z3260,(R Z7407 u18 18),Z3260,Z3260⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5141,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),(R Z6150 u54 54),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),(R Z6882 u58 58),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3525,(R (R Z7561 u18 18) u58 58),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3663,Z7604,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1021,Z5191,Z1021,Z1021⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6224 u58 58) u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z6956 u18 18) u58 58),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z297,Z3886,Z297,Z297⟩,⟨Z1188,Z5508,Z1188,Z1188⟩,⟨Z2025,(R Z6400 u18 18),Z2025,Z2025⟩,⟨(R u116 Z2879 116),(R Z7176 u74 74),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R u3 Z529 3),Z4769,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1394,Z5751,Z1394,Z1394⟩,⟨Z2229,(R Z6676 u54 54),Z2229,Z2229⟩,⟨Z3140,(R Z7316 u18 18),Z3140,Z3140⟩⟩,⟨⟨Z697,Z5028,Z697,Z697⟩,⟨(R u96 Z1546 96),(R Z6012 u54 54),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),(R Z6793 u18 18),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R Z7463 u54 54),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z182,Z3758,Z7652,Z182⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5247,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1905,(R Z6276 u54 54),Z1905,Z1905⟩,⟨Z2762,Z7001,Z2762,Z2762⟩⟩,⟨⟨Z336,Z4232,Z336,Z336⟩,⟨(R u32 Z1210 32),Z5561,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),Z6444,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,(R (R Z7211 u18 18) u74 74),Z2985,Z2985⟩⟩,⟨⟨(R Z564 u67 67),Z4837,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1420 32),Z5828,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),(R Z6714 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),(R Z7338 u54 54),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z747,Z5067,Z747,Z747⟩,⟨(R u32 Z1580 32),Z6054,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),(R Z6815 u58 58),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,(R Z7505 u18 18),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3829,(R Z7773 u58 58),(R u65 Z232 65)⟩,⟨Z1125,Z5288,Z1125,Z1125⟩,⟨Z1959,Z6320,Z1959,Z1959⟩,⟨Z2795,(R Z7082 u18 18),Z2795,Z2795⟩⟩,⟨⟨Z378,Z4568,Z378,Z378⟩,⟨(R u89 Z1281 89),Z5649,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2116,Z6492,Z2116,Z2116⟩,⟨Z3026,(R (R Z7235 u58 58) u74 74),Z3026,Z3026⟩⟩,⟨⟨Z622,Z4893,Z622,Z622⟩,⟨Z1466,Z5856,Z1466,Z1466⟩,⟨Z2305,(R Z6743 u54 54),Z2305,Z2305⟩,⟨Z3228,Z7382,Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5106,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1633 32),Z6110,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2437 112),Z6856,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3462,(R (R Z7543 u18 18) u58 58),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1147,Z5375,Z1147,Z1147⟩,⟨Z1996,(R Z6356 u18 18),Z1996,Z1996⟩,⟨(R Z2834 u115 115),Z7105,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4716,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1335 89),Z5723,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6604,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R u116 Z3087 116),(R Z7293 u18 18),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z660,Z4932,Z660,Z660⟩,⟨Z1507,Z5954,Z1507,Z1507⟩,⟨Z2336,Z6766,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7411,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z941,Z5146,Z941,Z941⟩,⟨(R u96 Z1656 96),(R Z6158 u58 58),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),(R Z6910 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3536,(R (R Z7565 u18 18) u58 58),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34622 ok34622)
