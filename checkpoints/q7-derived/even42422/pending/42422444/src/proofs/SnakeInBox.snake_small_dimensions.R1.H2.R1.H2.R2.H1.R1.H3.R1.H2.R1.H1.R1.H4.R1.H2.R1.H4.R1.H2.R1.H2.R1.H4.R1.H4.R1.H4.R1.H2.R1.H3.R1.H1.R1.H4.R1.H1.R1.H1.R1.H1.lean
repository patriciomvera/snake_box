import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s42130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 1098960780235522070) (lf 57349)) (node (lf 3557138469) (lf 963865988708352046) (lf 3557138469) (lf 3557138469)) (node (lf 499745) (lf 6715425577628246376478) (lf 499745) (lf 499745)) (node (lf 761945) (lf 747672307484622856) (lf 761945) (lf 761945))) (node (node (lf 95118293082253) (lf 3473729) (lf 16778215450) (lf 95118293082253)) (node (lf 12684992653) (lf 1080980469741125716) (lf 12684992653) (lf 12684992653)) (node (lf 61028197523471) (lf 6863008549512073887796) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 9395535884) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46732801155093) (lf 3424633) (lf 891803990382493734) (lf 46732801155093)) (node (lf 31339638579237) (lf 6346382606463792283672) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916693) (lf 9298140915524447191126) (lf 14295916693) (lf 14295916693)) (node (lf 140204444672183) (lf 8781397854696597929998) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969822190145161560200) (lf 783715955829489692) (lf 1098993765584617522) (lf 7969822190145161560200)) (node (lf 1531963) (lf 9371900836136794882072) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 115454224252961) (lf 1794139) (lf 1794139)) (node (lf 140204578889967) (lf 81370840186900) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 9076743922658138800150) (lf 2617319431)) (node (lf 1035927981531652258) (lf 1135006073083625524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9445588753034933305504) (lf 8043699237328807100446) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 8781397851398063046664) (lf 1712289) (lf 1712289))) (node (node (lf 43433863667727) (lf 3359055) (lf 945847186716147748) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 1135043456478969976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 9371873829932193398836) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 115458116829196) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 3539325) (lf 135251071254566) (lf 117110136316053)) (node (lf 1499191) (lf 7379409281792660979736) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 78067741761550) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554777) (lf 115458251046926) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129237069837) (lf 810737553727979550) (lf 8781596043866528170054) (lf 51129237069837)) (node (lf 1126004373065261226) (lf 8043492070646436053020) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1810525) (lf 16778215457) (lf 1810525) (lf 1810525)) (node (lf 1056889) (lf 9002956945263654748180) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001391241) (lf 3195179) (lf 137447141048346) (lf 92919001391241)) (node (lf 828759099802173576) (lf 954865386523361338) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023060679) (lf 6862999537914772619308) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 115457848393736) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837190414786698) (lf 3408215) (lf 115454224252964) (lf 927837190414786698)) (node (lf 8781505959783715651750) (lf 6420169578360718196752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 8043708257722201391158) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 9002677718788222386190) (lf 16846315731) (lf 16846315731))) (node (node (lf 84023517546408279848181766) (lf 837759150552727568) (lf 108863060230186) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 6862972505321892069400) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 1107967980363235350) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936633724986) (lf 6272568606372032331796) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 52228882915351) (lf 819747502097350696) (lf 135256305746036) (lf 52228882915351)) (node (lf 12685107373) (lf 7527109337371195686940) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 639585915622244360) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 765694402843934742) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11476770955) (lf 3309875) (lf 108856349179930) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 954875282128011340) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119310502125705) (lf 9371900847131911159852) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980467917) (lf 8781289767206029213708) (lf 16980467917) (lf 16980467917))) (node (node (lf 97316510998665) (lf 3285391) (lf 16509747236) (lf 97316510998665)) (node (lf 11879702697) (lf 8043492064049366286352) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970819895442) (lf 9371927876426256826426) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104664330421) (lf 9529671694) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13745439023113) (lf 810737553325326360) (lf 1125993373519118378) (lf 13745439023113)) (node (lf 3825639449) (lf 7896044216647034552344) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 134148203511841) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 81370840072212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270365) (lf 900814494413422636) (lf 270365) (lf 270365)) (node (lf 8523341879) (lf 9150566931048665137180) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 81372987424776) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 9076545764274534137878) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3293467) (lf 891795196571336726) (lf 1204363)) (node (lf 1368103) (lf 1135002774548742190) (lf 1368103) (lf 1368103)) (node (lf 401441) (lf 6863008537417445982238) (lf 401441) (lf 401441)) (node (lf 729169) (lf 9127100424) (lf 729169) (lf 729169))) (node (node (lf 774704907479523466) (lf 3211591) (lf 135247849914394) (lf 774704907479523466)) (node (lf 26941189349391) (lf 981902377450422358) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967751) (lf 9297978767246163886132) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735759) (lf 1098955282677268492) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801122309) (lf 3539321) (lf 1071947978161668134) (lf 46732801122309)) (node (lf 29140480991253) (lf 7600761203478323494936) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 630578723279699976) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310421687) (lf 8781415869095107444750) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 32437673615371) (lf 900809546141335580) (lf 135247849914418) (lf 32437673615371)) (node (lf 34638576050203) (lf 9298140881439586730008) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 13288128545) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578824383) (lf 108861583835156) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 9003083047152732979222) (lf 4764852231)) (node (lf 22542605918217) (lf 918834390481076278) (lf 22542605918217) (lf 22542605918217)) (node (lf 1736904) (lf 9371900839435329765406) (lf 1736904) (lf 1736904)) (node (lf 1892515) (lf 765686706799460360) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365067) (lf 3539279) (lf 1107976775717404708) (lf 87420906365067)) (node (lf 131403519221927) (lf 5829855753602429288464) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465169) (lf 9371900851529957670964) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 135249326424076) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 954862087250813074) (lf 3441023) (lf 1071947978162110502) (lf 954862087250813074)) (node (lf 34638307680295) (lf 7895918115857467949080) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215052822) (lf 78072305164302) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284696) (lf 135249460641806) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663781805736280076) (lf 918823944785068062) (lf 14093713490) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 9371657643955939688476) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 130849266532385) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 9003083046053221351444) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92369178460297) (lf 3326251) (lf 945847186716147738) (lf 92369178460297)) (node (lf 828759099802173576) (lf 1116994973108994106) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 126458200129735) (lf 9297969755648862617644) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121032745) (lf 135249057988616) (lf 8121032745) (lf 8121032745))) (node (node (lf 9346855575561) (lf 3359067) (lf 137447141163044) (lf 9346855575561)) (node (lf 1450033) (lf 7822122127965194256400) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 9298122883533751631926) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 6272568603073497448462) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118208171548823) (lf 954852740864573456) (lf 9224263843047671382058) (lf 118208171548823)) (node (lf 855785096552431766) (lf 8043564126041450856472) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9076798002144061571270) (lf 108860308766746) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067032763) (lf 675621314945531924) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798358) (lf 927833893154439208) (lf 1126015363751673938) (lf 86441664369572614550798358)) (node (lf 12685058205) (lf 9150422815860589019164) (lf 12685058205) (lf 12685058205)) (node (lf 9298154428528259072156) (lf 639585917232857096) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3547567) (lf 945838390623109142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740152582155) (lf 3506485) (lf 134148203626522) (lf 24740152582155)) (node (lf 1417261) (lf 1117004868713644108) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 7896017207143898185774) (lf 1679437) (lf 1679437)) (node (lf 16980222125) (lf 6272559594774731063308) (lf 16980222125) (lf 16980222125))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 1098993765584617508) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 9297978747454954586128) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 9372081006510169096264) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135041812513849524) (lf 747675606019506190) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252200188107194376) (lf 918823944382414872) (lf 13288128562) (lf 84628054252200188107194376)) (node (lf 8120639513) (lf 9371783742546483036184) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 141304022384676) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 1125981278890655764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319069) (lf 963864889196724268) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 6420223629252828135454) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 9002677715489687502856) (lf 14967038159) (lf 14967038159)) (node (lf 3277077) (lf 93468555034646) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 872488965) (lf 3473693) (lf 115458787917846) (lf 872488965)) (node (lf 1324083581899038726) (lf 900818892459933748) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1564849) (lf 7527109338470707314718) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 1098953083654012936) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453732493) (lf 3342663) (lf 1126030756914511898) (lf 918828892453732493)) (node (lf 25841409253391) (lf 1144031964036055126) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439662223) (lf 8043618184630142189620) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452463) (lf 765688909446594572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981059645553156100) (lf 3277179) (lf 7748524314949199642662) (lf 10182981059645553156100)) (node (lf 93091568025198314593337364) (lf 9150287705672744402968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 639588115115261964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150697582724241866934) (lf 78072305303566) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10404224882845128286218) (lf 963859940924637212) (lf 1108019656671526962) (lf 10404224882845128286218)) (node (lf 67623924949019) (lf 6346391615862070296604) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 1126008766681628705) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204310257855) (lf 115458653700116) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1122313) (lf 3326247) (lf 9224480004834669281302) (lf 1122313)) (node (lf 26940786647049) (lf 981884785264377910) (lf 26940786647049) (lf 26940786647049)) (node (lf 43435608825863) (lf 9150566932148176764958) (lf 43435608825863) (lf 43435608825863)) (node (lf 958569) (lf 9127215112) (lf 958569) (lf 958569))) (node (node (lf 113810124972175) (lf 3293523) (lf 945849385739436068) (lf 113810124972175)) (node (lf 131403384971431) (lf 6641512492847125954576) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965257) (lf 9298140896832749518900) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 1098955282677825548) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 30238650343447) (lf 734170311808974864) (lf 9076897053841562697766) (lf 30238650343447)) (node (lf 65424633258023) (lf 9297870665461944008728) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 88520618557460) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410180837560) (lf 1071934784022577166) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 121508719730837) (lf 981874339568369694) (lf 137453047332946) (lf 121508719730837)) (node (lf 8389107771) (lf 9297933718055750565916) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 1126034055449444385) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 747680004065935382) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3506477) (lf 93461844148250) (lf 1138699)) (node (lf 1342097980676988938) (lf 954873083104755784) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 57729259986953) (lf 9297996777246626889772) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1107960283043528712) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072136) (lf 3408225) (lf 1071965570347876388) (lf 82209907429036952849072136)) (node (lf 7583703087) (lf 6198817656675055681552) (lf 7583703087) (lf 7583703087)) (node (lf 185823237144659) (lf 8043708259921224646714) (lf 185823237144659) (lf 185823237144659)) (node (lf 7852433461) (lf 7748308128972945932302) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 1116982327450206224) (lf 134151828045866) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 7896017195049270280216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 6979592218) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501134010) (lf 81366276587540) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 122606218043535) (lf 1080956280485314600) (lf 9076897093423981297774) (lf 122606218043535)) (node (lf 16980091037) (lf 7822347314543632957468) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 9002650693891923230728) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 1107967979624366102) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217805837) (lf 3359035) (lf 945864778902454298) (lf 42334217805837)) (node (lf 11068316686594672508964) (lf 963883580894396494) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1712333) (lf 8043618181331607306286) (lf 1712333) (lf 1712333)) (node (lf 138554170245292) (lf 666609717644263436) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 14161191059) (lf 3539313) (lf 134148204068900) (lf 14161191059)) (node (lf 16174686353) (lf 7822347307946563190800) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230484) (lf 9298122896727891165262) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827109511223) (lf 78072305188878) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 101715094462601) (lf 981874339165716504) (lf 1126008766681628722) (lf 101715094462601)) (node (lf 16711622839) (lf 9371846792941266337816) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 1071947978161569825) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 9076545763175022510100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400995) (lf 1144008874291871788) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 9297933719155262193694) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 675614714251886600) (lf 14966972575) (lf 14966972575)) (node (lf 3277079) (lf 9002776802378071228438) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 2483134469) (lf 3408159) (lf 135249997512726) (lf 2483134469)) (node (lf 127005875314855) (lf 963869287243235380) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548449) (lf 8855274911780210950174) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 7305658325498614562824) (lf 1810649) (lf 1810649))) (node (node (lf 43433863553039) (lf 3539273) (lf 765703198936973348) (lf 43433863553039)) (node (lf 61026049777679) (lf 1144034163059310682) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480378695822) (lf 9371846808334429126708) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8855513644349823500462) (lf 1098955282677383180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339626131) (lf 3416479) (lf 115459861659686) (lf 99516339626131)) (node (lf 134153036562613) (lf 6346391613663047041048) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003847) (lf 1125988426924900364) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295481) (lf 7748524301755060109326) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1286173) (lf 1144003926019784732) (lf 130855172161606) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 7379409283991684235292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967399051474) (lf 2105448) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099197104318) (lf 135249863294996) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40134926016521) (lf 3457321) (lf 294938) (lf 40134926016521)) (node (lf 89464347826477860678582280) (lf 1144014371850010678) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1468216364308684806) (lf 8043618178033072422952) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16040911047) (lf 1098953083654127624) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198697611) (lf 3424597) (lf 1107978974740693028) (lf 113811198697611)) (node (lf 131404458746023) (lf 8855121781696298680336) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448521) (lf 9150422830154240180278) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 666610812592488462) (lf 16846332147) (lf 16846332147))) (node (node (lf 47830836371463) (lf 774708755769425936) (lf 93465468092458) (lf 47830836371463)) (node (lf 93696104730989123407757334) (lf 7895981166252251250712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609976631447) (lf 1125988427461771284) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 9076870019049658892302) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990895282853224588) (lf 1144003926154002462) (lf 16778215528) (lf 990895282853224588)) (node (lf 4094009373) (lf 9297969746852769595420) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 630578717978099720) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 1071939182068449302) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1812062219) (lf 3522863) (lf 93465468026906) (lf 1812062219)) (node (lf 96218878664843) (lf 1117002669690388552) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027399367) (lf 9298086849239174463532) (lf 14027399367) (lf 14027399367)) (node (lf 16846282987) (lf 639588116256112652) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059469) (lf 3514795) (lf 14093533220) (lf 114908697059469)) (node (lf 3288670225) (lf 6862900443329807499280) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 8043744288718243676218) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576181) (lf 78067741704206) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386017198226) (lf 734173610880778264) (lf 9076743933653255077930) (lf 963870386017198226)) (node (lf 3825655849) (lf 7896026202248525037592) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 3355738145) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 81367216193556) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609742) (lf 783720904101576748) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228341791) (lf 9298113862040845713436) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 666607514057605128) (lf 6376054815) (lf 6376054815)) (node (lf 3293455) (lf 7748380190965030502422) (lf 3293455) (lf 3293455)))) (node (node (node (lf 95117487743115) (lf 3350935) (lf 851994) (lf 95117487743115)) (node (lf 103915460059277) (lf 1135020366734786638) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832738445) (lf 9298113871936450363438) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574767) (lf 675616912335618060) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 3309943) (lf 1108016358136594468) (lf 29139004497941)) (node (lf 168228903354419) (lf 9371927853336512643088) (lf 168228903354419) (lf 168228903354419)) (node (lf 14832804051) (lf 9371909876321398472788) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537855774774) (lf 1125977980355772430) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119307280490633) (lf 1144003925751349272) (lf 16375513138) (lf 119307280490633)) (node (lf 12416524441) (lf 9371873814539030609944) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 93467145814058) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634747966) (lf 9002776801278559600660) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 29139809902597) (lf 900815593925050414) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325167) (lf 7527055295275178770462) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 9002686722688942260232) (lf 778329) (lf 778329)) (node (lf 3408153) (lf 10066739222) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90117) (lf 3162395) (lf 1107967979624480790) (lf 90117)) (node (lf 3020201989) (lf 981880387217866798) (lf 3020201989) (lf 3020201989)) (node (lf 466993) (lf 6862999530218191224862) (lf 466993) (lf 466993)) (node (lf 761937) (lf 765686706262540296) (lf 761937) (lf 761937))) (node (node (lf 112710479126669) (lf 3506497) (lf 1071972167417741338) (lf 112710479126669)) (node (lf 846773498580123788) (lf 1117009266760155220) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12322920488879407095878) (lf 7379517383576880857140) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 132507192090831) (lf 945832893064970252) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29139004465157) (lf 3449251) (lf 11140481062) (lf 29139004465157)) (node (lf 33538661834789) (lf 6420169582758764707864) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319253) (lf 9372081014206750490710) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775440087) (lf 9002758783581515202574) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 32437673631771) (lf 810737553593761820) (lf 1108000964973576242) (lf 32437673631771)) (node (lf 33539064487979) (lf 8043744270026546003992) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978131) (lf 10805379122) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578889951) (lf 1071938082557018132) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 1071939182069088278) (lf 4764803079)) (node (lf 1384489) (lf 1144013272338382900) (lf 1384489) (lf 1384489)) (node (lf 14295867593) (lf 8043708244528061857822) (lf 14295867593) (lf 14295867593)) (node (lf 9445732885817342951584) (lf 9002758780282980319240) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81604190059559036492267526) (lf 3408207) (lf 91266444738596) (lf 81604190059559036492267526)) (node (lf 97318524510375) (lf 1144050655733727352) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465229) (lf 7896161325630509187124) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323209296) (lf 9396092940) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 117110136348821) (lf 3359103) (lf 137450094542886) (lf 117110136348821)) (node (lf 31339772796967) (lf 7526983234382605828120) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 78073982910478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554745) (lf 9530310670) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384569883) (lf 819744752982736926) (lf 9076743949046417866822) (lf 51131384569883)) (node (lf 137451705696443) (lf 8855148809891132719132) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869909) (lf 16778535034) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 1071938082557460500) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187435657) (lf 3244331) (lf 91262820859930) (lf 110511187435657)) (node (lf 101166882300070) (lf 963872585778118714) (lf 101166882300070) (lf 101166882300070)) (node (lf 1035945575865450695) (lf 7822230229749414133804) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1108016365720617126) (lf 9127657480) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927837191354318991) (lf 3424599) (lf 6979731492) (lf 927837191354318991)) (node (lf 8781442908838841073806) (lf 6862891436130552741904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 9298086854736732602422) (lf 14027432081) (lf 14027432081)) (node (lf 1126035163149394130) (lf 675618011176157198) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10256777044239291965446) (lf 900809545336029200) (lf 7748524317148222898218) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 7379481339386699038744) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 2416189466) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140443) (lf 7305586274501646270484) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52228882915343) (lf 837761900606865448) (lf 137455329034356) (lf 52228882915343)) (node (lf 12685107357) (lf 7822257242551085383708) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 639585916293333000) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 82466727821334) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11476787339) (lf 3326259) (lf 409626) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 963882481382768716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 9298122878036193493036) (lf 14027399305) (lf 14027399305)) (node (lf 16980517069) (lf 9002650696090946486284) (lf 16980517069) (lf 16980517069))) (node (node (lf 114908697043081) (lf 3309935) (lf 16778215460) (lf 114908697043081)) (node (lf 11879702673) (lf 8855148803294062952464) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970954113170) (lf 7896161336625625464904) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1135043461982863572) (lf 78072305106958) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 84626873552489231146975240) (lf 819744752580083736) (lf 9003083058147849257002) (lf 84626873552489231146975240)) (node (lf 8120639541) (lf 8043618169236979400728) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 135247849357345) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 1071938082556903444) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270361) (lf 918828892922937388) (lf 270361) (lf 270361)) (node (lf 4228243487) (lf 9298140883638609985564) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 7748299118475156291592) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 9224119716864478986262) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 9002902903167637831702) (lf 1335435)) (node (lf 30239724216359) (lf 1144009973803499566) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 7822239229252087496734) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729121) (lf 945830694041714696) (lf 729121) (lf 729121))) (node (node (lf 918820095555379338) (lf 3227975) (lf 137447141605402) (lf 918820095555379338)) (node (lf 26941189316623) (lf 1080981569252753494) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 7379535397975390371892) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735727) (lf 1107962482066227212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182836931263069331460) (lf 3187075) (lf 1098969576328544294) (lf 10182836931263069331460)) (node (lf 64324987412517) (lf 7895909108658213191704) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482325) (lf 74769206878216) (lf 16443482325) (lf 16443482325)) (node (lf 140204310192311) (lf 9002776797980024717326) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029859659787) (lf 918823944650850332) (lf 137447141605426) (lf 50029859659787)) (node (lf 67624193450027) (lf 9371927857734559154200) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626341195803) (lf 945864778902454305) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578693311) (lf 7748524305053594992660) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 9076870023447705403414) (lf 2617434119)) (node (lf 57727112241189) (lf 927841589735833654) (lf 57727112241189) (lf 57727112241189)) (node (lf 1736908) (lf 8043744273325080887326) (lf 1736908) (lf 1736908)) (node (lf 1925283) (lf 93467615510536) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387275) (lf 3195219) (lf 93461844148260) (lf 96216999387275)) (node (lf 131403519221903) (lf 6198790635077291409424) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448841) (lf 8043744285419708792884) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161131920359472) (lf 137448349712396) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 954862087519248530) (lf 3473791) (lf 1098969576328986662) (lf 954862087519248530)) (node (lf 34638307680279) (lf 8043492068447412797464) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748167) (lf 1071934784021995534) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284664) (lf 137448483930126) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736230924) (lf 927831144039825438) (lf 130855977467986) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 8043537106642709839900) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 135247849914401) (lf 6241820749) (lf 6241820749)) (node (lf 2105585) (lf 9076870022348193775636) (lf 2105585) (lf 2105585)))) (node (node (node (lf 109961364504713) (lf 3375405) (lf 1098969576328445978) (lf 109961364504713)) (node (lf 101166882300040) (lf 1135009371618508858) (lf 101166882300040) (lf 101166882300040)) (node (lf 126458200178887) (lf 9371756731943835041836) (lf 126458200178887) (lf 126458200178887)) (node (lf 66528037642313) (lf 137448081276936) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82208726765350394861289480) (lf 3391835) (lf 13288128548) (lf 82208726765350394861289480)) (node (lf 3288719405) (lf 7895909104260166680592) (lf 3288719405) (lf 3288719405)) (node (lf 8855378520966094717072) (lf 9298140897932261146678) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528305913909) (lf 675618012786769934) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782161559) (lf 963859940119330832) (lf 115460130095146) (lf 118209782161559)) (node (lf 1107989974287311014) (lf 9297942723055982067736) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8191327264458147414166) (lf 270362) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578791643) (lf 8781325800401094754324) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 86441664369572614550798350) (lf 954855490918711336) (lf 9076870056433054236754) (lf 86441664369572614550798350)) (node (lf 16980091061) (lf 9297996768450533867548) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 7305550239107557474312) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 82470351699990) (lf 3178761) (lf 3178761)))) (node (node (node (lf 24740957921293) (lf 3359031) (lf 135247849472026) (lf 24740957921293)) (node (lf 26941055131685) (lf 1135019267223158860) (lf 26941055131685) (lf 26941055131685)) (node (lf 182525104881741) (lf 8043591159733843034158) (lf 182525104881741) (lf 182525104881741)) (node (lf 138554573144268) (lf 666609714020384780) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 1108000964973576228) (lf 7674638256168252850312)) (node (lf 16174686381) (lf 8043618164838932889616) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632852) (lf 7896161338824648720460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982617780) (lf 765690004797423630) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84122774184073) (lf 927831143637172248) (lf 945864778902454322) (lf 84122774184073)) (node (lf 12416639157) (lf 7822320290746845429784) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 11140382753) (lf 14564384981) (lf 14564384981)) (node (lf 16980598973) (lf 747678908983590932) (lf 16980598973) (lf 16980598973))) (node (node (lf 1319065) (lf 981879287706239020) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 6862945487022662680606) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 9076464691784659927048) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 7748398205363540017174) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1409359877) (lf 3490077) (lf 10067181590) (lf 1409359877)) (node (lf 1324087979945549830) (lf 918833290969448500) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1564833) (lf 7600896314765679738910) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 1107960283042971656) (lf 1827033) (lf 1827033))) (node (node (lf 1171471) (lf 3424585) (lf 1108019656671526938) (lf 1171471)) (node (lf 61026049810471) (lf 1080983768276009050) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 9297996781644673400884) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773255855) (lf 891789696731332620) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 86321931657363) (lf 3309947) (lf 891803992664358950) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 9297861658262689251352) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 666609719321985036) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 1071934784022134798) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10404368998033204142090) (lf 981874339434151964) (lf 1126034055449444402) (lf 10404368998033204142090)) (node (lf 67623924883483) (lf 6420178592157042720796) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356819) (lf 14093533217) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099734106334) (lf 9932963860) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40133852209157) (lf 3375401) (lf 93461307228186) (lf 40133852209157)) (node (lf 57727112224777) (lf 1080963977066709046) (lf 57727112224777) (lf 57727112224777)) (node (lf 47833655336967) (lf 9298140884738121613342) (lf 47833655336967) (lf 47833655336967)) (node (lf 860197) (lf 945830694041829384) (lf 860197) (lf 860197))) (node (node (lf 113811198713999) (lf 3342675) (lf 93465468026916) (lf 113811198713999)) (node (lf 105015105904783) (lf 6862873421732043227152) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436416017) (lf 9371927873127721943092) (lf 5436416017) (lf 5436416017)) (node (lf 16174948529) (lf 1107962482066784268) (lf 16174948529) (lf 16174948529))) (node (node (lf 47830836387863) (lf 734172510832263184) (lf 891806189405749290) (lf 47830836387863)) (node (lf 65424633258007) (lf 9371657641756916432920) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 891794094777704468) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 1098956382189453326) (lf 2056315) (lf 2056315))) (node (node (lf 846764701413179532) (lf 1080953531370700830) (lf 15972810856) (lf 846764701413179532)) (node (lf 4094074925) (lf 9297942725255005323292) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 5460866824533992112136) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 765694402843852822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006739467) (lf 3359023) (lf 891806189405683738) (lf 1006739467)) (node (lf 1342104577746755594) (lf 963880282359513160) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 12101460473106039095304) (lf 9298059827641410191404) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1958123) (lf 9003083039456151584776) (lf 1958123) (lf 1958123))) (node (node (lf 82209907429036952849055752) (lf 3440993) (lf 1098987168514752548) (lf 82209907429036952849055752)) (node (lf 3288703017) (lf 6346391609265000529936) (lf 3288703017) (lf 3288703017)) (node (lf 185823505580115) (lf 7896161328929044070458) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028083) (lf 675618016410648590) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782210711) (lf 1134996725959720976) (lf 135251339690026) (lf 118209782210711)) (node (lf 1107989974220062870) (lf 9297969744653746339864) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 137447141023770) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034554964132026) (lf 81367216111636) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 855771900802154638) (lf 1116985077504344104) (lf 9224480053213180903534) (lf 855771900802154638)) (node (lf 1564735) (lf 9298086840443081441308) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 9076437670186895654920) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 747680004871340054) (lf 3244301) (lf 3244301)))) (node (node (node (lf 81000833945388945089052676) (lf 3391803) (lf 108858631045146) (lf 81000833945388945089052676)) (node (lf 11068316686594672508940) (lf 981897979403911246) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027432077) (lf 8043708253324154880046) (lf 14027432077) (lf 14027432077)) (node (lf 138554572898476) (lf 8781316788803793485836) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14161207443) (lf 3211639) (lf 135247849914404) (lf 14161207443)) (node (lf 32439284441139) (lf 7896161305839299887120) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368595) (lf 9372081009808703979598) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 1071934784022020110) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119307280507017) (lf 1080953530968047640) (lf 14093533234) (lf 119307280507017)) (node (lf 12416622761) (lf 7822347312344609701912) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 1098969576328445985) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 765693303869227028) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 810743601377476654) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 6641611579735509680158) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 82472499068936) (lf 17114587295) (lf 17114587295)) (node (lf 3293463) (lf 9076563778673043652630) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 2483200005) (lf 3440927) (lf 137449020801046) (lf 2483200005)) (node (lf 819750800968704162) (lf 981883685752750132) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1515697) (lf 9150422816960100646942) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 91268592222216) (lf 1810641) (lf 1810641))) (node (node (lf 25840603750411) (lf 3391821) (lf 91262820859940) (lf 25840603750411)) (node (lf 91277957943850287122169894) (lf 1117024659922944112) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416623758) (lf 7896134304032744914996) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9372026984762365821102) (lf 108861046964236) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108525670547) (lf 3441021) (lf 11140923430) (lf 117108525670547)) (node (lf 134152768102548) (lf 6420178589958019465240) (lf 134152768102548) (lf 134152768102548)) (node (lf 47834326425623) (lf 675618011645919246) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 891790798524825614) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 756694358199435294) (lf 134153707094086) (lf 15944730714125)) (node (lf 138001394393259) (lf 7600770212876601507868) (lf 138001394393259) (lf 138001394393259)) (node (lf 137453853442267) (lf 15972810785) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881518900173848766) (lf 137448886583316) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 40134926082057) (lf 3506473) (lf 115454224138266) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 900822190994817082) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1468220762355195910) (lf 7896161319033439420456) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040911015) (lf 108860778528776) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198828687) (lf 3490133) (lf 1125993373518610468) (lf 113811198828687)) (node (lf 131403384938639) (lf 9150269686876188377104) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 7822320307239519846454) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 666610813532012558) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 783715955024183312) (lf 1071950177184923690) (lf 47832447049751)) (node (lf 101717107859607) (lf 8043555118842196099096) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 82465788272662) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 9224443971639603740686) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615890572) (lf 774711505823563816) (lf 134156391448686) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 6863008536317934354460) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 76974940848136) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 1107967979624284182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885804043) (lf 3195187) (lf 1071950177184858138) (lf 2885804043)) (node (lf 102816082649227) (lf 1135017068199903304) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564270279) (lf 7896161321232462676012) (lf 14564270279) (lf 14564270279)) (node (lf 16040943787) (lf 7305550241306580729868) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015049) (lf 3539297) (lf 852004) (lf 97316511015049)) (node (lf 7583703081) (lf 7526983229984559317008) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970954121427) (lf 8855419042361449857082) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028053) (lf 747675606019424270) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386419859607) (lf 756694357796782104) (lf 9224317886243199926314) (lf 963870386419859607)) (node (lf 3825655833) (lf 8043600154838469885976) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 1318948) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 891794094777729044) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8191210140627843072142) (lf 810742501865848876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 9298122869240100470812) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 6124985639985762959368) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 747680008495218710) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112709673787531) (lf 3375425) (lf 15972810778) (lf 112709673787531)) (node (lf 12684992683) (lf 1144027565989544014) (lf 12684992683) (lf 12684992683)) (node (lf 1679501) (lf 9371900848231422787630) (lf 1679501) (lf 1679501)) (node (lf 62129856700463) (lf 82472767504396) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46731190542357) (lf 3342711) (lf 1108019656671526948) (lf 46731190542357)) (node (lf 168229171789875) (lf 9372080975723843518480) (lf 168229171789875) (lf 168229171789875)) (node (lf 134705007206611) (lf 9298140914424935563348) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775538359) (lf 747675606824828942) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 6789122479188201341064) (lf 734173611149213724) (lf 16509747250) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 7896161310237346398232) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 141298653085738) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 891794094777843732) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3557105701) (lf 918829992434565166) (lf 3557105701) (lf 3557105701)) (node (lf 17114325151) (lf 7822203200455068467230) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 9076473698983914684424) (lf 778321) (lf 778321)) (node (lf 3424537) (lf 945838390623223830) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3244315) (lf 108861718052886) (lf 90119)) (node (lf 3557072901) (lf 1080959579020197934) (lf 3557072901) (lf 3557072901)) (node (lf 466977) (lf 7896017198347805163550) (lf 466977) (lf 466977)) (node (lf 1056861) (lf 74770146426888) (lf 1056861) (lf 1056861))) (node (node (lf 112711552868493) (lf 3522881) (lf 1126015363751493658) (lf 112711552868493)) (node (lf 1433647) (lf 1135023665269669972) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407095822) (lf 7600878312461798129716) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 140203907735783) (lf 76972793561100) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190509573) (lf 3473785) (lf 945847186716246054) (lf 46731190509573)) (node (lf 33538661834773) (lf 6862891440528599253016) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443449557) (lf 9372081016405773746266) (lf 16443449557) (lf 16443449557)) (node (lf 136905775440055) (lf 765690005334343694) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 50029859676187) (lf 819744752848519196) (lf 130849266532402) (lf 50029859676187)) (node (lf 67624059232283) (lf 9298122867041077215256) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398278171) (lf 135247849472033) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578889919) (lf 1098959680723894292) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 1098960780235964438) (lf 1543626759)) (node (lf 26940786663461) (lf 837769597188259894) (lf 26940786663461) (lf 26940786663461)) (node (lf 14228750536) (lf 7896161313535881281566) (lf 14228750536) (lf 14228750536)) (node (lf 1925351) (lf 9076545756577952743432) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 3440975) (lf 1071947978161569828) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 1144052854756982908) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465225) (lf 8043735278220454035508) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161132323209264) (lf 130851279847436) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 810733705035423890) (lf 3383707) (lf 945847188192903206) (lf 810733705035423890)) (node (lf 31339772698647) (lf 7600770210677578252312) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 78068681285646) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775325369) (lf 130851414065166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85835946946058649289785356) (lf 837759151492251678) (lf 1107994367903989830) (lf 85835946946058649289785356)) (node (lf 137451571470506) (lf 9150296715071022415900) (lf 137451571470506) (lf 137451571470506)) (node (lf 6241869901) (lf 1098993765584617505) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 1098959680724336660) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261177481) (lf 3260715) (lf 891803990382395418) (lf 110512261177481)) (node (lf 96768366002312) (lf 981886984287633466) (lf 96768366002312) (lf 96768366002312)) (node (lf 117661570236615) (lf 7896017206044386557996) (lf 117661570236615) (lf 117661570236615)) (node (lf 8121098345) (lf 130851011411976) (lf 8121098345) (lf 8121098345))) (node (node (lf 927837191354310794) (lf 3473751) (lf 130849266090020) (lf 927837191354310794)) (node (lf 8781505959783715651726) (lf 7379400270195359711248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 7896161326730020814902) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 675618011847245838) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 918823943845543952) (lf 891806191687614506) (lf 100615582834835)) (node (lf 135802505322647) (lf 7600842268271616311320) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 8657453082) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204713140411) (lf 82473304375316) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 52231030431771) (lf 900812295390167080) (lf 137455463252086) (lf 52231030431771)) (node (lf 16980091067) (lf 8043618171436002656284) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 6124958618387998687240) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 891795194289356822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 93468018966667) (lf 3391797) (lf 115454224252954) (lf 93468018966667)) (node (lf 8633913990596238000266) (lf 981896879892283468) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564270217) (lf 9298140892434703007788) (lf 14564270217) (lf 14564270217)) (node (lf 16980517037) (lf 9076437672385918910476) (lf 16980517037) (lf 16980517037))) (node (node (lf 114910844559497) (lf 3342703) (lf 115455700910116) (lf 114910844559497)) (node (lf 16174686383) (lf 9297870661063897497616) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 9371900862525073948744) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863540) (lf 1071934784021938190) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84628054252200188107210772) (lf 837759151089598488) (lf 9076870034442821681194) (lf 84628054252200188107210772)) (node (lf 3825541145) (lf 8855274908481676066840) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 137447141048353) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 1098959680723779604) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270353) (lf 927836092177694764) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 9371927859933582409756) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 666607518621007880) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 765694403380854806) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335443) (lf 3391773) (lf 9076689879462610255894) (lf 1335443)) (node (lf 30239321546759) (lf 819754099167117364) (lf 30239321546759) (lf 30239321546759)) (node (lf 1564861) (lf 8043600158137004769310) (lf 1564861) (lf 1564861)) (node (lf 663585) (lf 74773770305544) (lf 663585) (lf 663585))) (node (node (lf 918828891648401546) (lf 3260743) (lf 1099009158747635738) (lf 918828891648401546)) (node (lf 61026184060967) (lf 1117010366271782998) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967695) (lf 7600896326860307644468) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191861423) (lf 9002758782482003574796) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10182981046451145187332) (lf 3219847) (lf 1107976775717503014) (lf 10182981046451145187332)) (node (lf 64324987412501) (lf 8043483061248158040088) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832803989) (lf 747672307484598280) (lf 14832803989) (lf 14832803989)) (node (lf 9372063017957968363734) (lf 9224137726864941989902) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 50031738740763) (lf 927831143905607708) (lf 1099009158747635762) (lf 50031738740763)) (node (lf 32439015923739) (lf 9372080980121890029592) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694811) (lf 108858631045153) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204310388959) (lf 891794097059708948) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 9224443976037650251798) (lf 4764917767)) (node (lf 57727649128487) (lf 954863187500105782) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 9298122870339612098590) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 765686710423339016) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431691) (lf 3227987) (lf 891806189405683748) (lf 113809185431691)) (node (lf 105015105904807) (lf 6346364587667236257808) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965261) (lf 9298122882434240004148) (lf 7583965261) (lf 7583965261)) (node (lf 16175194321) (lf 945832894541742092) (lf 16175194321) (lf 16175194321))) (node (node (lf 954862087519273109) (lf 3506559) (lf 1107976775717945382) (lf 954862087519273109)) (node (lf 65425170161715) (lf 8855148807692109463576) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804250415315) (lf 88520618442772) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 8781596013080202592270) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386137229) (lf 954852741804097566) (lf 134154512400466) (lf 103914386137229)) (node (lf 4094124077) (lf 6862963500321660567580) (lf 4094124077) (lf 4094124077)) (node (lf 8389369941) (lf 137449758998632) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 9076897043945958047764) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109962438246537) (lf 3440941) (lf 1107976775717404698) (lf 109962438246537)) (node (lf 1400875) (lf 1144016570873266234) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9297978762848117375020) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1071931485487693832) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907356971112272592904) (lf 3318163) (lf 945864778902454308) (lf 82209907356971112272592904)) (node (lf 3288719401) (lf 8043483056850111528976) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 9372080996614564446262) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 7305586271203111387150) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488019) (lf 981874338628845584) (lf 11409358890) (lf 100615985488019)) (node (lf 1107989974287310998) (lf 6715425574329711493144) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061571222) (lf 1318938) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578660539) (lf 9002686729286012026900) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550765582) (lf 963862690173468712) (lf 1099009158747635816) (lf 86441664369572614550765582)) (node (lf 12684992669) (lf 9371783744745506291740) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 78074452492296) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 1071939182068531222) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42333143965709) (lf 3424567) (lf 137447141163034) (lf 42333143965709)) (node (lf 33538124898341) (lf 1144026466477916236) (lf 33538124898341) (lf 33538124898341)) (node (lf 1495245659191222284) (lf 9297969756748374245422) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 138554573144236) (lf 81373255860236) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 1126015363751493668) (lf 7674638256168252833928)) (node (lf 11879653521) (lf 9297996761853464100880) (lf 11879653521) (lf 11879653521)) (node (lf 12544308436063486623764) (lf 7896161339924160348238) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 78068681310222) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 954852741401444376) (lf 108858631045170) (lf 101715094462613)) (node (lf 12416639145) (lf 7896107267041817853976) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 91266444738593) (lf 14564384969) (lf 14564384969)) (node (lf 16980549853) (lf 8781397857995132813332) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319057) (lf 1080958479508570156) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 6862963501421172195358) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 675614713312362504) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 765694407004733462) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 2483101701) (lf 3522845) (lf 130851950936086) (lf 2483101701)) (node (lf 1324087980348203014) (lf 927840490224205876) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1548473) (lf 7822257243650597011486) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 1125974681820889096) (lf 1827025) (lf 1827025))) (node (node (lf 25840603766799) (lf 3457353) (lf 1126034055449444378) (lf 25840603766799)) (node (lf 61027123585067) (lf 1117012565295038554) (lf 61027123585067) (lf 61027123585067)) (node (lf 131406606491791) (lf 7896107282434980642868) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762366017742) (lf 9395650572) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190675) (lf 3375485) (lf 9002902911963730853926) (lf 99516071190675)) (node (lf 134702859460757) (lf 9371648634557661675544) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 891789696731193356) (lf 65426915254295) (lf 65426915254295)) (node (lf 2039929) (lf 1098956382189010958) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930954) (lf 1116982328255512604) (lf 115462009143366) (lf 10404369013426366930954)) (node (lf 94905178124558541550665770) (lf 6641539521041959993372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967399051474) (lf 852001) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099734106302) (lf 130851816718356) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 22541666230281) (lf 3408169) (lf 3355738138) (lf 22541666230281)) (node (lf 57727649128457) (lf 1116992774085738550) (lf 57727649128457) (lf 57727649128457)) (node (lf 47834057990151) (lf 9371927861033094037534) (lf 47834057990151) (lf 47834057990151)) (node (lf 958501) (lf 74773770420232) (lf 958501) (lf 958501))) (node (node (lf 96217938911371) (lf 3375445) (lf 1071950177184858148) (lf 96217938911371)) (node (lf 131403384971407) (lf 7600743184681767469072) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 9372080995515052818484) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731607728) (lf 1125976880844701708) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447000599) (lf 734173610343907344) (lf 11408916522) (lf 47832447000599)) (node (lf 65424633159703) (lf 6862963498122637312024) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 10805739540) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 1107963581578412046) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 990879889489035404) (lf 1116982328389730334) (lf 16375513192) (lf 990879889489035404)) (node (lf 4094074909) (lf 6862999529118679597084) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 630578717038575624) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 82466727739414) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1812045835) (lf 3457327) (lf 11408850970) (lf 1812045835)) (node (lf 1342104577880973322) (lf 981894680869027912) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 99135754527527676485877768) (lf 7822347323339725979692) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2056427) (lf 639588115316588556) (lf 2056427) (lf 2056427))) (node (node (lf 79724190736521) (lf 3473761) (lf 1107994367903711268) (lf 79724190736521)) (node (lf 3288702993) (lf 6420178585559972954128) (lf 3288702993) (lf 3288702993)) (node (lf 185823505596499) (lf 8043735281518988918842) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641320661) (lf 8781325797102559870990) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 819742003801809042) (lf 1144003925214478352) (lf 137450362978346) (lf 819742003801809042)) (node (lf 1515577) (lf 9371756720948718764056) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 137447611514906) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 1098959680723697684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 999887088878010510) (lf 1134999476013858856) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4228341815) (lf 7896161312436369653788) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 5534689829625983565832) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535)))) (node (node (node (lf 81000834017453136196747268) (lf 3506491) (lf 1126008766681628698) (lf 81000834017453136196747268)) (node (lf 11068316686594672459788) (lf 1080977171206242382) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432077) (lf 7896161322331974303790) (lf 14027432077) (lf 14027432077)) (node (lf 1957999) (lf 9002677717688710758412) (lf 1957999) (lf 1957999))) (node (node (lf 115458788458643) (lf 3252619) (lf 137447141605412) (lf 115458788458643)) (node (lf 1378133375436881971) (lf 9298122862643030704144) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704738771155) (lf 8043744303011894837332) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975031351) (lf 1098956382188896270) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119309428007063) (lf 1116982327987077144) (lf 852018) (lf 119309428007063)) (node (lf 12416622745) (lf 7896134288639582126104) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 1125991174495322145) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 93468420816916) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 24741763391493) (lf 819750800632234030) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325175) (lf 6715398556030482104350) (lf 17114325175) (lf 17114325175)) (node (lf 9371950412022486253726) (lf 675614717875765256) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326231) (lf 9224137731262988501014) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1006706695) (lf 3473695) (lf 945838392099880982) (lf 1006706695)) (node (lf 1035923583082487970) (lf 1080962877555081268) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1515681) (lf 9297996769550045495326) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 7748380183268449107976) (lf 1777873) (lf 1777873))) (node (node (lf 43432789794827) (lf 3457357) (lf 891803990382395428) (lf 43432789794827)) (node (lf 91277957943850287122169870) (lf 1135039058432458864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065200782) (lf 8043708256622689763380) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 9372026984762097385646) (lf 891789699013197836) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516339658901) (lf 3473789) (lf 130853024677926) (lf 99516339658901)) (node (lf 134153036538004) (lf 6641539518842936737816) (lf 134153036538004) (lf 134153036538004)) (node (lf 65426781003799) (lf 78067540377614) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 8781541969884674048014) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537051025429) (lf 774708756708950046) (lf 135253218738246) (lf 33537051025429)) (node (lf 138001528610987) (lf 7822131141761518780444) (lf 138001528610987) (lf 138001528610987)) (node (lf 137453719216338) (lf 16375513121) (lf 137453719216338) (lf 137453719216338)) (node (lf 1056895) (lf 945837292588253204) (lf 1056895) (lf 1056895)))) (node (node (node (lf 79791760605864921497911300) (lf 3522857) (lf 134148203511834) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 918836589504331834) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762757849094) (lf 7895990184446622285868) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577781959) (lf 891787499989942280) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908618) (lf 3539285) (lf 108856349179940) (lf 783713206245908618)) (node (lf 131404458745999) (lf 9297843639466133225488) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 9298059833138968330294) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 81373390077966) (lf 16846348531) (lf 16846348531))) (node (node (lf 10256632915856673923078) (lf 810737552788455440) (lf 1098971775351799850) (lf 10256632915856673923078)) (node (lf 135802102669479) (lf 9297933715856727310360) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 945838390623084566) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936701104186) (lf 675621310382129172) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1302559) (lf 783718705078321192) (lf 135255903092846) (lf 1302559)) (node (lf 8389107741) (lf 7896026204447548293148) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 630578721601978376) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 1125982378402201622) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2885902347) (lf 3227955) (lf 1098971775351734298) (lf 2885902347)) (node (lf 129204361715851) (lf 1144024267454660680) (lf 129204361715851) (lf 129204361715851)) (node (lf 13490512009) (lf 8043735273822407524396) (lf 13490512009) (lf 13490512009)) (node (lf 16846250155) (lf 78074720927756) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059465) (lf 3211631) (lf 15972810788) (lf 114908697059465)) (node (lf 7583703057) (lf 7822131135164449013776) (lf 7583703057) (lf 7583703057)) (node (lf 981902380739747986) (lf 9150566947541339553850) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104933028021) (lf 765690004797341710) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386419851410) (lf 774708756306296856) (lf 1071950177185366058) (lf 963870386419851410)) (node (lf 8120639543) (lf 9297978751853001097240) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 2105380) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227619420) (lf 9932406804) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1318945) (lf 819749701120606252) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 9371909845535072895004) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 6272559592575707807752) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 8781397859094644441110) (lf 3408145) (lf 3408145)))) (node (node (node (lf 95118293049483) (lf 3408193) (lf 16375513114) (lf 95118293049483)) (node (lf 11611234445) (lf 963886879429279828) (lf 11611234445) (lf 11611234445)) (node (lf 14832738445) (lf 9298122879135705120814) (lf 14832738445) (lf 14832738445)) (node (lf 69826438094895) (lf 76968230076428) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 29138736029701) (lf 3375481) (lf 93469628776486) (lf 29138736029701)) (node (lf 168229171806259) (lf 5829873772398985314328) (lf 168229171806259) (lf 168229171806259)) (node (lf 121510330785941) (lf 9371927890719907987540) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204444672231) (lf 91268994875406) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7969822190145161576596) (lf 756694358065217564) (lf 16778215474) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 8043735262827291246616) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 11408850977) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186097745982) (lf 9932521492) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 2751766533) (lf 927837191689322542) (lf 2751766533) (lf 2751766533)) (node (lf 516145) (lf 8043564129339985739806) (lf 516145) (lf 516145)) (node (lf 1056863) (lf 74770146344968) (lf 1056863) (lf 1056863)) (node (lf 3473689) (lf 82470351814678) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 141837671120900) (lf 3277083) (lf 7748524306153106620438) (lf 141837671120900)) (node (lf 10773132750418941878276) (lf 1116988376039227438) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1056825) (lf 8043591150937750011934) (lf 1056825) (lf 1056825)) (node (lf 761889) (lf 891787497707962376) (lf 761889) (lf 761889))) (node (node (lf 112711552966797) (lf 3547567) (lf 130849266532378) (lf 112711552966797)) (node (lf 26941189349415) (lf 1144030864524427348) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 7896026217641687826484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 1071933684510392332) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 3506553) (lf 91266444836902) (lf 46732801187861)) (node (lf 64325524299827) (lf 7379400274593406222360) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564368533) (lf 10805583908) (lf 14564368533) (lf 14564368533)) (node (lf 136905775308983) (lf 93468018163726) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738724379) (lf 837759151358033948) (lf 134148204068914) (lf 50031738724379)) (node (lf 34638576115755) (lf 9371909843336049639448) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626206978075) (lf 137447141163041) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578824415) (lf 1125981278890770452) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 1107967979624923158) (lf 2617368583)) (node (lf 31338833174565) (lf 900819991971561526) (lf 31338833174565) (lf 31338833174565)) (node (lf 1671368) (lf 8043735266125826129950) (lf 1671368) (lf 1671368)) (node (lf 1990887) (lf 9224119709167897591816) (lf 1990887) (lf 1990887))) (node (node (lf 81605370723245044522893318) (lf 3457359) (lf 1098969576328445988) (lf 81605370723245044522893318)) (node (lf 97318524477583) (lf 5756068777307456864272) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965263) (lf 9298113875234985246772) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323012656) (lf 134149814779916) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 954848893111279762) (lf 3408255) (lf 9076743931454231822374) (lf 954848893111279762)) (node (lf 65424767508519) (lf 7822131139562495524888) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 9529729038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641107641) (lf 134149948997646) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663781805736280084) (lf 900809546275553310) (lf 1126008766681907270) (lf 85837127663781805736280084)) (node (lf 137451705688234) (lf 9297870667660967264284) (lf 137451705688234) (lf 137451705688234)) (node (lf 8389369947) (lf 1126015363751493665) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 1107966880113295380) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 11140382746) (lf 110512261243017)) (node (lf 101166412513416) (lf 1080966176089964602) (lf 101166412513416) (lf 101166412513416)) (node (lf 126457663258823) (lf 8043591158634331406380) (lf 126457663258823) (lf 126457663258823)) (node (lf 7584161833) (lf 134149546344456) (lf 7584161833) (lf 7584161833))) (node (node (lf 1187857) (lf 3539287) (lf 135247849472036) (lf 1187857)) (node (lf 8781505959233624260750) (lf 7600761199080276983824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027399313) (lf 9298113876334496874550) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 6124994650483552600078) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100615985504407) (lf 927831143100301328) (lf 9076689890457726533674) (lf 100615985504407)) (node (lf 135801968320663) (lf 7895990173451506008088) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 108856349040666) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067229371) (lf 7748308132271480815636) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 86440483642843358226989070) (lf 918826693899681832) (lf 1098993765584797778) (lf 86440483642843358226989070)) (node (lf 12685058221) (lf 8855274910680699322396) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 6272532570977943535624) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 10066624534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 3424565) (lf 6979731482) (lf 1155085)) (node (lf 8633913991695749628042) (lf 1080976071694614604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 972891882211819656) (lf 9372080991117006307372) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16174915757) (lf 666609713080860684) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674566190327676371080) (lf 3375473) (lf 1071972167417741348) (lf 7674566190327676371080)) (node (lf 11879686313) (lf 9297933711458680799248) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158293) (lf 9298122893429356281928) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004367540) (lf 1125977980355690510) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 84628054252200188107210760) (lf 900809545872900120) (lf 9224443987032766529578) (lf 84628054252200188107210760)) (node (lf 8120639529) (lf 9297996766251510611992) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 137449758998564) (lf 5973286937) (lf 5973286937)) (node (lf 16980599029) (lf 1107966880112738324) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319071) (lf 954857689941966892) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 9372080982320913285148) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 8781316786604770230280) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 7305676347593705472022) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 10872832138) (lf 3440925) (lf 9224263832052555104278) (lf 10872832138)) (node (lf 30239724199943) (lf 837768497676632116) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564857) (lf 9297978755151535980574) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 1071931485487136776) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828892453707914) (lf 3293511) (lf 1108016358136594458) (lf 918828892453707914)) (node (lf 34637770743847) (lf 1135024764781297750) (lf 34637770743847) (lf 34637770743847)) (node (lf 131406606491847) (lf 7896044232040197341236) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773485263) (lf 93467883945996) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981059645284720644) (lf 3244411) (lf 108862791794726) (lf 10182981059645284720644)) (node (lf 64324987297813) (lf 8855139800492854706200) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416725) (lf 74773770280968) (lf 16443416725) (lf 16443416725)) (node (lf 9372063017957968363702) (lf 9529868302) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50031738707979) (lf 954852741669879836) (lf 1108016358136594482) (lf 50031738707979)) (node (lf 67623924949035) (lf 6198817663272125448220) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765696389844770185242) (lf 1098987168514752545) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 140204310388927) (lf 9002902902068126203924) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 9076897045045469675542) (lf 4765048839)) (node (lf 57727112241161) (lf 963870386754863158) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834058006599) (lf 8855419026968287068190) (lf 47834058006599) (lf 47834058006599)) (node (lf 133056612319394) (lf 9224137723566407106568) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 96217938927759) (lf 3277139) (lf 11408850980) (lf 96217938927759)) (node (lf 96218744414351) (lf 6420151563962208682000) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 9371909858729212428340) (lf 5436448785) (lf 5436448785)) (node (lf 16175194289) (lf 8781596011980690964492) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 3539327) (lf 9003083055948826001446) (lf 1237015)) (node (lf 30239992635415) (lf 9150296712871999160344) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 141297176576020) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 9076743918260092289038) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506572181645) (lf 963859941058854942) (lf 135254024044626) (lf 121506572181645)) (node (lf 4094124061) (lf 8043555121041219354652) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 1126030756914511905) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 9224470996535902896148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 109962438312073) (lf 3457325) (lf 1125991174495322138) (lf 109962438312073)) (node (lf 32438747504683) (lf 927851485340483656) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874311) (lf 8043618180232095678508) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 1098953083654569992) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849072140) (lf 3375457) (lf 108858631045156) (lf 82209907429036952849072140)) (node (lf 3288719377) (lf 9371648630159615164432) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 8043699252721969889338) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 82472901722126) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 1080953530431176720) (lf 130853293113386) (lf 118208171532435)) (node (lf 1107986675685179542) (lf 6862999526919656341528) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076770979996205891734) (lf 115454224113690) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034555501134042) (lf 9076473705580984451092) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 105014031999119) (lf 981877088682983464) (lf 1108016358136594536) (lf 105014031999119)) (node (lf 16980091053) (lf 8043699236229295472668) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 639585920856735752) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 1098960780235407382) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42334217707533) (lf 3522871) (lf 13288128538) (lf 42334217707533)) (node (lf 24741897609229) (lf 954876381639639118) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495245659191222284) (lf 7600896323561772761134) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 131957100478636) (lf 7748299120674179547148) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 10134659219) (lf 3506545) (lf 130849266532388) (lf 10134659219)) (node (lf 16174686377) (lf 9371783738148436525072) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262509879316) (lf 9371900865823608832078) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69827109511255) (lf 9529753614) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119307280507029) (lf 963859940656201752) (lf 1071965570347876402) (lf 119307280507029)) (node (lf 12416639129) (lf 9298059816646293913624) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 91268123000870) (lf 16711885015) (lf 16711885015)) (node (lf 16980549821) (lf 9002758786880050085908) (lf 16980549821) (lf 16980549821))) (node (node (lf 1368227) (lf 1116987276527599660) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 8043555122140730982430) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 6124994647185017716744) (lf 17114587343) (lf 17114587343)) (node (lf 3227927) (lf 8781415873493153955862) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1409392645) (lf 3359007) (lf 134150485868566) (lf 1409392645)) (node (lf 100617059377319) (lf 954862087988478004) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548465) (lf 8043618172535514284062) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 747672308289945608) (lf 1826977) (lf 1826977))) (node (node (lf 43432789811215) (lf 3490121) (lf 1126035154961088538) (lf 43432789811215)) (node (lf 61026049810447) (lf 1135026963804553306) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978771065200838) (lf 9298059832039456702516) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9372026984762366017710) (lf 76972793675788) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235091) (lf 3391869) (lf 9076689888258703278118) (lf 117108257235091)) (node (lf 103366442524820) (lf 6198817661073102192664) (lf 103366442524820) (lf 103366442524820)) (node (lf 52232641470535) (lf 76972793536524) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393833) (lf 108861181181966) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10404369013426501148682) (lf 1134996726765027356) (lf 13288407110) (lf 10404369013426501148682)) (node (lf 94905178124558541550665754) (lf 6862900449926877265948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122060556427474) (lf 1319016) (lf 122060556427474) (lf 122060556427474)) (node (lf 9445881521099733975230) (lf 134150351650836) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40133852274697) (lf 3424553) (lf 108856349065242) (lf 40133852274697)) (node (lf 89462576903014139050622984) (lf 1135007172595253302) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12027664488512367419398) (lf 9372080983420424912926) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16577847527) (lf 1071931485487251464) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955787) (lf 3391829) (lf 1098971775351734308) (lf 113810124955787)) (node (lf 105015105872015) (lf 8043465042451602014224) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 8043618185729653817398) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 9076897039547911536652) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 756694357259911184) (lf 945849385739501610) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 7822194189957278826520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068499) (lf 81370840047636) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 9003083042754686468110) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990895282853224596) (lf 1134996726899245086) (lf 16509747304) (lf 990895282853224596)) (node (lf 8389107765) (lf 8043591149838238384156) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 6124949611188743929864) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 10066542614) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2885787659) (lf 3506479) (lf 945849385739436058) (lf 2885787659)) (node (lf 102816082665643) (lf 1080973872671359048) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532535098593320968) (lf 7896134299634698403884) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1925291) (lf 6124958620587021942796) (lf 1925291) (lf 1925291))) (node (node (lf 97316511015053) (lf 3490145) (lf 1126008766681628708) (lf 97316511015053)) (node (lf 7583703085) (lf 6641539514444890226704) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 9298113878533520130106) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 9076473702282449567758) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963857191877664914) (lf 734172511369134104) (lf 945849387216158762) (lf 963857191877664914)) (node (lf 3825655861) (lf 7822239225953552613400) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 91262015537185) (lf 5973401685) (lf 5973401685)) (node (lf 9372076526007534436538) (lf 747678904554389524) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 999903581619609750) (lf 1144006675268616232) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228341807) (lf 8043735265026314502172) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 666607513386516488) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 91269531746326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 86321394720907) (lf 3522875) (lf 14093533210) (lf 86321394720907)) (node (lf 11879686315) (lf 1117005968225271886) (lf 11879686315) (lf 11879686315)) (node (lf 1810637) (lf 8043735274921919152174) (lf 1810637) (lf 1810637)) (node (lf 69826572574799) (lf 9224038646573628030988) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 3277175) (lf 1099009158747635748) (lf 1220629)) (node (lf 1378133375436881971) (lf 9371909838938003128336) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 119311307530389) (lf 9298122900026426048596) (lf 119311307530389) (lf 119311307530389)) (node (lf 1684412239320891446) (lf 1107963581577854990) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 101715094446217) (lf 1134996726496591896) (lf 15972810802) (lf 101715094446217)) (node (lf 16711622837) (lf 9298086838244058185752) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 93469293297706) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 8781415872393642328084) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3020234789) (lf 837765199141748782) (lf 3020234789) (lf 3020234789)) (node (lf 12819226783) (lf 6862972508620426952734) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 8781325793804024987656) (lf 778333) (lf 778333)) (node (lf 3375385) (lf 891795194289471510) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1543577607) (lf 3490079) (lf 8781596017478249103382) (lf 1543577607)) (node (lf 1035927981128999074) (lf 1116991674574110772) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1450145) (lf 9371783745845017919518) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 747672311913824264) (lf 1777825) (lf 1777825))) (node (node (lf 43433863536651) (lf 3490125) (lf 11140382756) (lf 43433863536651)) (node (lf 91277957943850287122137102) (lf 1144046257687216240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978770998018190) (lf 9298086853637220974644) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9372022478413690945710) (lf 9002902897670079692812) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108525703317) (lf 3506557) (lf 134151559610406) (lf 117108525703317)) (node (lf 1098981675520925844) (lf 6862900447727854010392) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 65427317907479) (lf 78073982828558) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955257345633878072) (lf 9076689875064563744782) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237069845) (lf 783715955963707422) (lf 137452242026566) (lf 51129237069845)) (node (lf 104466222637226) (lf 7895918118056491204636) (lf 104466222637226) (lf 104466222637226)) (node (lf 137453853434066) (lf 16375881844) (lf 137453853434066) (lf 137453853434066)) (node (lf 1056893) (lf 8781596016378737475604) (lf 1056893) (lf 1056893)))) (node (node (node (lf 79791760605869319544422404) (lf 3162411) (lf 135247849357338) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 927843788759089210) (lf 101716168335497) (lf 101716168335497)) (node (lf 127007486189767) (lf 9297942734051098345516) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 9002902895471056437256) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764490) (lf 3359063) (lf 409636) (lf 927828394321764490)) (node (lf 7010555477762724118670) (lf 5829873768000938803216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 7822347328837284118582) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 8781316789903305113614) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238889312262) (lf 819744752043212816) (lf 1107978974740758570) (lf 10256777044238889312262)) (node (lf 135802102669463) (lf 9371720692151699734552) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1107967979624341526) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702428837122097210) (lf 6124994653782087483412) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 17044242358287) (lf 810740302842593320) (lf 137454926381166) (lf 17044242358287)) (node (lf 12685107381) (lf 9297978754052024352796) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 5534662808028219293704) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 747680004066017302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3277107) (lf 1125993373518610458) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 927853684363739212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614601) (lf 9298113870836938735660) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980517099) (lf 639588119879991308) (lf 16980517099) (lf 16980517099))) (node (node (lf 114910844559503) (lf 3244399) (lf 16375513124) (lf 114910844559503)) (node (lf 11879702701) (lf 7895918111459421437968) (lf 11879702701) (lf 11879702701)) (node (lf 1089988771796639890) (lf 9298140900131284402234) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905641074869) (lf 78068681228302) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 783715955561054232) (lf 1107978974741200938) (lf 1253401)) (node (lf 3825639465) (lf 7600896311467144855576) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 10805379108) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619388) (lf 945837291111481364) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270367) (lf 837764099630121004) (lf 270367) (lf 270367)) (node (lf 4228309023) (lf 8855419025868775440412) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 666607514997129224) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 9002758787979561713686) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112710479093899) (lf 3440961) (lf 16509747226) (lf 112710479093899)) (node (lf 11879686285) (lf 981901277938794580) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 9298140893534214635566) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 9395453964) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 46730922074117) (lf 3408249) (lf 765703203097755686) (lf 46730922074117)) (node (lf 1482805) (lf 6198808653873847435288) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 9372081013107238862932) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672215) (lf 747675610448707598) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7969822190145161576584) (lf 774708756574732316) (lf 115455700910130) (lf 7969822190145161576584)) (node (lf 9150418326558640242840) (lf 9298113859841822457880) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9150562459341049888920) (lf 409633) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711701987074490430) (lf 945837291111596052) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 29140078338053) (lf 954858789453594670) (lf 29140078338053) (lf 29140078338053)) (node (lf 516129) (lf 9297942726354516951070) (lf 516129) (lf 516129)) (node (lf 778273) (lf 74773770223624) (lf 778273) (lf 778273)) (node (lf 3490073) (lf 1071939182068645910) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p42130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d2e329869ea69312ac2374bb183be128c05087e18c1e1f840e6487d876e1e7c1658bb110fa4cea9a3c18d0e720bcc83644538abe114a9a2c1e1075e061c0d353438cd210aa9a0c55d0266059299fc1e1077201ac0d5533d8832105c261808301d94cee3cf85ad0d9e1d92424c0071092064299cc6bb01e2140c27053378ae205f299ac04101794cce4188212a6631444214532f855e099a996c061001d1f963f288871131203607d85af10194cae47787e391b21f8a994c2dd096a033a993c115001d1f1e0f083bd0b6a1f1c97e532588ba109a991c1e306d215a40b293030e3d4c5e2da83bd262d204e46c8812a6431adc317531b88ba013a43ec91710f92f960f7864124e92f3698d8be5179a06345d4531ba636307c0c28ce0904324840e587c98f92208298fc64d06ce4c7692386aaa637061c0c18c34a6330e4c12947538caa1d4a98bc1a70f8f204c3e3891f0ec94c561de85b50ec24b5438d531392361f0e3e188b909e14c461b181e10ad203e40b2530f83c616d407c92fc907323b441c480d83c6203243fc40b02ce21fc3fdc9030ff54c360a6800ea61721fc20552c7a58e102a984c1e302d2034c983c7fb12061f7a982c4eb11771f1c45d486f8f9221ba435c92510d54c0e48387ff91b21ffa980c2d10d554bfe0a5817ea5fb0ef40d552fb81e2137a96cc6c925b14be630780cf0f8a23523f0c817119d1f163e287e0a5ef239c40bc925102d200640088b8901b05a440681aaa5eb1be4979c85b11e7243447952f189a2482417c486790ce0c42977c82d25db47f417c52eb82d603bc0ac52e983de090a973c1230dc54b96287842aa5c71f243f2480f83c2203a970c31310ca1fe296fc3292491203640689190ff123ae3e288ea912b23b444a52dd9126240c474483d8f9220f296dc2dd096a1aaa96cc3b70ec94b5e1de85b50e3e1d9496ac8ff122f246448b486790ce2006481891a8d3b1f24400469b8d3a189434d52d380c6003a968c38f241548ae26a88af800e22bc47087b6921718dc34a4827807a209c3e5c90b0f9520c6418922b08754b3e3d285ef0c454b362dd81b8a5970fb40ec4bb187ba0d5c2054bad975a0ec41d68bb0975b2eb41dd8bcaa593102c38e92c7920221fa94dd29b03554b162e081b6a58715ac2145293875a4a4a95fc60f257e1dea960c60f249e4afe94788ce84930b8410b82489247248c4928914a57b0f0c0dbc1e9036d4aee0f483c307d21082902c3f124094ae69558596a3b3106c20791d8a56f026404b8b1aa56b1ae431752b3911210ea958c5730a214a962f192a51a5f16dc2dc842a9a5b34bc6968420964b2c9404a8b44a55f184c23352ad90fa102a952c4b9254a188a955c4dd09be1b042cd52a98aee10a2948d29108154a9e0f7824083ab079c0ea52a588b61262951c32f1ee14a8635e870ca53f0e3c17e529d8f92236a902c21706911fb690287ec92031f0c480529b8c1e203448c88d0834b49c40d252998b824a162e2842a810f07a42e280870371235e942891c916f246445b47c18f8e235c307446d8c1e23443e0889b08d94a561dd9294a52716ac94952978c26126294ac5b1252709d4428c46f10a2227e46c889ea52321ec947c92512454a3648687ec90cb2464432528b8af21cba944c197115a201647a8804a50f0e4c1c890aaa50b1f1444e846ea5071954338528196621b245974d6985ce0f1c1414d679ace35a4210480f83560c4c407927f9206219a93ec6bd0c5d49ee32e862ea4f30f1c18c52738aee49ca93bc3c705ce10820bdc1eb02f5074e0f381d2a4eb195431752738af610a2938c81308161f1c4414d7b8bce165a6bbcd7b1aee1082937c7890d2d49b61f4839ea4d7196492f526989aa486e90d87eca4cf201c932c8e1108905fe0f5817e9053486c4145263814e498692b888aa4bf18e4317524d877a493292ec65b24a9496e05392599056495e47a87d68eff1e742eb877ea4ab18dc31752538f0218dc3894871924a21c2922c0f124891ed63eb87b510560842928c79d0bb61dfa927c79d0efd49363cf85b5081606ac43e924b92322032924c7a30d52491e20588eb11da2202922c50109c1490e456890f91ea243a45fc925117d228649288a0a48347dc420523f8c6e1c4291ec82d0fe323843f8523b8b1a488a91cd2290871223e466888ea46f016c1488254a46b005c919d215000e21268fd88048f7f1efc4245231908e1eee00387b98f761ee2917c7bf106148b6418843d24571efc44847d5921a1f523d8c7b1042948a644788cd105d489e272842aa44b487421e52238a32488621e921f89aa4876444921b921a22aa90cc33105f9485e45684d28fcf242c3f3521583360652909c3310a32482a908c2fb2412134a458c8cd1161483e47088aea41b00bc109520b89aa0bf4904c8b1119a2182903c02705320852902c90d10b5480e0cd801702211ec641487b110b60bf2900d1e110b5208e48588228233046400751ff86160bea8fec8e110bd47ee47a87b2a3f3035402f80c0a3ef478410851f5871a0bf28f9c0b7001d47c629e844aa3df017c00751ed80ba09528f5c84704a947a64868888908723d442151e78a7a138a8f2c29323be08548f1c84123c3243441451df80ba0a4c12a51dd889a10a28edc02f042947660f781f1057d475e25882db0c9e1aa28eac2170485) (ReplayFast.packedGroup 6 0xe7aa0dc639088d49be32c82b924dd506619882f8a82f15dc0be541591ee20b2a09c9010e3d50460158212a7bf147419a93dea81f14649e3540d8976111aa05d2910ef9502634c82f10181501e22685130891501619082fca8070e349325401a3fa1eda9ffc6c109c2137c2958590a7fb12249eb53fb8bd61e6a9fcc7550ea20fd43d253f786e21cb29fac25327e7217c17d4353945e0d3e1a9840f069d4fc61c69218a7df13fc21445918b22164c31153ed801a18ba9f5c4ff08554fa636084e2a7cf007c00987b6a7cb196495a53e389ce13423ecc7d9108d4f8645784d0a7bf00ac0a153dd875622129edc335005608529ecc45d08514f5e22c8446a7ab0a5c12853d3896e109a98bc015262d4f469468142a79f0cc493253cd903e102a9e5c81f10e94f26148802704294f1e017843aa78b229c46853c38852109c2b585bd0c454f062b7872ca77f21cc95653bd82d6013a9ddc30b05f14ee61a593b786de055a9dac4d1276711342728428a7631bdc3288212a75f005c3dd53ad852209429d5c45108754ea6213842b089a139490ec43b243a13429d3c7f10f6d4e4600e87baa6c71eec43082f8a6c30db41a6535f8cb218ec0f792b4a6ab1ae432c87570eaa1e243b48420a6a70be408084d0a69315f4094534191fe245c3b0447988f210aa991c02d08754c7e28c851d1f894c5e00f87baa62b0aec10e530189ce0c349784bb187c62ec297ec16b024d4b669ca843aa5674acc3d740ff8002042407f82f90fda04fa96bc45d00954ade47588d0a537010c07552938df213543b985810ead49de16d931ea49b078494d41a583c20692902c2d725252c963cf9314901f0ed440749258f3e4b5a48cc36d240924360169390901b158c406490383c24c5a47ad2b7164923b60f0924c91c31e8c9aa44ab8f424c8a229c4ab08a5236e0f1934091b316ac9a448d58f3e4d4a469c7a125b123363d19300912f078497e488786e649da38fc7a10e3d1c763d0871c835307840d441a783c2069a0d5c1e103551dee3ce877a8efb1e743be47778f3a1dda3bcc79d0ef1032e0f280ca819b0794066471b8f421c6a3afc79f0ebd034e0f280d2819f079406746a58f461a92351c7a30d451aae3d186aa82d3078c0b4416583c605920b1c1e302c5059e0f181668ec31e7c3b047658f3e1d923aec79f0eb91d8e3cf87628d4f1e8c3534877910e21da42cc88710b12056443881490f3236444b481f91b2207a3dec8790f79218e43c88628feb21e43fa47d190f21f42404c8cd10111fce46687f28fd723343f547cf919a1f3a453c8ed114d2276476889c90ab23b442a484f91da213a461c903118522e648188b89127240c449486d920621b2465c9191195226e48c889a90e7246443948c9924a2322403c8e1100d1fa647087e88fa723d43e947cd921a1f32307c8db0c1d234646a860e919f234c307488391a2183a440c8cf0c1d102e441840a8f5b220420540078f5a001a3dec7bd000d1ebe3d780068393077c0e441cb83be072a0e3c1df038d03460f280d0839b077c0e6528b89624d8a3d2c7a526bd1ea63d4928aa6af07b49b0534583da4d5a99bc1eb266d4cee1db933aa653079499452db8b524d12966c7a325b54b2e0f492cca3af079c96547ab86e649e2076c1ed01d9039e0f680e681d707b407540e983da03a20dac1e9036906ce0f481b2837307a40dc41db83ce076a0ebc1e703ad09860f8826084bf07c412f46b58f561ad23d3c7a323ad06060f5818082fb07ac0be421b83de086a10ec1ef04391cc63d48730843f07bc10f422183de08823cdc7a50f351cbe3d4872e8e5b1ea4396472b8f521caa394c7a90e5107660f381d884cb07c4132426783e2099a131c1f104c51e663d287988f2f1e943cb47958f4a1e523c9c7a50f251dc63d38770a70701849c1535b83da4d6a9a7c1eb269d021e1e68086906f240c41b529d85fa217c12948858816183c94e888490f721ec20553a58816221c442526585fa095442fd26510bd4e8e31c84930895489e02f80d50119127e23492268937035405e42c7893e185424d42c38586104416351fb80b247ea969c1f125a5214e4928852a66700bc99953a180c60abc062532f83e2018c997539f8d8218ba9c1c1f10cae4e0a3dbc7b7000d4e760f882af04414e6e32b862ea733018c0625397819202929cad1e910b54e4e2c684d2a4b7496c10a47d9919a1f629c8c52108794e3e2c684d48f671ecc003538d8e2e1bda462c8a711da23129c5c22f04254e2621e93878dee223447bc8e111ed24464708910a70b02640508adea70709f41325381887a4dfe8f48840a6fb0e449bdc7750b1a33829bcc02f2472476a46fc8f511bd485602a9214a6ef08543dcc0070f7220ba9b5c02f26d54dd614287b0a6e709bc12952438e82490c26a5371887a22260038889121a1eba959c90d25654dbe01787b0a6db1dd434048dd921a23729b5d22d04294da6289843ca6cf0e7c3a8536588ce109a8fdc1bf004a1f5e053800723f61f5a9b1c7a305b6193c355536185d203a29afc5e50f354d762f5854882ef05dc094535b89920bc40755359897e16e431146a98f461aa29abc4c701d14d5616886a6837707a40dd5353877a1d8a9a8c8170fed20862d3879f0ba6077c1d88739031a0f644108762a69f052c1b79336a69b15b42f484b90c45)) (q (ReplayFast.packedGroup 6 0xa4c9e755b5ab4200bc4488438ab6716ec0db4eb99d723cf2a6ac5bb29a94eb602d93ac973307840f281df157e010c5cc4d0f86ea04842bb81809a1b56cc687822b1a1956ce11482331ad956c6157821cab5f0a5c33f4d639b0a0c2c6b155ad8bda075aad5c04f01d556a617480ecab4f01643de55a58a0a142c21055a38cb60ad413355a1805e1ef2acfc3472a51567622484b90895566e1e38316ab3300040df813cab2f0f3c16f8282ab2b1af432a87568fb31f6412a5289a71e163494455938caa1ae43b38754ab2312ec35a558f88ba1122ac6c85d115a0bec26982ff09ca04aaac5c5f30f2d0ace15982a5074d562637183770dd1537625b86c127861b049f494dd09c1561e2798428ab0b16fc2e1842a8d231ae432e87670eaa1d4493d83f90d221e92ac1c51d28ed56063c0890aaaff18ec1588698aafb1474905557b8a360cbc90554ff88f653faabcc1a70392205c40555778ff64c2aabac5df07ce072aab9c3bd0ec155c6a0082fcaadf0dbc10f5545897a5512ab6c37306d6087aa4cc5b70bc25262ab5c5bb03753d46024804f098e4d5a75cceb9037e3d42ab4c04f009215b42638420aacf0b7425a86a8a60f0fdc2f9868b0f35154e1b4856902ce4c1c068454f8aa6184c2a75565812a0f8c0e65563895e16ac467424986da0922ab0c3690e35557e2f981daaabb15cc2b58448aab70fd42f5870b0f35556622d8448a81b54aca0686b4aaaf0b94a76952b29d54c5631d9314aaab54ac35a84c9009949f631f927caaa70d0411055518a361342aa7c4c701d55536787954ba2ee12048b4554987f617cc0ec55478d924002aa2c2e3016603a2aa1c5e50e9a1e5aaa0c5792a7f15d4214544b87f2512aa9ec5ef2a770fd43cb55398ada4b0aa9bd2a50bd210a42b58420aa0f1784a83553586de0d22a99c5ed287154c632d8262aa5f18e434c552d8b8a06eaa95c4c50d6954a631d82bb0441549e25b849caa4b01040c055238e1e1c4ca90c56f0e61547e2f78798a89717bca25551d86f20552a8dc23f043554663208220aa2f058401f55158bc617a427154fd80c60abc32d863b29fa4cbaa89c2670782098aa88c2a305de0872a87c7f5027d543632d863b0d3d542e26482f128ce03a2a84d2570fdd541e2b692baa9f71904a7d5505a8921bec317550384f654061cd8264a9f70874a7d8266a9ff09f4a3e54fd843a53ee13183e906da53caa7cc26729e6098a0a9c3f302a617b40ed54f78cb60ac431d94f529ca0fcc0ec54f58be217cc34f54f385ce0f041d354f183da079c15780bca96718f4a5954ef80b61ef270dc023005e386aa76c4bb0d1a0b9435a54eb8c82111aa74c6250ce219b4a73c4c10d695396158863b0441538e0788501085610a426f84e108ca178495d54e18bda0752a6fc143087a1fd63fa8890a9bb15ac2f48420a9b718dc3c0870ca9b30fb42f381d6a9af017c06a9227011653561e681b6a7ef1c1c9fb54d38ade1cbaa68c56b09ae1532a67c0f30a7e1afc26f54cd86f61cc2a65c0f90aba0592a64c3d506ae4ab2a63c14702f953161b186c90e35530e16b86a6a97b17aca5e54c1818652fe2f6815307e6075aa5ec3f50e161e5aa5dc57d06fa0602a5cc2f101d952de2b6857b02b152d62be817ca967151c22554b18afa1cc2a57c17908ca012a92ac6bd24a952b623d8426a7ff0fe434a53c38b7216f427053558c3206bc27e812b024e0dd40bf4d5d9aba4d529accd5d27854d366ae93fe8b2335742c852bb9aba4d62952cd5d26993d4e6ae92a4910f357444346239aba4aea210cd5d0c450e9e6ae8420874b0e3c1c98f52863b0e9420683a686370c7420a831aa9571ad417294a984ee098aa53cd5d04c60874110827706da108221bc44d086d52960148438a8ff51fc6194bb9994e2d4c07d8bb8a94733ec658810117112f2e0c28bcaa65b07c499652bf8bbe0f9c95f54a187ce1df2a4fc5df07ce2212a4ec6c124f5526e35e927a97df4a3c3be4bed97222fbc0c38beca933135c2cb549789ae10aa9b3c62b0c5a4d9aa4ac0d50095524e0d4932929231f14408548f850a4992a46c3690ad21c74a45c6a9291323ac482545d865e5172a43c39304a95216354932b01a1520e19782f8a9031404215547f99be060c5f1547d80c202323f2c7e508a951ee48088cea8f3016c05254778eea490a3ecc7d9014d307e39a8c1ea8eb00dc984527b83e249eaa39c1c90f92183aa38c22b04213666121804c9abb35746cc546f8ca618ba6aec6331ab951b60df80a6a8d708aca0854698532009c108539b83e24e6aa33c65704fa0184131546593a2275c33c89bca8c7282c33b8a04a8c3245c441545fa59a4cac994545d80561ec23e8c7d11121516e475892aa8b305340eb545790860952a2ac6550e9d514e453892a84a3015c128545180ae0e3c94e544f804650caa26c6530d29512e349879aa8930dc4397544781d2039c176804ea88b06d40dc83c90251510e30c86130aee15c495c54418b820f0c0dc543f8b6e166aa1ec0bb287150ee16182c505c2087aa1cc3f703b150de0238379030150d622d8428a867222421c543187e250be1b7834aa85b031405f82e301d950ae9ca82f8a79f0e349e744978bde125aa14c3b10ec2509e48b92aca46348c4129542587da0e7aa11c33305f9508619a8ecaa83f0e7c3ab541d877e) (q (ReplayFast.packedGroup 6 0x19d4167877d17fa176ca768c228123353420c81dd03862f841c283af16560da40f681e703062b840f48d9f2b2626c42098bcd07b611b45ef87a10cc619946108bed012201b416a8d190f5a0e4c427827288db1e84322841d85ba12d498e4385838610645f087a11b3e564c3628d4d03da079c0ee81e903d6264c5e28acd161a2e842b4836908262f342ef8385075a0ec41d58baf17c62edc33486650dc22f3c5ef8bd72ac61914a094385870a079c0f48419174235346cf95931326104c5e685df178a0f640e18be103d62c341b4856903da2b343d086c503ba107416a82dd0b162ebc5ef8c090cce1d7c5e78917095e16c4441441d8f420774310841f261621ec480928f0e3e1df432286750c2d0e160f381e91a9a367cac984191326104c5e68bc517420f640e18be103d62c341b485690f421b140ee8621083e0e141c895bf08da10742c5930b12021c7c32286178d6a2f7a2c5c1e903da2b345e28d4d05aa0b745d7866517bd11b60f581e9161a1b5c36c8bd7176e04b40808d30883b194c20c81e91326070c5f0841d083e18bc31d846d0c92090c5d5446d9a9a10640f48bc50722360a209c6170826162a20ccd9f2b26353430b81e703d2104c20c8187031a25ec236873b179a162e3cc87970b0f1adca50446d9b3e564c6d144199b3e564c6d181e703d210645cb85d303da2b0c6a695c503862f242b487a103ba161c2368bc1095e220c44d846a88db35342c381e703d210645cb85d303da2b0cae281c3179215a43d08d9f0d8a077423688ff120e245c3e084b5178e198c3338bcb175a1d92236c4191a9a57140e18bc906d215a46cf95930d8a185c0f381e908261c6c38f86ed0c8a1e5c5e38bcd0cc656f220ccd4d2b8a070c5e483690ad21e840f681e703ba06142d48ad90c3e2f2c20c858b08da30443318c190c8a12d495b92cc88db12bc036846c8833079c0f68ad91b3e564c3628d4d03d2106438f890511d64b3460c86630cca02446088bed00de346220cc41d0832107c2098d668c3f079c0f68d4d030a2b642d495c503862f241b485690f42367cac986c50c2e07740f48621083e104c1de8765124a245448d891f0c8a4a3c4808c190e361ad437686750f2e2f3460f85d10efa1f041f284a917ee53b460941c39b3e564c3628d4d03ce07a44328b9d2b8a187c0c285a9134a341c5e68bb5179656f43ae891b11722eec60a856303852eee0f386df180603e42878d38976b079c0f48d4d173a187c0c295c503d61b6c36e812d182a03ec69a461f9a9a2e74ae295930d8a079c0f481eb130e341c5e6861f0db61b740968bc3176a040469a461f83ce07a45cb83e70ba6187c20e8bcb2b7a169c5dd875c973b564c3628d4d0c3e10740f381e9030e06344bd8d07179a1cec2e883db173a2e9c1d8875f17772454947877b0dda1cba5cec1e703d607a457e86db0dba04b45ce8b95020234e2432c61f083a1cbc6a68bbb185e2f7c3d18b2b1b3e564c36281ed03ce07740f48d2d03060ebc57089b12b9e0b746838bcd181a56fc1c886db0dba309c60380fb06c22192606c1e703d23534ac981831362341c5e695cf075e1bb459586c503ba365c6048c330eca2454490928f274a1dec1ad85d7181a1c1c6154d9783ce07a40f586db0dba04b461380fb1a7134b66cf8d4d177630bc5ef87a32b2610740f681e90832107c2098acd05ba34b46d68d678c66359a696c1e703d23534ac989931a0e2f345d083d916561b140ee83852b7e0e4436d86dd17ae2edc1b0810110cb4ab44328310985f2eec6cf8d4d03d257346178183132634b2617c1e7136234b25efc1e703d22f7c0c18c2e97772eec6afc6331b2d34b6310841f19bb1adca5086b49777079c0f48d4d1b3e564c5228d07179a33745dd4d078c2e104c3cc87970dfa194c9904cdd83d22f1420e8419083e104c0f586db0dba04b466a8c91020e34b25ddc41d0c3e30243978d9f0d8a07a45e285b5077a1d9448a928f1242079c60b85df1a0e3534ae581ed15d607ac5b1841d03ba188420f86ed249e357c33a86b519b60b743238679274a30e4638835b0486085c5dd4be19a9a2f8466e4c099a9a079c0f4947e97c3079c0f48be0977735340f381e9196e30240c28bbaabbb0e34aedc3311449367e6cf86311b2d576604486690115575e28c93a8abab198c34a55d38c7e18ba43bc8771241574631b9320a94318dca37549185ba1a9a964c65f0c5d2bbe3ba86f895db2bb439c873515dd2bb6576873b15f530d6a4880d298630da42b492c8983f307c39c87371869307e60f8c16910b245c3b141c58d8a1cc20e1c0fb09e107062ef94a083434d0438f419f838212d416e88850816067c0d087e30ffe4ca40df816483830b740e281c30382102c3f187ff1861572e0f38c1703d20f9c1ef8bcd2b9632daae7c1e703d20f541ed8c0d2b962f32ae6c61f083a1cbaae5c61f083a1c0439755c98cba1d52ae3c06701a50cde43d886b066d306e46788c30a4d2f260f381e9183606145e44bcb83ce07a45e555c583ce07a40f58b05030a2c7a618d329033605925f0cbe1030630c2619c1830b6a30ca595c1e703d207ac5958183161951ee3d083690ad251ec38e55c38f8a1eb2ae0c13106b64f340e655bf83ce07a439d873728fd56f60f381e90e6a2f2e5e58c1cab77045c0be55b98f021c3ca909252ab6f) (ReplayFast.packedGroup 6 0xccc9c684d12c9722c447c51df871a477ab24c3f1057d59161979644ac8f0cbc9035645801257d641788612bea0852ad6c39122912f0e004849317864e8c15a80c507da56b2b21c2930f6159068f38214ac7f1c441fa951eac7b0ccc577563b8a5e1122b1cc22f042158de8b980f11ef958d62cb8756ac670bc4177804cac633fe40799172ac5f3fe40778f7cac5b0dc4398562b87da075ab14cf7501de3fa2b13cf9301de404a9e8d3d105f958960a1818d05f9578e02e95e2ac435884078962381de4042b10cf9101e63d12b0fcf6101e24392b0ec8b909d5586e7ae80ef1f8d35be6b682391ade20f43075619865e3d12b0bcf5d01e24362afdc1bf2bf54e1e9c386d6ac27057cb0956158be2075a9b4c47f26d1584e226804eabd357a4389561183660f0c1e68264ac1f01249a2804ea40b20bc4309204ac1b1a74490560b861239d2902c009240957e622695f8ac1308e441e88f09ef30c2c1848f78919323242c7560780a61eeab02c2b10c3d49be937920128d5580e0cb960190122182a4ac5730aee5252646c30d1919498e0149263087157fe1909528abfb14841998d34a3f7120414c91faabf714840a155f9818e0132afbc84704a557d68f382fcabe7211c9d655f1805201643dd546b865e51aaaf7c22106da0872af6d20909a957ae17695bcabd31dcc34053d1a7a2216aaf3d23d27bd579601495a6a44b489426855e3871a094aa47c21f043a0c84a4755e1867a0882406c3af1019577e1989332a43f146c90f9322ab9f057c08755cd84564832ae5d02901de3ea2968c51b25a1571628c843aab830abc30f55bf84460122adec21d04420db412555bba18608bc84d520b9156482c946818902854bd619992f4ab6f0c340875581805a560246fc0d5292a237c02655a385c60e9aac5c51b005a10f2ac0c51b244a5542abfc3f703ad55ce01688af2aa14c8e28d9322aac7146421e556182f605f42bd804caabf184430c854aaa87022404685c5036d11f623e8420aa3b178ca1f550d85d60bc4046550386320f2409355018ae215b40938077009553f61ba857102fd53ee0cc8194a9e3146c0169220a9bf00b43dd54db877e0c626a6c1df1a995346078831aa99711d4071808ca9934bcc9c654c7878a0e7aa5cc3e9074d52d61109361043932361c682fa991732342178c8aa94f0ceca8e821ea93f0e9c19e9491847e087a600c42f1d992d366438c0102662d32a41c5e703a93c5678a8c0502622d42761cecb1d920e34761547f86de05f278ac13b026a2c72760cf1306163cda75dcebb1d820c2478a547b87f21e62a1bc2b12a250a06140827f074d3aee185830f1d755056a8983a6a82715c402753f78f021c3a9e7d21b027d4c761c991dea57f08ac95f52cd8aea1ca295fc02b066a084ca0a938ca56f0c2ca0c52778ae204a2937c30b290549562a38448a40b481417e525380ba0e34a0091fea40b476c8f3c381050a099a6d6c3210e25368e28d8d9f872216349054d97872216349084d8385ca0afa6b3c8af09a5357632b94a69a9b1e74a4f4d3983c657020f3c56303cd067e0f1819e883b079420e4c3183c630c23ecc05b0fb134d601694de9a63077c95f4d2d80ba4f3a68cc7a124ed341e256920488270f5420941eb86b207aa667c1e328f530ce02e95b6985f0eaca644c2ba9f65462048c0911ab9309e25b886a8b3f0b742cf438585a20e12611c0ef001d308632c9254983f0d84a6549038f3e240a20cc37b083107a62b481e8983312d4a484c158b6a55ca609c5772b75091e2878428848b091c20d8244981b196cabf4c098cb25602603c5692ac12ff607991e697ef0dbca634beda9fa54a25f1c5e129a12f8632e950297bf018ca784bcf8d7a494a5e6c6bd29b52f2e158950c979300bc1084bc78c7649ba46ac5b511a9225e2da88969787018cad14bc18c82112a5ddc3fb2b152ede1fd955e976b19042244baf8af253325d6c37d29612eae2b793f6973b1324a5c4b2b86fa52d2561c3ef2a8523fe2bd943691bf0de40be489b897a03a243fc65d2a0121ae25c842690cb115c43c883a8f87120414c936a8db3104420d83488b3f12d4067932b292116762cf86110b391b5e290843a8c43237c415461f8c7e0d1c1104617882a105c8ea458b8aca192c38e446d8ee21864398441f85be0afa20cc5750e61104e1d583570f590e1633d86a884eb0b841f88217057d07b620d8417062d07ae1f2855d026a1bd41058167067221ac3fb41e986d21c720f3c0fb038705a427881a3916e1fe20cfc56906d221fa0cec5b50ec902466a681ed03ce07740f481eb1b3e1b14ac981c308322f843d083850122291460b8b6315d6104c2b48bcd0bbe067c1dc83b5034606741de8c4f1922337c370866919aa333c3e19562833f10640f38091182e07a46a68d9f2b2629142098bcd07ce070c5f081eb16c60da42b481ed15d60e143d086c503ba067c62782d500d64c2c3d68901109e1c7c3198274833f106404881dd1a9a079c60b81ed15d60e140f58b6303862f843d0836903d2367cac98a4508262f341f38569033e336c2ef86c50cca199c6048ccf0b6a1d94257946081230e140e1841917c21e846cf95930d8a35340f681e703ba07a4310841f1656060c1d7836915c226c42098bcd07b611b45ef8091181256fc6199573122a248435a928f274a)))) (q (q (ReplayFast.packedGroup 6 0x78c0f08b0d16261cd458a52ff86de4bfaaf1c3e3039552e61b594b8a7e70e349f995e284230a4c10857678ece1954ac987510bca16dc2cb5765871a211c43095e32ec7080417d53b191e647848f4802f0a320cc49d8940eaec34fc402e94009b2f139c6cb575f8572554abaec4e502515d6e0b58f50aeb30d1c10f5757824a04a42e081b8aeab018c0a7800eabbf1464aef4f158ae24bfa5a6cf1516995d4e090817cad4b0164b5257518cb618eca888696ae9f40e4891d0e30b1a4362823d11922461634823574d8b72166a2a6c54f0a9a15b4223574b817a5856b0a80c0924b1b24492573f87565cfaba4c65704cd5d1e26486b4ae8b171c0dc486f90de24baba1c5c7270606e2ba0c5c503715cfe1af887aae7b04740db573b8be202c40ea573990b224bab9bc2f101d15cd635d84e0ae670be442d91e90dad5cc61f882e5074d5cbe2bc8728ae5b1ae4b95c6e90dc615e41bb872e821f0584009810eae5319bc33583cf0b7e1dc2b93c6bb09fe137aa27c451289d5c962db856b0bc21082b91c6e307960c5ab8cd71908515c861f9834aae3f1b94371871107920dac0918316ae3b0dac1b886e4a1ff15f41be872ea13307bc84c863321fd5c6e2f58756ae3310aca8384e0ae2f178c2105715942228542178a18ae270f2c18c571183de003ab87c053240d5c368f0938aae170a4414c913aa72f495c9cb55d3837a029a156c63f055934e61ef8d38976317745d846918cba1a42a60c639298154062b5950083cf16bc0f3441d8f461072698c79d1a6150de0f795d29857004c615535581e24d523e3c79f0f8d49a60319268856f18fc15b4bed8cb650da1c2c4a707092f7e5ef8becae0b0a44779570386ea0c62b77c2b12d8718ec10e5361a73a56c4997926907d24d8293ec1ef24f95af61489264a8bb0a44a2e4be58d722f925e1cbdf00c62f0aaf0c3c1073d4c860f89320a7a31d9c3a752698c7e0abc5ef95e12e09482e0cc9702831700b428d832f24d2482c0c7818b27a149a6197802d0a361edc91596ef2ae1062628e802b2d865af443094230312063c934418980564f7c0c496bcae13195c99756638056598ab83c38100c60992b82d5b1055e0adca7c570385fe04aab80c5e90e2524460f88910adff17842cc52838ece4a0ab7ec33127915bee0138eccadf318d480556f78ece19b2b7ac5192171043608681bd02be056a90ec02f2439546e19d951aade73f140778f5aad5b1ae4b5656f1a00a03bc7c456ef8fe206340a1520b805a146c90584d4a93718fca4d56ed90e20e62970d2e102d15bae0f081e302195ba62b58710856f0d0c15b8220adcf195c8a0413d83be078c09e56e58962115496e86a2adc71e743cf873cadc31464a3b56df922e1d92b6ec7590f6d5b6e40b81cc902320440d5525d89ca1d62488c6b724b91d668fe891105f61d6439f55d38d6e574aabec3332af95b66199851d2d254c6602e9318adaf16348cf56d5905e51a2b69c7670cd55b0e01596c30f755b4632a917cad9f17ac3c954e9a43613423d2c6270ece564c3a894e908221e92b66c285290d593eb278264ad97189413182a529d15b2609780f4ad871474b6156c786da0d2ab62c3fb0f355b0e3f988b127be062c26a56c180ba0e34ab8469180121a44133527b8d7249eab5fc04f00960bb412156bd8a3a0ccc3db922b0fe247f40a1818d28455aee00693e4ad730a5ca4356b7801a5ad632a92b4ad6709a433756b187de0e7ab57c02700b2481e3dc9206acf31d9cb3c9592ad5b1d9c3744bf5837e0a645fa56ab8662481aa77c02729dd5aa600f8161027d1d1e3a38670a4130e449c9920924314e2e010938aa643195c99056a780ae3a8ab52c1bf032d5a8e4589392aae300ac1979570ad430a5c12a564380560cbc1c79642ad3f22fc29455e986422374af452558c7a49526cbc30d1b2d5a76963871aa4ab03bc92a548780ba521ab4dc393246d5a662f58798ad2f0d1c07a5673866659ca9cfc659273d5a561978333224d5a4e02c8025037e5a2eb4587b6abe7016caf956918b1a0e44b28c059004a06fcb2887b6ac7f58fc386429d9256215414e568f9f2a03bc80a568d9f3203bc80c568b8fe2050ab44c38f1c295a1e1c882fcad0b493cb41c1cd0f931f2449756818cba099ab3fc38f209d59f619a8212acf70fd41a456798e9e545e1f7879a9857007ca8b4bc3855e30aa0a7c14f178559b637486e306ee534aad3c01d2b4d495692a861f2cda52cc2f89438acef197432c914eace73eec197904c8eb31d64b395675871a0e4485d567385fe1ba28f2c02b071a0cbc8f2537780560cbc9bb56718c7a526ab37c30d21a559b6a5992550176187ab35c547274559a611580272cb157ce01395f2accf0fe4349951ea9230ceca485255868e151cb339254856b0e0417e414f89260ad49d1814f2731599e10f966591fe056ab31c32f26c54dd6a3393752705598618682f8acbf0c84a8c447d88ea11f2b2ec05d2269596e29d844aacb31ee4a3456578922122c21056558a8212442255603ac060bf2b22c02b2c890ab615182acaca7165c3aa549f80aa397273fc0571cfd0ab6156949eabe71eecaf955eb81aa022a408c855102153069d18493057654a498a96532bd65302b29d3a309260aeca949315298201142235651900e065ab27c26326eb0e049ba564d8a3a) (q (ReplayFast.packedGroup 6 0x4a2138c0832e8109666be825904e20184031833b0866077c0f181e51552345440194470c36130c0dc83cd1a6d200e0ef81e303ca2aa468a8045268a3d4420b81b90b8a1a6e2e3867288670cec6be827100c60184004825903c607941f9954903b2184430a85e7288a06e4a20841707a203a455e8753156e2acc39c8da0867735f4138806300c209640f181e103ca077c57e8aa707e655240ec8d15162a18542f88b0f01d22c2433b82e30d36366a156c0d506750a961f985e7261a075a14ec04906da5dba138c2ad07e609646be81dd0cae09c49c1826704ca0b7c13d83a706e20db414e8049015e4d5c30d861503765d6c0ed429d85be078c0f081e5154e02bc9a282a484e335f432b82ad04b2078c0f081dd03ca09c413d827d04ee52e4219829d154d10ce1f981b92c225104308945902510a7615683f31afa09c413d825704b207c420483ff0bfe078c0f08b030676024c0588b09001e05340eb83a30be61ccc58a867d053a1df2152c1e103c62c4457f8b070ca2054c44d8b0b161211146c642719afa195c15683f304b207c413182a504e202bc19dc3f3261a074a138c2591afa181c20484050802078c0f081dd03ca00c45538aad0786188ca5c837106da2ac455d8aab03e609c4426884f106e247411d88d30c9a2af455c85c70cc651f40dc42a583e2078c0f081e505c60a9455381d303b2308c30892bc855b09646be81e303ca077c55482ad0cae2e5419d81e304b207840ef8afd078607945548d7d03ba188ca5c837106da2c745978b1708662c6412b8b1b10062144328864d04562c8459693452a56199498a928128821bac6b9485183c6077c5978b1d0c16181c202885116624a0446992d50e3d21460f181e103be5d1457e480383c6077c5978b1d0c1a181c20484050062200c11d8835106e245c47488d3119a2cc43328b2c9007078c0ef8b2f03c22bf43268b2d0cca4a04a2086eb1ac110ce0f181e103be2bf41e18607081210040f98271109e2474469974516610cee0f1825903c2077c57e81e51552183430384090802019c041808116462c644288272855b0cec0f2825903be078c55481dd1afa078457e84332e920b8c3058607080a100432b938304ca0ab41b8836b06da2cbc58b8aed0e66200c598928103421934596868b2aa92bb60ef81e3163a2cbc0f08afd0c16181c2028aed16624a04469891b12021c7ca62864d0dda2cb4345879495db0f34ba1433b83ca09640ef81e3155207746be81e115fa10ccba482e3163e18343058409080a2ccc32b938304ca0ab41e6837106da2cbc58b8aed0676171c3328771165a1b1432686ab29121c7a19dc1df03c60db458b8371165e0dac32b81e51552182c303840508022cc49408737034236c46b2865104561b945908d750c4e4d1419d936095db078c0f081df15fa0f3440192cb0ea5200e0f181e103be2bf41e6974488670fc41f4974884b335f40ee843310060964206841107e20fa41fa974903c2077c030806315da345444d80e90d36186c0dc8ba317262ea433c8d9a95db03dc3058607080207840f281df157e047408f92cb03722b5c56e8ae10b8e2bb457286cf04f313c4400876084b307746be843310060dbc0f081e503be09e412c8abf1aa20f3413b83a69aa310cc0f281dd1006077c0f08259157e04740b58d5103ca077c0ee84331006078455f811f02d60dbc5d08047085135be01293a69aa307940ef8ad315ae018c0288321050a246456881f31a76348401280a32a1204f212cc06300c210cc0b5836f008234541a48ba10546097412c80e91a8f130c3374d3787a219ca699c4c3084d2e861a4834d0c7e08725cac2e905c6098a156c26704ca0b8c1e683a684f335f40ee8433100605ac1b781f103c207940ef8d332e224c9c078811702260d3455f863f0082010c10e95b1055a2e5413c977f26ad2e560f081df171e2e545c8887f03e65d3c2ce8ba09a6735f4219816b2a69200e0b583f303a60fcc0b5836f00c634cc4019615055e0d22699c06307e605ac1b786250692075c15795b10be20104060443388660fcc5fb81471a2f184c0eb480380c602bc06d941488674d3c1b781f103c2077c018977909ca15dc0be81452f1601040219789173e2e645c792d3001e014403096e52a165e441c08d151746193c40184329a2b1324b9b48038c1a182c3038409080a17fc0f081df00622ed468b8d371a5235bc6a88017004e2122219c1df03c2200c2198d171a6e354400b8848900707840ef8d331a8e34540c8801710061f9cb75550b83c2077c5c78b9f0c4a097432d84492a160b1c5d18b9b0c9e36362178d8cadcb01840f081df173e182c12c82e926ae2e4c44d84c917362e8c217867b0c9e5b92bc8c1e103be2e7c1309545088a5e3e5cd978d885e3622bc4c1f12f115e2e0f881e103ca077c55f9789801e170403081b4af0f0dbc2148043008e5584bc2c145001d5e0e0a29560af034d3c1b781b50c3216ec0be814509b95dfe2618424aefb15f4a24577b87925cf2bbcc36f03e210a4215844d0086011c5cc95610b8a0514007807f0369581e0139606aeef143c094576f879a0e9c173976eaeeb1704288577388e2109abb8c3c324d95dbe1748048aedb147426853a7a74e04f2bb5d55127664c8abb4c44d048d4a060f181df25022c7227dc4fb2e693c561b78f14961b) (ReplayFast.packedGroup 6 0x79410b86eb0ce52aee46683c3082e11ac051807701220fcc12c824d03c60794569827515752b4e05180772c1d0866051807710a22b4c23580a3012209640f181e50786213c49882190ce5213e23580a30122213c12c46eb81521baa569c46b014601dc04883f304b209340f181e5119a105c1e19649157719cc469c0e90c2a0762466c0a300ee2146bab81b2909f02bc05481e30dd70cec375800e8ce72abc556824f156511ae051807701220fcc12c824d03ba0f34bb7829d88360a0a089c239107a2422051c09107e60dbc0a382ad0226074c0518219816a003a051c09107e60dbc0a3807703ae18440dc834907a20f3420b85f10be618545d0804701460864339934b0d6901de04883f300ee0dbc0a3829d055b07bc1a4429d812201dc089814707e647bc0e94113828e0fcc0898d1717ed01de04883f303c6079403b80d500be0124498800f029a075c2f8891923f101de04883f304b209340f1829d010201dc070977103a6053419d82ad2e222574b24846a8dd72574235c24f12bd0cee4b2800e853b02441f98259049a078c0ee81e5053a01245568275155e093cbb88ab284f30fc4ad1411985d20a0a048c259049a07940ef809104f2046419d846b0dd6035405e8ad3050a0b7c1e688cc8dd70964126827902320cec235836f03be06cc0da83cd0c322674469446b83be044c55d86eb079a0ba4219c08105050cee08c809104b209340f181e503be2aa458c808101b61a6a08cc2790122078c0f281df04d20cec1e4843312b22aa406a8119036510ce1e4811d2e7a06cc2e29226867709e404881e303ca077c19d80d5126a2aa4375836f028a044c6099786867709e419d8433036a044c08f86eb0086028c23546eb83ca077c3754433867617042e2884f036211ac219484f8b8a170430c833b06de09e40f281df02fa051423586eb926a003a235c04308490cee0488259049a078c0f281df15522c7406d9771163e093c58d83f106761bac2e085c5164e11ac59146eb84f2077c0f18259049a5dc458f824f16362c744ac81b5184624644278b1688d7077c0f183d116624cec48e889d0c1a181c235433b83ba06e41d385c10b8e0dc437592811b3909e6048825903c607740f281df0012017c13c88511552036c0558b1b049e2c7c1e194b906752146048805f10a2010c0518ad5036a17042124ad58122214402f80430146047c212485183be0794048827900be10cc1e183d115ca0f24428934f036a2b7c2e085bb15ba5e0457084cf1b2521460ef81e504b22b641278ad515ae101420080f702d6047c48c8add15a21b3c99d81f3109b246c93f83128867182c30381e503be06cc0dc80f7023a047c2e38ad715ba2b943679313267509e6048805f04b2078c0f281df08662aa456983cd04f110ce048805f04b2093406d84330d370f3414144338122017c0f181df1632010c21380a38b8a06d408f84288123213404880430146047c2198077084a130c138841701d110ce0ef8433109a024405181131576010408e816b06de096400797111342266c36c81f30c46350c6ac838d1571028e426809100860104219836f04b2077c051806700ee038404186230d36214420681b70c3205f40a28ab9049e2aee4ce800e95732694007485186de188c306840903ba077c1d383d107922ae41278c1117d630744288c0295730dbc0ef8ab88d370244051808301c201dc426804308660dbc0ef88cd07921a6c55cc99d001e051460984248d370244051884d00ee038434d88cd86de07740ef81b7074e18641f8817d133e5e1234dc84d01220104051808301c201dc03380430c1a10240ef840d07a21a6c5fc8be917e62ffc428c1f325291a6e1b78259049a0afc0f784250aee234a051c1b3036a105c30d80e8812310cc426836f04b209340f281df15a61a6c051934f036606d456f840d082e0f0c1e883c90b8216ec56c8ae515ae2b74bc08ae1049e1b3c267873915aa369c6d280910589028e34d81e503be10cc569884d04b20934190816b023a047c051827515aa093c56c83c3037223342e28ada8147077c0f28ad715a6078c0f08ad103e6350c6908d3b00ba00946b795990fde495c40280a3049e064234dc1e503be24d4426869b15b601fc42881e503be1a6c56d807f0b8a10cc569884d06de09641269543257a103420b8ad9049e2b5413a82bf2f065c4234dc1e503be0964126869b2ee22b62466c469008e109234dc43300ce07940ef8ad3109a0dbc12c824d03ba093c56a827515a21a6c08e811f035a2b5c56e973103e6341c571469b83be07941268ad3049e2b5413a8ad106de1a6c1e4884f15ad1a6e23481dd2e621a6c0db4433909a0dbc12c81e503be0f34219893504f201f44668619035e234ebc2817c919b07940ef8935036e2146089800e84f309340f281df03664b2c0dc80f7023a047c57085c715ae2b74572827924da2b6213cc6cf0c16181c200873904f121360f181e503be2aa44268433879a0204219861b037121360f281df03c62aa412c824d0c1a102420283ff0bfe07740188b19109a2c7c1278b1b04ea0fc417182c5057e2c5c33a820910a20e9c1e48b1d03e608dc41b8d43125223a41c9877d29862ccc3458b2c90a3077c0f18b1904b20dac58e884f83e6350c1c68d58909b0964126977090070f0c1cf443381024d5a19dc1b32882))) (q (ReplayFast.packedGroup 6 0xc455f8b9912f6010406a80db01ba05041f8954501562e6c007814502a6082498a834d03c2077c5c781910d6a2e8a10cc42f08a9064637681e103be182c20484050c9e0a9411c88e910721e9c48286770e3a2ea43808ba482a705141f895348283078403b81df00f2079455f8041171e028c06e80db01aa010c4bd8b9901260dbc12c860d0c16102420285ff00622e4c0a08ba3046e229410c81910dda0a741628153173602b40078145182610a2162d3150d690a764bd809306de093422a8899107a08e41048293090e2e6c056800f028a0d4420683e902322e5c1278b9084330dbc14e82190d6a2e7c5cd867503bb10bc2434191846e24a40ef81e100ee00c412c807901462e640f28abf00822e3c5c9897b0c1a182c204840507fe17fc0c88b9b015a003c22b814506de226441e823904120a4c927967b1751064611b88a5125201dc0f081df172601e40f28abf00822e3c05180dd01b62e6404982590c1a182c204840507fe17fc0188191058a241438e8ba503ba226441e82390526493c2438ba90e02054a0eec45503ba10bc3838b9e858b20e444a823908aa0774149842f249e2e7c3858ba8846f077c0f080770062096403c80a31732079455f80dd00822e3c0a08ba301b6183430584051202224c1628b9b032208dc0ee8ba90dda1c045d286510e390b1644981e103be18343058457043325ec3288218854b224c306860b08ad08de449890100ee07840ef8b9300f2079455f8041171e028c06e80db1732024c1b7860d0c1610141ff85ff0062064433e81dd0dda493c49588a7090e10bc5cf829d0e0e1c745d241dd82a61154328977d1749054e2178b9f02960d3a0a0c1e103be2e4c306860b08121014327815304720a4c0a041538c9e20ec41b887911d211541c287a7085a2e6c33a8679092e2ea2051c07900ee0964306840903c207940ef80310146077455f8b99008234545c78ba30c9e054c5cd889b2a8a0ba45c98b91046e20dc47486aa846f1024202823904760a441378d1082a7193c0f281df03c22afc126860d0c161024202815317520fd411b83850f4e2e4c33a82e3058908de1fa836f11de23c443c883d08aa08e42178209173e052c385835082a7193c306860b081219dc0a0c6a9028223ba070c60d08120ffc2ff86770d52516c3be40a380f2028c07083f3028e17c40ed40e1814601e403b81e103ca077c55f8b9912f6010407180e1171e054c3278651174608665d286b50d0e15f4341950482a7078403b81df00f2079455f804101c22e6412c824d0062054c104964917260a44694415383c2077c5c7860d0c16102420288650471050643c8456814701e41b7807704b209340f081e503be08640a9804101462e3c5cf804317320a740a0941b29d60b0c6d48d6d05262e4a0a0c2191b1207840ef807700f207940a980a317362e7c0a58041171e0384071836f04b20934204840507fe17fc018829d08620504104819104720fc411b82c4853b19445d2870729a508de33a83f1106620dc94788e90f4e2e8c3458ba9249e1bb41a6419183c2077c5c78b93043a18ec35a8ba30cf6193c6d4414183be078412681e3064259245c982371a3a346c02e81410fde20140c8838d1a4908de1488d6a82a72afc0a98aca8433144c048807900ee07840ef81dd2f1e2e620eec07901470fcc0a381d2812301e41b78077088a112c5e0844d0c7a2e641f9814706a101e603b81e303c2077c57e83f30122074c03b809103c2078c0ef8afd07e6255c0f28aa7029a003c0518b0105d201e446940a383c2078c0f28077154e028c022895703be2bf40a682590122003c02883f3064255240ec8b150be22c246938d4b03ba500c6bf41dd850a19f41488d9b2d8635aa051c1e303c201dc0ef8afd04b202440a98b0b049a2c1c02782751606093c58291d70be22c24222978c812307840f1807712ae079455381df15fa02a498681e103c601dc0f28aa703be2bf40578b0304b20244580824f160a0fcc06d81dd01460e9c1e294d9049a0d340eb831d0be61af4a2a40a383c2078c03b81e5154e077c57e80af160609640488b01049e2c14126841524d902460f081e303ca01dc55380d504b209340488415053902460f081e300ee077c57e83f303ca2a9c06d81dd074e0f041e78349069a18fc0eb81e103c6077c57e81e5154e02c458480af1606179c2f99595162a2c349a5867d1b5d01de0f1809107e601dc0518219001200340a682a503ae52fc0e986110be617c40dc81b5082a0f341e183d101e2046c3a9834908d608dc59d8b3516722cdc59f84cf0e76369a235c049042e030211bc25900ee024410c83f3029a075c30881b9082a0d241a6863f0be252fc5e0800d00120a942f983c307a21d4c20b861503a6028c0f180af17424d2c02286b5046e093c5a48b43168a2d2c5a3842f0e72364211bc75303c62d045b18b5f16ce2d945b4867b0e6a36ba10cc07701220fcc0ee821906d60f241d3823701b6076430881b8846f028c04883c903c6079412c824d2ee20fcc0ee836b074e08dc1708048846f5dbc33942198146024412c86070812101420081e303ca00c42358219041207bc46683c307a22aec375884f15622ab4559867315562af405a81f3054a08dc55b88350e722212427cabb119a0f0c42746eb957623341e1821908d6028c048825903c6) (q (ReplayFast.packedGroup 6 0xe2e251848487130e241c5906c835316dc5b28983130e264c184873922f90696315862d0eaa2d942d083d3081a2e5c03381a511da1e7c0d48983130e264c1db8309061e1ce46c394270ec906a63cf8b650b4207841de92ad122e492c3b288d5035234461878393141d23b65b285a11442265c5258a97076a0c240f081871a8a49c40d441a58c5618b43aa8b6511da28844cb8a4b152e0ed40c381a51aaa0e3c6a248ed96ca16843cf88ed1306261c4c983b70e721d8c49093a51b0e0e346a94bf78c6a304c5b28d1117ee26fc4be810713952fde5b2800d02560894113822b1a2e2fdc510810715092fde0f08b650c3216840f7879f077a1d9448a8921117e4e941e9828f1a3a0c241948387142e283417a80fb10b625848f0934f06de2fdca3f91db14320d2c4d0812f0bb2155c37685289a3b18b437491869a3707bc0f882df0581345e1158b650c5a1ba44c18309230d34465b2800d025618b43748c131f0a30445b2862d0dd208ac7d24c1183e227544be8c110f8e0e34033826f138626ec66ac3c1073e10441414c138c6a304c30d861103de335468885bd0b6e345c1848add2215345e5b285a10c5a07bc3158a211306286c1de8765123e204c0d4806704de276c5cb83c10eaa283c39c904e9a232d9431681ef0dd2412a66acc1316ca18b40f78cd506120e344c18a0f0336341c37484791d19341e0f8831d0c5a18ac2de85b70e9e0fbc1cf83c10ce133560f79102982718d46094c1d8616283a609cb650c36184431681ef18263dbc56e86e898272d9430d8611001a11ac0954c1193aa240c4be4c0383e20c72229c42f08a52fe611581a096cb2d945f9c47708552fae0c18be988162ea640981a6974b02544c045c988ee1722583c1f1160e415a5d1c1f1030e425482e838f20d12e8602392a6973f01ac03689e2972f18ac0f88b969737173426785572c3a233a5cbc66b05d60a0a5cac03102cd2e4e006800b03e225c44bb83bd0eca247c40981a9030e2e461cf833a912f07c454a8aa1112e204c48f88d50e661ce41d08a48971f07c439987390742261a5b4c1ef03e21a341604b658c36184456e846b06352d7e2ae8882968b0fb4a0e4b4383de09144dd895d13de279c316800d13b61b9c09486cb02022c6c7b282331f492d0670f8e51066238d203bc1ef00ee34346ab822f1a152cfe1b3864d0e392ce616e80d0966f03c428087cc90a3178c210407d801205ac092807d079a214259ac00b24d52afe2f185b709e62b842108abf27a52cce004844b0c4e137a555c15702ba15dc5554b2d80562cb2597c02b065e2cb610a923d02852c8e42d88ab26a52c86077816b02ad219628c885b10c247a44588864963f08f411f83a6963b171c1e881b696372c6c7028e11061a376258dcb1b1c720c3c6ef4b1b86160c246f44b199c9e38341858e34962f17a42138b15896e2b22588c321253d2c3e26f951d09c51db63b686e8961b1aec585c4ff0f992c262398ac8960f42141c79064960b009c14887d89607049409382ff09ca4bc23e6c7cd09bd2c0600480c095ff48b45e44afd8972131460447cd8f9a5c6213cc7cd04f111ae3e6846a83231f340c84aed8f9a5cc2572c7cd2e492b8e3e694b888fb1f3423e4ae18f9a595a140c7cd05012b763e695a495b71f34ab442b38f9a0aca56cc7cd2a0d2b5e3e694dc95ab1f34a714ad38f9a53e2567c7cd29e52b363e6953695971f346ae4ac98f9a4d62563c7cd269916463e68590958b1f3495d4ac18f9a4a9255fc7cd1ea52af63e692ce910f1f3444344218f9a10821d3c7cd074d2aee175952a90534f6c41484d0956f1e741f0930a95670214ad44ab199f633f439b8cd48c1b00a43064aad82ae2aae1b7818091a71f34079845d0a7a1114224862711a610a45fe93c3096e13ccb8b4aa78caa49f2474c63d0e19234e21f8426919b1b0426d410ba7ce1fa408548a98a3648aa452c7bb23d52256329925e91274e5c3d94889a62e57da442c809242921e6158953090cb4ed4ae2485980521eea427c4ff2e6920ee31e9320907301549d746878d0e00f2418d1db005e20c241bc02f0f722f2241ac7670dc920ce35a866e8ce719cc91b47ef8612480a3f2c2911a591f366af8d5a8f6b1ed405246eb8ece1d42354d40105f51a1e3e687ae8d074eb4339d1e32791183644494a48c1711ec141460782de1424093446b8a0e14342104457aa821cba22ac575269110c62e092bc86a30a740be42c58aea137a152c21f05c2088214ec5710aee137a12cc5772ea508e61c98237871e40d20c8c56b0b7e10820a9c40f081a0c5a0a2c3f302b207520a0c15903ad04f63cc923f0f2d036e1ba811d02f902ae08f93368147159401c86510fca0342048d06f2dae465203cc5a51106232c2c7407780f20dbc05583f3028e0d2403c80ab028e0fcc051836f00ee01040578ba080ef01e4055814706de07940f0807707e60ab405180db001e304c12c832115920504ab08ba101e20a1405d94bf03ae2b1c0488acb0bce2b342678d8b1a7a353c6c08435027a01741c694570fdd050603c80ab028e0fcc05180db042e585206dc20900f202ac0a383f30146024c1b780770c1a10241ff85ff03c2079405a80b701522b045d08ac7297e075c56580470be62b14567842f0cfa121c14f8859115102ae051807906de01dc0f081e503be) (ReplayFast.packedGroup 6 0x2774040898483cf003409481a5009e01242638421174600c436281f106aa105420d880f050654b422e8d5d1ab205640f38a7d145a285c4f3896d131e04d407c81f31e79079e00681591abe079c4c2897f130626440f9876d026a3cf26afc96112ba25bc3b681f31ece4c7c7af480f834a013c02484c708421b141aa8067010a020c06a91d9001a04a45d1804f006207bc22e8d5d1ab2056440789ff145a285c4b68a7d131e082c07c8d5e901f00340ac81ef101e26044c289831322255c105876d1abf04d479f480f8b5e079c4b0895d0eda07cc4074d5d9396256c0f3897c9ab317b40aa854e870f0e1c2ef8d5892070bbc0f789029ab707bcb634d59871a0e3c3e4c1c90f921dea6abc7a305b621ea6aac5d90bbe2a426a9c6cb06c61c6a6a8c11d062d353e1c6838f212d352e1f4942e9a8b360c34a4d258c5a003469244f78c5a003427b84de9a8707b40f781f102a60b0269ec36f1a770fd41a54d3783e242e4319915e9a530b8415f4d278e8619aa692c5730ada137a690c5930c5618a42c88ac50d5a19ac3a186949a2f18b431586292baa1d3a683c1a50c521124a0d85e909121082601c47b08552fde00681ef02ae50c40ae4ba38c5a003426f85e109c12e4e7e88633204d2e3e1148015106d1f760f78031006a23b2257c4af0b62033c3b189170fb92d9608f92b891db09144df476d820e04044ab45bf8c5a0c6c1ba972289fb00340058a45030a2ae227dc1ef04890e264e889d30c9627120d8c2e7254d06be53b842f14b105160a281d8834b18ac5f985bf0b7a06941c48670834b06c40068bf30b6e13ec27e81af034a42fc39ccf5d061a437a352ca4d0cfa27da1c4c62b17e616fc2db862d071106c63158bf30b7e16dc0d2862d03e21d540d88a450c36171c8558391206506beac281af0d4917262df842a835f06bc9428d2f035e172230dc2390b8f07c48649675208106be0d28b650c5a18ac2db85c11a0e283c0d78755071a0e3c82041b18c5a18ac3aa974e835f283c4c18a210c5a18ac50d8755030e1ce483641a58c3618440d7846b035e069435281f10c3618440d88add1ef106c60d781a50d4a186c30881f11ee60c3c56e913c835f069435281f1035e06c47bc913d061e3dca0d8cb650c5a1db20d7cb65001a18ac09581af036217142e38b970ce11a965f98b650c5616f42df85c10b6e23b450d8983144218b431581f1141e1d540c3873920bd069694c81a48b433e5c1849178874b211c4048194834b56140d28b650c5a07bc31585a10b7a16dc335867105de1a941d286e516d30dec12143a596ca0e945c795850c5616842db8a1b0c5a283c3aa8635174516865c79585074a06940f781f10b420b9c5b48c1105052da65b28a170c5a1ba451086190c22019c23e8b93299a2da22d0cb65074a285c3168b8f2b0a1ba451081a50c32276c2d094cd04de2da64b08a1f01f61b1c3e345a196ca0e940d2800d025623fc508861906f20604020893d096600c450b862d171e56143748a21077a16844ed94cd04de09ac50f80d30d8e5b7c3ee489783e20f0414143a5ab0a06945b2862d0c56225c33585bd0dd22da41d24b9386f2002c047808b05ce010495343a596ca1864308862d001a18ac0f8866b0cda16f49e185b908fa0b9c141812b07821d5460183a517ee292c52086cf20f9225e0d281ef05de225c481c3790485225e0d282ef03de090c5c788972b0a25dc07c8361001a2d9409281a50c5a07bc1b6837b146e2a8437285690c6a3e147b7832f06624c44981871a912f06941778b8f2b0a2d94316800d03de18ac121840f082a0dec1bc86e5024a2e4c48186c90d9e2a0c2de85b70ce2345c44b490383e21f1c4818f8500ce09bc1c68283073e277a5c9c5a10c560c3c07c810712da16f42db86711726345e0338b969827304c184830f230d304e7d2830b1f012e3e0d28c132b0a34842db89930b7a2d944c18997076e345c17785a10c5a00340f7800b0c5607c41218245081e0d541b6837b06f200c43388b8f130a2654372812512ae2e5c3b186c90ad2022c06a891b057e3aec48087fb130253140b382910666442a690c99705de2d944c186190c5a07bc374898f299a4cec4ca891b06c615843fd8243048a0de401889571a3b04040b44d1785de07bc6084c1396ca260c0d286190c2218b431581f12b0a265c335866d0b7a16e423e82e70dd2263c4c982830d9e0f043aa898720fa1ce41c691929823105412141a5ab0a0692601cf8706163eba5fbc3a5148a16347c84b6986120c3c8bc41a5834a341c5fb48ed8ce21a96316862b071307c41e08c032d621d3a0d4c62b0ce106965fb85b718262d94316862b0eaa06944df89d512fa270c4e781870e7241b4184830b1821069631585bd0ce2089c11285b716ca16840d281fb1442260c50783bd0d4a0e1c315862d0eaa0e240d4879f0d4a264c39c87631b0e509a352c79f03c24ab448b924b11aa0e4c0d341a9932e2a5c0f0818725b6351493841a58b7a16dc1128227034a18ac316875516ca06a4510899714962a5c184818720c506a611382250b6e16f45b285a10f3e06a40f083bd0d4a283c50d81870e7223548368921070e4e92352c79f0456089c11281ef03e20c241878765122a247449088a111d64e941478389148a28f44fb8d1b083e0b7c33a80930d4a291c5b48a3f0b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc2fe85f70b9600340f7800b12c625844ad896b0bb6173c4bc89710f2e2b0c3a18733067625dc17983d50756360c3b095bb124208c49d241eb83e20df420a841b03d6128c498896b0952235c4b489530c1625726b9c03912cd254e1be84a303d625ac49884a911ae25a41bd895b06ee25841b8896303ce1c8c31681ef0c5207cc4a986e90846111c4b380391b0e36224a9c37b06fa128c4ad837712c207cc13481eb1262003400584150db604a44b6954312a535366d28d829a273d5c1178f6092a706940dd89570eda01ac73348d786fa24c41bd895b06ee25841b8896303ce1b140d2800d00160d5420a841b081e11a446b86db025225b46b9895312ba02340f981bb0eda399a4a9c00d03de002c0f886650ece25cc1d0833b05e60f541d58d83083a08ccadd48d792620b640f281f106aa105420d89770f3e0edc2d888d712ba0a0c0338765123a24843e293a5019e0f7404991d912bd235e234862b04d219c2251c1eb03ce1c9c36281f106f60ddc1be8355082a106c6d884a3137e272449b84a912a60a0c4dd83b305aa35344e3806f1a261b6c46b4d13937e06940068129139606ec2b181010b5625f4689924c9a9b069431484bf0842119c211844b13962b642f685eb0ac6273c4cd89d70b4635324a9c37b094627240f589370952254c23d89c692a7019c1bd893706ee26fc1b889c103c61b1400581f106aa10542078469011a235c36d87670cca272c1d089d10ac616ac4e187a305ba382a46bc8d713a9128e6d781eb0d8a002c1bb837106aa105420d840f006a24fc49e89471bb6019c23d8945011a128c70e86db12a6235e1db85b111ad387649e81e30c5a07c437489490ece19942b185ab0742253c4a087a305b6382e1ea93dc9bb724f40f781f1050624e40f995bb05e60e7c4a04daf9b6207ac006837706fa5ddc6c54da99462286c1798a449b17079c391872706f60ddc1b88355082a103c6c586db1b5227044df89cb1b4a04046ef4da99b0636a46d28daf145a04046f2822b1bb136a66c181a503de283449e8a151b52285c25482d91c4a376c2b1833301f6059c4c187fd03761f14ae34d8b8c5a1ba427f8d8b138226fc5a08da50c6638126d2cdaf066236947094daf83de38041848dda9b1707bc6c18d8b08ce36bc30a8e251c3238046ed8e1d0a920c2428c8a189b17360c0d2862d0c5607c4314844b27ae2b9421085ed0bd6150c3a783a11b1637cc5128131134936c60f581e70e4618a41bd837706e2111c214850f27de36c451389c51b22369c5a08daf045638126d8cdb1007600dc49b4db18c52111c6d38daf1b1218cc71a4daf9b5236bc6d28309138208ac6f24daf9bb2381c7098e0d1c160cc428c93b1164536a650689bf16820cc41158e129b4f07bc70086331c3d369618483311bd52d060f78b409b4308ac6ed4d839b0638126cec39f1475362e0f88d8b1b3a36041158dfe9b3b0e441c68e2e9b2707c41cf4d91806a00ec4a141eb801a0ddc1be977703d52e461798b909b1b17ac3a7480d937e28444c18a17007620326c5c1ef03e242641c78e269b0707bc6c14d899c0a42f422890c29b0f384c1988e009b07385c1158e349b0307c470196891c0935fe0c18fb49aeb26f40f989d89adf10bc0484d6b865e0cc47a74d65938200ec51341eb83ce07ac261841b08f603b20f5c1eb084d357e2f685489ab3270409a89cc931f263c5178131135d263e09981351345228e4c48991085e2632410c10101f2263a243c3af030655e20f5c1e70e4e1b140d2862d001a07bc005862b03e218a41bb837106fa105420d840f098e108407680eb08ce019c049842d089610ac2f085ed0bd61b6c3a780c507420b0433a81b703d6228c243897112b2208419d48a3943626844108a0e890f0edc6ac88a3090e1d9448e891f113a204c987898b131a128c23744878c0616c42438a5e9ab30edc48b924b0eca4c3c2d8898a83d728dc5108977152e26dc52589970b520f7c09883af030603e4abc41e78e461c9c36281a5001a07bc1bd837706e20df41aa80310092013c26384210b96079c36d8d5f2636108c27f850f1ab205640f58d651ad62a3c4bb89d5026a15746ae816704161fdc504881723b202bc04989b707be07326b5c049082a106c1db8d6f1ad625a44b585b1094635cc46bc8d70ec935ce0d281f100ce0a0c0dd895d00e2255a6b7c1a503e2105420d8a7114c616c42518765123a22742378067050606ec4f48071132135ae01881ef06aa105409a855d1aba059c3fc89170eca16c42d385b5138e29944c5820b2ad627ec06a91d89acb258c5148a37145e28ac0f185b109461e7c1db855d2dbe220a0f5c5cb034a18b431581f1082a103c2f185f10bde1d3c1d081b71ada07ac4b189f51452261451b8a2f1462268c2d883bd01f20f8c0998d6483d707ac6b54d6d816647626b5c95f130228245008a03133e0ef42da80f9026a0f7c6b2c1852af107ae315862d0e9e07ac6b0c9d5139e266c9a389c283d707bc1059047153225c40f58a889abf06940278049098e10841aa89bf14421e7c4b081e3141a172c018800d03de108c22e84ff142635642d88159143204d42ae81670ff63574467820b094612b44f98a1529da28726aecfd51fc214647ec41e78e4e0df41bd872306ee0dc40f3842a9747256c105895e901b25844068a0e901f) (q (ReplayFast.packedGroup 6 0x2c0f88415081e1ca42518afd05e60e844a0803506753606248837d06e20dec118890b0c3a079c0f78415081e1ca425182f303e2360401d8d911476132460483a09b03003400581f112ce0cec01c83a112621324604449186fa0dc41bd82311216079c0f781f10836103c16084911a1636046d78ddb12be259c33d803912e613244984ddb807636444fc84c90cf6295a6d7c96b0076293a6c0c1f1213207bc685800b098e03046c08da592be00d449d4d81852e358677486351e05342e894823321492ade04c8efc9217258c6b28035098e24fa248cba3041600ec01a89f9098e24ea116c23103ce00340f781f106e20df420d840f045a056448582c1092207bc19b81f11632360c46b822b065e380c14989f4921700341be8371045a05640f781e7066e1874118862d03e218a420a840f0e522c646c188d70e261e04115832f07423604512422d83ce187455b823106e208b44854ab78dfe1ca219bc3371c2d242e51c81f1082a103c6c182f3073e2932116c1e7163603dc30e823103de18ac0f8837106fa0d5420d840f0e522c646c18337045608b46858e111c060c1c55b84911ade242a55bc1ef03e219d4160829312be27d41978ab70ff6058a19bce2306163802118c1e704620cdc39444919c1e36bc71b4337866e0ddc1bd89bf03ce0dc41be856f0af2013c2484231866e0ddc1bd89bf06fa256c0f381f106e20d5420a841b0e4a358411884bd097212ec25b84a1009224dc4e289d11b0e2c6c2b382dd050603dc03393089ac31c941bb837b137e0dc44e081e7034a07c41be8415081e36946ed804f098e10846f787830bca17cc3b883a11ac137be39281a51b4a0df41bd8ddb009e131c2108377137e256c1b889c103ce18b431487130a8a17b44cd8131202e3f1c1858ff89bb73694392833706ee0dec4df81e7034a00341b8837d08362c6c24881251b621084076854101064d926d8c4c3098e109a6d7c30b1ca536961bd8725066e0ddc4df81e7034a0dc41be841b081e012424886ff1b6235642f684211adf130426284269ab324dc02489c912b62704006800b02aa266c05f8131012e36fa248c95b001a05646ac8ded1be20c2c6fc433786f60df44ad81e306ee26fc1b889c103ce0d5420a841b081e12446d28d6f0dda36bc26384c5126e274416e87a31b621bfc6ac8d9313860bcc1ea83ab066d36c64e88937139207bc005862b03e2275c4858677058226f406080991d823bca6d7c95b138a00dc69989369adf55040f387288e4f0cc4391cff70a323fea248d54103ce1ca41be837106f6079c1bb89bf2a8208c40d284210b9600c44ad89c103de002c0f8841b081e1bb424885410dfe17b423389d7133627141f08131006e24dc0758093018a0734160881f0cea24b4927449193920694210862d001a18a42258713139a119c3c185e5138a273c2718d6e84630694210862d0c522af4b80895b138206940068421157a17c42f489d702aa263c4e686f503d7400c7e8830b205d079e0d2862d001a18ac0f8837b06e20df420a840f0e4e1c8c0f582310ee612444e0895b03ce369421085e30be217a44e784e302aa266c4c789cd0dea3fcc8019021070e133c4e189cb07421b6c3a74da5897a12e46c5c9371b1300dc4e241e786f60df4248895b046207ac0f387230e4e06941b88d8b0842128425e8d890972159c4e24d8b92b6270400685f10bd205544c789cd0dea37ea6c4c49106f624dc1bb89bf06fa256c0f5862b03e20d5420a841b097612dc4e882dd1b0e0a0c33580670db64c2408089ca9b0f18ac337449183d6079c391872706f60dc41be841b184e12426a6c3091c192886199832f1c4912460d2800d084217c42f481550922258c4ac896f027625a2248c1a5084217a42f8898f12d2235c01a8d65127e119c24880ea91af07bc46b8df492d307bc2fe8b4111af37b41158dee8bfb07bc25185fd1f7e17fe1198fda8bfb08a446b423183d6079c391872706f60dc41be82310bfa0694316800d03de108455e85e30be217a44bc8a3902aa138c4c78a910bfe119c6ae8a5d0076360c1988dfa8bff17c44dc81ef03e2106c207848f09220b040758a0b12aa082c04a80351b8917f661381ea846306944eb8c27157907ae3918727034a18b4314837b06ee103c0f585cb084208c44e485db0baa173c4eb89cd139e1e5c3a186e909ae4f5c2a442318e4e06940f585cb084217fc2fe85f70e461b14316862906ee0dc41aa840f0462283450a85db0baa173c5118a1914361e5c56187430e66283c3748a2107aa0ec426b87610a92248422393a5098e0b6449e4231881e0d541be837106ee0dec362872303ce07ac1188727034a172c21084151b0e35342ed89689a9b360c0f88a2b05e60e7c51f496983ce0dc41bd872303d61c9c0d285cb0842103c1aa837d06ee1b141188d871b0617ec2fc81f1082a106c2e78d4d098e25a46c582d901ee4c240b480670ffa0a0c3e280d1012602648ec8d751c1135360f585cf0baa0dc41bd87230e4e06942e58421081e0d541be83770d8a079c1188d87001a18a42238d892eee35326c4c62d146228e451787970a921d0c26b86e89b0f07bc01d80350946254c2ed85cf12d2131c6b28a5d14aa0bcc5618a3a92d324fc4aa894d05e62b0c4a04953949e131c4a348d7845e0cc487944a3ab7608a411991068463) (ReplayFast.packedGroup 6 0x4b3e20b841b06314aee95d90190a7a467295dc53b0a7e4012956d445024d4a96a7e8126a54715c4093529981ba02fa94ac44b2b3a2af2948c6bb0a06137a940c90d0a42223447b963ca4e30b8caa74e5387f6394a3a9cb1d036e16ec3a94f618bae3d82717c5d71c5d49ae46d83d90bb204cc3fb925f902e0722926c2ef06da0e9a61ad33f00d630d291fc7810cb21a5a91bc79f07b250a2916c4b31ea5077625281dca3f31e741d5873b2815044e3268113167d47ae94580390c9e5822897c5df014219f4b425103a49e5ce414f50b586f209026c0c38501420f8c6c0509587be17740e64d6b87460c741f58262846335ac1188f3ea10b0fe43cb503d86120c3481e507d89f210aa839c66b2b2e19ba837c33126c540de81b863320e541b61f48ace846f08dc8195065aace4cac59c44078fbe1f143fd88d1080e059a82ec37b074d413e18e83a307d6519a0cec3bd0339412e2ed8fd5894a1f027d7c1e10b6a518446a4f8785de54aa138c3d104e13e160a481d69f031b6c3984f6f87b2072a7b0c6ef0ef53d5e36d872c98af179c0ec4c3d98ae4e1461e4f53812a0b3c0684f5182620d6c0b34d538ac2354a786c4cf0b9a306a760c5dd0fc10df61be857d02fd3a360a38e538be6075a71cc4bf08412ace2618ab29c6f017c91383cd011538d62be837d0e5938be37a877a9c4f12b435341dd8baa077270ec1e30ad21f0270cc42f026a14a270bc6ff2781384637f94d2967312d459c4d1d86c23472705c3e10ef5380625b842109e619b432a85949bf304cc0b34d9d89660d84a3a44e9923622e42744d738d7e14dc2714b918b4e1d92510c29905263c32478c3eb074d20f6158865b04ce18eca7283e915951ed619a8521027d0e8697a942283cf120414c87b483570dc4314862d03ce06ac1d086130bde17a438987288e4b15e425c8420874306ac0d29541066f309c210432b9b2235cc498423186664a8a116c1ef1442360a0d5c231034a00340f7837106fa08b419581ab0742360c19b84210e4a15bc510815911ad0cde19582310742360c0d5822d03ce07bc314837706e20df43098def1b3a235c223832f066e38644b09715026217b44d043a183560cac116823103ce069431681f10c520dec1bb837106fa105420d8049009e15e4b9784210dda172c1d086b50cea1e349a5871323b202bc29b809301aa0a0c478883d12d629ec4f289ab0f3a0ecc1698d38907b0d545c88df903c604c441e4df992f225744ac879d07c249441d982d303be4a425c8c093034a10846f785cb06aa37e44ae8b9103e63f0a6fcc1e31bf220f64dc899d0f3a0f8441e4df9834a0f7c0e6881b103e1fec496816324a203dc0808511150d23c64b08a15144626841f0925102625a0a1d0cdef03de07c420a841b081e37e41d082c101d223c44b08a15143a27cc33d820b1fba04c409a89a10bda2862478c1f103de37e416088f11c02382c1059099052e3bec1858f029c1706943158a051aea27f433b8085141619ac3c187709c0307bc70090a30c62429a700c62d001a082c6ed8a050cee282c3c185eb0bca280c271974e91e308ec85290c5065e3f3211dc23b045647341859184847708ec89741ab865608b411881e7034a07bc0f8837b06ee0dc41be841b081e258c5068a2b03c606ac19b8049009e15e4b97842111e228cc6fc82c113ea19ec89790a504770c2c88441ab86fa0dc44b181e314560ddc506832b045a08c40f381a503de07c41bd8355082a106c207823b0092013c2bc972f084223c45198df9058227d40d5822b074219ecb8290b4874307c420d840f03de37e4160862d001618a41d080c50be61c4a6fcc62b0c521e3434a48f18dda28ac0f8862906aa105420d86b50cea1e349a58a3923b202bc3ce80d513460a0c1f389dd107b49441d982d3252108ee1b88377141a0cac11881e7163208ac3188e10835707c45068a3313ea0b6c1c288ef11e2204c41e823b03e62774141808500ce203c51483b501f216cc0d54df593fa29d433c8a7a9be329cc6d4954c9bdf00340aa85ed02b1376e515820b13f92e8e5d18962865708b411881e7034a18a41be80312a8210841958ddb126200e46ce89669bb708b40d2954108420cac018823103ce18a46c88d9d8e52119c2a0844a8fbb0eac1db8a4a8657106c116803101d61f7411881e703de07c4314837b06e20df420a840f09460cac5c8803b1aca0bcc6ce4b91801a002c0f88415081e2e444b14daf8d160b023eec031045a08c40f381a50c520ddc1be841b12c21f7401d893d142203ac2bc832b0841360697b81cc874307bc005862b03e218a420d840f0bd617b434a82c101890cae2bc87292caa119a116c23106ee0df411683a112c21f7401d893d098e2842116cdaf1a660df41bb837b092208b44b08daf1422159c50a8371141a1874250823103ce07bc0f883550836103c49e8d8105b2476416080930cea03443948d830fb61f7c3f186ed251e1fec47781670f4e0cac50e92510d16288a6d7c37d06ee0dec248822d12c20dc4506861d0462079c00681ef0c5607c4314841b081e131c2628d8105821a5439486ff02b2286409a88d69b0324f450a81ef001627cc060820b01323712485c1ef03e2106c20791d90582024c33a948489230124263804e874312446c084c706fa0dc41bd8231121618740f3800d03de))) (q (ReplayFast.packedGroup 6 0x2e2a189c6f50efd068e1d383a90b46133c14d83130f3a068c5b78b5d16ee1bd421791a28347113c0d18c97274e327a227c12f026604d40ed8c0e8627333465a8b8d026a068a14dc4cf0b46113a0a6c653041215543098675269656ecae3814d0b46133c14d8313089f13a45c844059932568c5b84313899e168c1898c97196a2d4c3ce81e3080a188c0968bb9089d10166368c4904c22b9c64943138536133c2d18313080a0d341f483f304c2214c0f1810106c2068c2758133117230dc5ff82cb2a6d214e5c68b131695101614d85cd099e168c09781a3171a2dbc5a5879d10a61014558862304c22c4e5b38ae7849e1cec8ad4ab1899e168c0968b13020e113e5cd8f9d089e3e2a429c5a3025e068c5a582cb07ca1e7442986231626078408393050815214e5a582cb07ca09845b3824f1afa47e20d1c10106c213ac0d181648627133c2d18b3d18ce314c0f1810106c21e745cd84eb096622f4573869d11b605945f8812f07e602c40ed429b87520e9c1f4829b06260ecc1d58c5086270a6c62483ad19250a6e1dd83b7076231020a6c14d05360eec1db8c46853731941d98cb0829b0534a518c7f171234146328cb107ca0b2c0f183610f3a4c2c93f8201062505362d68765122a4a3c429814d18d632cc62383e505960a7c0499296829b568c5a48b8b16760f9416585d70efa0a6c39b824d063a2d8a03dc2ef0d6a184cb5686e90c4e2ebc35d86c50cea01ec10b95c719ea2dfc0a68c5d16fa33ec6528cfd18ee078c3cf83610bae0f9416593a528162484558819d0c462f5a5bfcb7f18be0ecc6534b7f87760edc621414d96fe078c0a64b7f97022fec5bf414d8d8a2f646308cff195231ec3cf8b9106c20b2c49093a507a60f8c1a6814d18512f662e682ef0d6a19d43ce8bfb18be329c63c836107ca0b2c20591f90ffe335c1f48623069a2f640978c1e97f7173417786c50d6a19d439a8b91122a4a3c0e0877d07a60f941a68bfb029b05348f94cf599ee316c6518cf916f631d467a83bb03c60d841f282cb0ba21cd4a0555c78c2618642ca51f385de1ad43748627269618b41f991f30c26076203dc2ef0d6a194c33895292b76092ca1c815b009603a403d80832e2204b407a4f1f885e025c78f4483885e129424154cd826604d46054baf85de1a2ca9d95ba8dab0bbc1bd86d488330bbc35a8baf08311b56a6686d50e5d2ebe177837b0f522ebc36ac6b72b29106617786b508321b5433384248dab0dec36a85752b2a1cbaaddc2210485568ead1803104953d1e28c8f468833199c20c8424ab4b1e74acb92c10ba232aaad1cd1d2c1a4ceaaccc1df03c62c9aacbc5d72ad5565697494a0ab0f1e0c3c3872f08361ad2ac2c309061e4002ab5c79d258155a61e586dcaac3288c50a89a12a9e27caaaecd7503e626744f889e52a9f0f8c8974e998af210a26c8c1ef1b2236826acc0f901f6285a2e4c15f1b163562236c46d0cc606ac2e48e98a59b0bbc12145c98db64b32236c46d0b9116ae252879d0bb616aaaa2c79d0bb6183a68ec5631a3936866f28da11bb154de3ce83e52615502e3ce940a88db11b446c92cd8cc610aa46cc6db259911b631b86b50cc654dc23686db085516ae2d5855f11a2227446c55378c6e198c35a841b0ece3a62895c229045638b2711d0a71c4608cc895530f85260a6476452c98cbe342c710465f845208ac72645c98cbe172435e92c88b93197c96486b70cc6172420a8e998e6215d42bc84249d133d7c7d0830b1efd1dfe1f0877e8b93198c2e487708e534c3c29346d39d12582c74c446d882e106c236465f8cbe198c31786d32e5e1ca42ba842497df1e741ed8bef2e7d32061ed83e1190154c601d8168aa3b1e742eb86f525811b761bb86dd0631542e1f3877a96132b642f08b08aa13185430e854aaa0f14dc604950589821082a81cac1084d53f6b9795870e5153e62f185e7018953ce35c865527a12afea5986bf299e2afc5fe54eb805a1b5aa74c53529c713e42104c3585aa30d291ac0552469535604594d5011953760f68ae28387158c0e148298a3a20a2a69c4b9098e02faa61c6bd0c5e18f423354b98a0210a2a54c6c1166d52260b58154a7bf1474a7493dea61b563c9868446a857146426853898a324e2421e92250d9650aaa42c65918121a7c1729648a8ff14ac21054758bc2166aa2cc003071e4fd29c3c7170a420ccc9c35457a6b6351c07547c386621f0aa2ac58d229539fe02e8e7ea52f187494b523380aa00bc9195447837a50c6289815ca85318f429d941589c6500e26f844b2b3a178c2db955d084130be1d582f3185e21cc1cb53dd85a60ecc20553c986b604d40b253c3830a069a9e0c761100213aa9dac65729512b3e1f58acea75f010c9384b5f83c62d7a571c3bf15c54e9e2ea855d03c612942178881117e14929cbc5e3096e1082426c6cf2676041c42653958af21cb29c2c5e915914dfe2ba96e8a6cb103420b82bea6b318dc91f535780b65a82986c5e926192436486939528454d4e02c81bf0a364a229a6c00f0c525574214534986e21c143d45347a7aa12049bf94a4a6570b84120840f057d09461498250a64f0dac1a5840d0631087e320821ea6270cc49c5530f918624a2986c427085212dc23552f782520dac96a52f5a87205723e8c7d1007d4b6eaa9834107ee055296ad5030251) (q (ReplayFast.packedGroup 6 0x180e3028603156233dc7d78bd490df4a0c32a87670cda130435c86e310de16e4210856f25f6165a558c5af0b5a2f6a491c6b5082252ac1cf47a58caa1d9c3368ac30d0a1e92437d6ad062a03dc32a87670cda1ae437183770d8a1ccca79959307de0e9c357879b0dfe1bf4317886d94fa2a3c4f483bb0b5a4f02434c2d709621aaa429cfbd0f023ee23bfc1e90ad20d0e9818164867b0d0c19e83a68ecb4a9426f475b8a0604a237dc63d2cb51b4e369830d0616399a36bd38508911b5635f84e28c474c641c983a48c2f10ac21384b908d509661ba82588b2b017c06a974a88db00bc236452385224eb40139240842f0b841f882170581042e00981610215007e290801f02c21144a8786d689d3190410e4483804600443dd446d8422478c12844438662084a20cc767084e4a0c55d866a87ff05ac0254339817e55fc06043118d7e528215cc009161905e623294af02f203a411e804e853700549c84249845208cc7b541a3a1d20c34860415b9e863d1c7a7414d8466304a03dc46d06f60bbc35a867508321b5430c86130aaa15bc2ba857d0af201ec39586ed0c6e0c440a682490bae110c1048bb503460ffca76821705720ac415d9523179e1afc0ad81db0536566419c8b5716e62dac5938313085e04ec227c929118614a219cc623299a32fc6058cbb07ce1294217959720161d6c807429b874e0ea419c95a30d9e0a6c27443398b5a056c0ed83a90bae0ce492789271252245c46187630e6e2d34294831d1915056e0ec815a86730c7464041a38daa15e4221837b0e56053412486370dda15f42ba85550c260bbc0d182090bae19d4a76821705720aec22783e10626188c4948b5310da0d5c19c812f0276076c598444f998e2d746448cc3197a113c1b08101085e059429488bf0fed110e1778b6884930dec395814d062218dc37686d50af215f42ba85550c2619d41778443171a33a465a8cff034653b467985d5085e09243fb88a1117e077470c852901263334097813307e2076c61b4249820234749e4803104923332221c37b0e56053418886370daa15e42be85750ade15543cf848317022dc45aa85ad0d9e4cec48f83ff29da110c5bc85d5085e12946c787c089070dec395814d0c6e0bbc29181a30daa15e42ba831119ca2a1c2aa86130c3219d4177837b29da33bc2418cfd2b2a308435f8594890712942ea81e30f3e169c44088a10905148e0f1879f06f61cac18886ed0daa15e42aa86130c320bbc2d695a3189632641dd83ff29da32842ea842f094a2d7c4408917117e1d8c2918733099a133c2ca8cb287ff0dec39582ef0c6e068e37d837b2b75053618886d50afa15d42b782ef06f605340d18cf8862318dc177837b0e021a2cadd414d8c6e1bb436a85790afa15d42b785550c26186433a82ef06f60c440a68cf7195a339c1ff83d307c20f941d38cc90c2e31f21ffcc630cea1d941ff8c2c8ecb0d841d9810103c61e742ef924f125224bc3fd93a51a3a05941658031026231f41248cc887ff0d84080879d0ee619d417783ff18fa53b41fb8cf124a224a43fd8165080b04bc0eb43ff86c2318c1d981e30ca60a14165934b08161ffc68e8031006e2bd40589456829b19d436a86190c2615542b785750afa15e418881e30f3a1dcc37682ef07fe1014142876516fe316c6518cf505960d8443d928f249e1de42ef87330e6e30940a68cd28ecb0bbc36a856f0aea0ffc0f186ed0aaa184c30c867506f616b4ad18c4507760b2c3b285fb0bbe5694602877f0ec6248c3bc477f8e661cdc0a68c8e8ecb1b542b781e30f3a1bb433a82ef06f6493c49793a506b6321c37dc6fb2b2910160f1879d0cea0bbc1bd84050b5a568c64a8c6929da326c2ed84a5258110160f1879d0cea0bbc5bf8c5b1946338c63a836129da33b42ed84a524a255ac49785b10b6a4e946758bd505aa2bcc5b48083057634521ffc37b07a60f841f283a707fe568c662861718e90ffe643861718d10c463ce8b7b16a22db45c2933b0b5a245448f928f06220ffc1f2904b168e53b45ba43118dda493c3bc85df0ba21ccc39b8b2917062d840a6d4d9299e166203dc2ef0d6a1b542bc857d0aea15bc2aa86130832194c33a837b08da1c8437496ad16d2189c35d8baf00f605340d1831116a22db45c2933b0b5a245448f928f0eca53b4ae38b47080a2e0a3b2c79d0d3e2dd415d904b03be50e4594431185de1b140d186530aaa184c30c86750eca318c6568ce7076604043bf869f19e2085c66483110b461664680431187c212942ed836103c61e748259545258221a434e8311066605923bfc36102020ecc0f1879d0aaa53b4ae38c7d1a020f9416585a3274a22f4278476583c61e742aa82ef0b5a568c6228c9507761d9448a891f251e412c64d94ed2b8e31a4655840587ca174439a877c8347340c65795a3170d0536236837b08320bbc35a86d50ade15d42be85790e422da403d86132d5a1ba43138baf176a082435d86c50aaa186433a814d29da085c15c82bb074e0ea40d184e90efe10142ca8d04880b078c3cf85ad0eca568c202891f194217547ea477f874e0ea4311877f10a6165466548538f3a078c2d687652b46247c8258c848eff32f4ad18c828c471bd41f0835b026a0c4c437833889d313a431189150eca16545c447658b5a1d92311d28f062616545ad44e98b2a) (ReplayFast.packedGroup 6 0x200c4d3484d935e290c401c1830f91113e006800b0ab2200c55c89ab07b610bc227877a900715643e4950b030624a451f88c3085e14a20e2c629254206ac31687130dda0694006862b0e661d443a783e9055a04bc0ab857d12364e5c42685fb158617dc40181c514b62a3c4db8a790ab210bc227950a900725ec4c885f711462624a858559089d17ee0f888028bef17dc2fd41c5909a18a40d2862b0c5a1d3c950800d0e2606ac3a883e9055a055c2be891b272e1bb439985b5158607142fdc5fb0bae176c5588a52838b18a4950862b0c5a1d443a7871307d200340d582ad02ae15f448d81a5272e2b0c2da81e1109a1e7409786ed0e662b44a858927122e071460a4ad1935e26ac55d89a6958706ac31681f1073e0efc39884230dd1213631481a50c5618b43a792a1001a1c4c0d5875107d20ab40ab857d12364e5c09786ed03e22a444dc8aa514f617640ef879f073e578420b83a9077e0f0c4f88a23133216d455d8a5d1742275c1af81f3109a108c5434abb8ab210bc252969f11011f266aa83e70f912ad66fa94630cfa19ec54f4ab194e226ac53d85591a61246e314862b0c5a1d4438983e9123619c2557c2ad2962055a554c55f0ab229f248ec48d0841246e0f895e089fb13f40c38183136109de3d187a11535045608a82770cce10aa2d5c62f0506271c4e489cb138a275c03385aa91eb0fe41f58750917b179c8eb48b98bd6545a45ac7550bca1d42355c4a70d55204e25b9397157a53ca400c1df03ca2b423d2d3f90ebb0fa41a5460b87f603121bbc32b11ad09de3b382772e5a10a213bd6ad0d721d9c3718115078e0ddc32a866b04ee0e9c3c296ad0d721d9c37183770caa1d4408a83c7074e0e743054277822a09dc20886b90ece1b8c39086550cd611dc23884210f0657843a847298c66397a124cda10492344a382c0951e611c0e0de8513131e04ec4b146fd93322604aa7898c8c13177cb4187788c0b245c3ae46038d6a187439744ef8a3a0cd451744ed91ea2ad455480a1155d045694184ed29e616e437e93970caa1d9c33684c10842179c30286290d721b8cb5683770e5e337417282f101860b2420885cb0e061c1431e8c210dda16043a883bf0702045417f86c50e66248c1cf83170012519c07b84ef02ba4b2c0af837d048e00c422687a50c061ca440088130b5e13c445a88bd251e205445c933f189a319c5f88c590c1230fa400c5ad09e220043ae481397a62f9c5d38bb3177e18261f0912e8c0710842e587330c0218242ab86030eba245448e891f251e1f144098ab112362f747058bbc95632b7ca858af692374cfc61e80d08f4b4844aa68e9517a22bc40358c548e531ca455885af0b5a2e9c09d8bbe8e5313c445a88bd11764a3c40a891f0eba1ca43d288b9267e2f9c7058bbe91732bec7058ae88f4b313409d8bf08e53318c57a933f17b51bf635c87671d321b8a302d28309da53ccb5687670caa1ae43a883bf022a1334336927b0c5e002c3d244eda50619543b3866d09821ae437196ad09da16e437e44eda50619543b3866d09820ddc35c9593077e0fbc1d386af0e5259e43908604822b4a0c32a87670cda130435c86e32d5a0ddc08a862f034a13b4a79959307de0efc1d386af0e52108439096788e53184cac344ed8d72195408a862f034a002c27685132d6e137c93d92830ece19b4b5687290ea20efc3d2486f8a4246848b590712286479488847a589820e7c437892307d64d2a394c6b90caa4a0c3b3866d09821b8c37ec5e51d32108208ac6550ece1ae437181150eaa1d4437e87a4822b1ae43b386e30caa19b431484ed0a264a0c26096ad07020efc39492fb117215f487f8115286e1bf46108cdd0c7a1c14a79841105ca0bc42c085b9272e10842f3839f0186519c0ae8247089a404448d91a122d641c478c9111065e2fd248dc91b21ce420c7968eaf0032594248dcf210902529444588052d4a41da45cc7290ece1954336862925061304277841119ba5cb412344efad5a0efc35c87670dc61954336928306ee0e9c35782e5117213bca7948b9898219542dc839f1246519c00492ac90df16e42f185968e535ab435c87670dc60efc45c46858dea1ca418944eda50619543b3866d09821ae437196ad06ee13b443785b90d0a10842f2875110db0efc18b4685a50619543b3866d09821ae437196ad0d8a1ccc2aa857d0ade246c20b83c9077e1ad43a886850c5e29f4436896f01f6264248dd6ad0d721d9c37184ed11730ddc18b486f86ee53ccac983ef077e07b41d344ef8dfa1cbc309967889db4a0c32a87670cda130435c86e32d5a0ddc276855509de53ccac3872f0c0b108437e81a50c5d13be27686010bf21554b56831501ee4a0c32a87670cda130435c86e306ee1b1439985b9084217942f385e109de33dc6128cf90eba2454947872f0dda542a277c4c10aaa16e421085e10c12180436287330abe158c301875d123622e4277460386ee339c6318a8f170a1ea4a61973d008600c45ed8c3515e913b6b56831501ee4a0c32a87670cda130435c86e306ee1b14399886f0b96184c123847b089a1ea43768783286e53cc96685e70bc2178c965886d256a530c66e934905920b9417880491732180c30284ed116a22ec947891f0eba30b4a858d028c0b331463a8cf719da33e461d8c5b07c219f41dd83592815)))) (q (q (ReplayFast.packedGroup 6 0x16fe6aa950b125a207c49487fb07be07bc0f88fe11fe63f440e6832301260a44229850313e607ac184850f0461140e0f781f107d64d941cf445383e20efc12c839f081e0fac18b8a0112be03dc46d43db80ee07bc39989af1372114c1a789a307c21bd471789290ff6226448d83db12b2263c2ae835b2792059c7f08fd101ee08a4184899b13420dcc43643db80ee26e41ed89ad08a6226448d89af0e6607bc1a789a307c238bc49786f50f3a15dc12c89a10d9e0cbc28190a9222e0c2c42894f30b7d1b3e0f7834f13460d5c0f88d3f1fc23f4418193a51fe60a1c1358225133e26744cd8379159d140e4d781ef069e268c37a832f0a3642a43678309061608c428185be923726bc0f7834f13461bd48bd4899935e1ccc4dc807703de114c1a789a307c238bc49786f507b626b43ce862d001a002c31581f10ea22ae444c898f12b209644d083ab06ae0bcc6c2910d227e431c9d282c904d608944ce899b0cca42d402089b305ba24d2428c1a50c525674428844a913300340058ab903e2400c7f9884d871a3eea229c3db135a26e43ce89af0bae01dc316800d03de002c31581f10c521ccc0978bf702ba055c4cf832106de15dc1f286fd0ea21d5c55c8f570b0226d4377855b1ec224a449789011186149c229910d227e0a4c127918f133a200e332869688a707bc0f884d31166218c17c836307561c6c6b1830b274a42a414390b887b726e44d780770c5a00340f7862b09ca137c22983db0eae26c426786cf069e1d769db86fc8d9f26bc00681ef02ba268c37a9183224e0cbc8104453937226bc03b862d001a18ac3998751136e114c0d586fd02ba268c1f086f51c5e249c49489170ff61d7436286cf29b626823aec6fd134626dc2ab84e50c5a16fc37483bf182a0c5c4bd80f7023a4f244ac46fd83de1d72229c9b709ca26bc316800d03de1b8c4da86c70dde114c2df8d4b02b916fe8c881ef22620d3c817832f1345114e00681ef02ae25641a7898f205d0f6e006862d09ca137c4d78557137201dc0f7800b0e661d2455c83db08a626d43778f61124e24a445b89010ff6354c4d085bf02ae25641a7898f180e0da481084e702c916fe1e584e50b7e0dd407b811d063225ec362880288a726e400689af00ee07bc22986f513460d3c87f815688a755a44d0800d00161d2455c807708a605744d182f32006263c87f895888a7003403b81ef069e055c227c7671c690716392842880ef18a495081c5035618b4389800d00ee10343b48aae80ef18a4316871303e249b431492a100ee0694316862b0eae178c392844f272e109a227c1a50bc60386392953e8197047c28840778c52071431687130c5607c403b8757078a49b203bc62925420714ab4862d0e261bb400681ef001618ac0f887330e9201dc1e9840d08220d141f8869f018a032c55c89af137226ac4d0899f0bae19f4070899b059a2fbc6be8d2b052235c2070c1ab25d1032e0d581ef048635540ef862b0c521a7cab480e11522293453d8a2313ae282c1d5835f059a0284227973f274a102c40b88990fc63dbc0e68183026626644bc8b1d25960df408f806700622a1c0658955008609c452e845314d9113e0fd8d2281c3077c0f7879d2a1624b4947881f01c21b74050867d089e3bcc7808f13141e270c1818225060221ea36ec9f3137a213416d82d3140a19944ec444f83e2028433e8f6f1e120e3478940e1947e28544e489fd059a5cfa03bc1c50e9218a49509569035618b438986ed03de07c439982ad025e113c03b81df1aaa038436e879d07ce542c496928f103e0734049948505861bf4ab083d1074e0b24426954f147e5cfc4e4484d93ee5cfc4de46dd8dda002c0f88a4d14f6288c4cc89d707b20eac1e8835f0dba199457689f114160314aae80a1049e3baa36eca7b03be07bc0f88c09153e355c40b81cd012602841618a0a81c301dc0e28629254206ac3168713001607c439986dd149a29ec4cc83d1074e493417382e118122ad44f88a0b018a028407046dd9aaa18a4316871303560ab409786ed03de07c41f3950b125a207c0e6809304ea1bf458e8b21048901de31492a1038a55a40d5862d0e261bb4006800b03e21ccc55c89af137225ec4d589a107b6175c1e8877b074e4a3c03b899b249a0b9c17082ed181226740628ab5133e24d404c80e1849e3c2203bc2c90f3a0f6cb9f81e500ee038449a82f11365113e00686290c5a1c4c95081ab055a055c09781c50e9255a4376800b0e66066422786dd109a175c5588ad115720f6c3bd892b0f8a246c561812a95a31bb40f781f10c521ccc1f3950b030624b451f881f2a9e07344fb8093290a0b0a561c57d03563e02558c7330dda04bc42685d7089e00340ab8629254218b4389800b0f922ae41d783db0ef6249c495924b0f8a246c07b81a70b6616bc4d484231359246e4d581ef001607c431494bb11fe00c4021899b126a02fc25482d9290a0b0c0688099133d1b760e286290c5a1c4c95081ab055a00340ab857d152226e436e85571f022a1a36ec749149a060c1ec86290c5a1c4c95081ab055a04bc54885d90392206445b86dc91470c249b146dd8c524a843b586dd144617dc36286db150e041c401c5af09e117de0d58730889f113c54889b9149a29ec52e85d907b2060c2178559039214a4461881a889f17dc426844f1476) (q (ReplayFast.packedGroup 6 0x27c484d9035123629340c1899893e307bc4f88635221527c60ef891b149a26644eb8183045237f248dc6ef1492281c4e98a1f05260a1c5f7491783de01dc00683c100d21b3c3d4815d02ae0dbc1a5862b0c5a1bf420888670eae14640f89099226e42ac14e859111962c841208e290452275c37789d2919718b400684df1556226623197728dd701dc1e080690d9e1ea4006815702ba0dbc37e862b0c5a1baa439c9f10dde27ba433c62b0c5a113c3a847a98a321484316800d03de0d3c7fd885109be200c2ba81ab2e4e1cb2367c06907820f6c03b862d03de18ac31486cf069e1ea42248851100606ac1cb93d12729214637786f31471200e55186f514691ea60f7834f1fee163c3818a390dde43fc51a46cf80ee18b4006862b02ba055c1b786fd0eae126c8b44069878201dc316800d03de18ac0f8862900d21b3c5fb815d02ae28041b786fd0ea21d5c521849b22664404127829313d2200c8b746cf952207bc314834f145e1bc42c78a8d089206ac3d4458f83de3fdc19a9100872f18a4224857910a10d4e07b86c50db61b7c08f8a8f143226441ab83b710ce30520ffc00d06a501a654883c100ee003403481ff06a749cc0ab41ff83de0d3c51786f12a822a32034c3c100ee07bc03481ff17ee0d3c517835303de508477d435383fe01dc5fb8ff900ee07bc0ff8bf7069e28bc1e083db066a06fc82141ff80d22a441e083db1aaa01dc3998a0103fe0f9c0f781f11e0a3bec14981c1125a207c0e6812f066a0d4a0ffc07707b60f0450081a50c5a003431580a1012a29c44a584bd0842178c3ab86cf152207bc48b406983fe024c1ed8a9107ce0f046aa80770c5a07bc31581f10e665974aba8819103a207c43987c5125a1df433a858f17ee0d3c51786f1151a01a416083eb11ea290cab4839707562862034c2e305be0b944a589e9151601a4994458f87b62a441f38d550e66024caba881f125a1df440c88cb034a18b4005862b018a02f450084bd0cf2108454585e30e9e2a243318a630b4a163a0ffc1ff00ee0694316800d03de002c3158899018a02f423f84bd26e21084017802d0bc63f4c367875691330f6c54883e70f3a0f046aa81df00ee18b40f7862b03e21ccc5fb834f145e1bc454681ab0e5a1b143b381150ea22a3c47a86df0bf628644c88357076a067448a8921251e4e943be82c90cea0b020ffca91034a18b40f7862b03e22264210891b14e212542f1874f0eae0f145368a0114f62a2c332876713d22a1c0ff909b052642aa0ffc1ff03ea28644e68aa586e6536a543c203218929ee33c917694db07c452ec3eb073d246e03b83c1152207bc005847f018a2fdc48bc34f145e1bc454681ab0e5d226600594d30c1211fc436cd33017d182600594d30c110f0603b83c122f518269e98a7088a7132434a43c187b601dc00683c10c1221b43678381001a18b426f8d5503de07c4399834f08a628e45168a2f0e06542c496881f113255d448b851b099e28c424d91470ebe445a24dc6290935245e0f781f122b21d7c89348999aaa1ccc0f7834f1472542c493891707ce28bc2298703145a0e04006862d09be077c0d2862b0c5234dc02e81bf1132449c8758f2f23ca49948e58285050e1a7c2df8495141a4ae41df973d146206144c2489980ba0e0439984cf05fa28c44308749101228dc46a819490db003403b81ef064205745c9832f2241203e02e87c9805e1d763dd97648dbb07c409d832f14860e3484c46098c5618b43a8807721c21d9c2bbc6352381126e224857b10a10f061ed8d5500ee18b4006862b0e660f0424d87510c12057451c8a2f2a1624a4496892f251e240440f8d37144a07c43ae870304b228341d583e70f3a077c1c69575012615dc1aa837923b24e9414486dc8aef096450685771eae28d42ad8363207e0c2c38d475d870e3fca304c62b0c5a126c3ab85810ea20f0427283db00ee00340f78733069e04bc5fb815706de15dc1a58f5707a61d743e48d37071a29344fb8293052218223e4c1ef215218d43b391308ebb35540ef81ef0f9207245488a0b149a2a8c40c881b102e1e842ad88731202230c29384d31166218c17c83ab06c621ec1cc871b050e0c2c854449b80ee003424d86cf8eba057224dc38107820f6c6aa807703de1ccc1a78a392a1624b440f8453093655d43678d370ebf016cb5e46cf83de413224dc3c100ee07bc1a783db145e1c0c12c8a0d1a6e126c854830906161b3c7b8449b87b606fc03b81ef069e28e41f38d5503be1ccc02e91e524ca0a14143849a8b7f0c04181940a893707bc1a782fd2ae2216c8f09411001607c41af81f928163bdc1d483b5076602f44ee880f0231114e6aa81ef069e28e4a85892d103e0f9c0f88fe11fe6073404982910a0627d21e0c3db1aaa077c03b800d03de07c419083df02ba16fc548813b1fc235047f98fd1064621b41e089f104d6126c13681eb10f6102c51188170ffe114c14881cc893707c47f98fd104d6350439986c50ece2a941dd94270ebd0f060f88ff303de3f8400583c12bc2103c20883eb0506282c105829113ae3b5c24d92a690db07c47f9884d149916fe6aa862d03de18ac0f887332a1624a4480886d1fc23fcc7e885bf06460e1c3a88a430c6a40bc36d8a490ab61c6a436c1ef026204ec197896f2152096450c8309061608c4367c50f2261) (ReplayFast.packedGroup 6 0x42641d983c1151a0f6c51786d906920db4571835506de273450c86e512de0edc85b856917f10f6e0f890990c5a18a4190832f066a1c4489f43c183e242640d582ad145e0cbc82843b383e242640ad80690e8a2a3c31686290d8a0d44517898f065e0cd44b7913f175a1c421a8c1ef069e1b643808ae303d72a343648a1882b7056c0b9c1f11f8218cc7f6415b935e01a41f7874d15120c043a28a8f02e6056c51786c503d50c060f88185073e0f0c4c841eb87be174c2d387330392181440c415b80d226bc0b98a2f02b63f0c31a900082e71d345448745151e169c1f781df0c5a07bc0f88733069e1b641a487010f022b8c1608355151a28643728a010d920edc1f183b31fbd056e1ef83210e9a2a243a28a8f0b4e0fbc0ef873302e6056c191830106a228640f583b70f021b341d9c79f03de07c43b0902912420a4c9d28a0105920b021a8c62d0c52536c18d81ab06ea0dcc07b8711151a25bc4e68fd104561dfa180c5d3151e169c0f88301283a2862180c6c5151e1e7c0ef862d03de07c417f83b70dca1d840d589151242205c9d281cd05920a1c0498273874e4d9450042319f7e18cc7ed41738662056e0f78fd680ef139408a40698c5a00340f7862b00ee0f04034815b152205cc1a78a2f06620ccc3788a8d035608c450c95690ea21d3c1c094db0b021b7c26f8fd92bda0bea118c1ef069e28bc19983311f7e18b417f8309061608c47ef87670a1e1ba20b9c17307b6056c54883e700d2355403b862d001a18ac399812f17ee05740ab8a0106de1bf43a88a43071a093c0e489e9103e19944968a8b0cf21df20b9c3db02b62a441f383c100d235540ef80770c5a00340f7862b03e21ccc84c8331145e0d3c0978bf702ae28041b786fd06961d443ab8a43081a10442c0849b04e628641d581730e5642b40c1802f132256cc590811f0482137c4e690b1059a2fbc33e922284e707bc1b7834b081a1bf4521834f025e4c9c6a883170dc2264407b8a7d0b5e121a0b9c1ef00ee056c03483c103e242641988a2f001a0d3c0ab836f06961044206862b0c5a1bf43ab875117ee28041ed8a9107ce3554314873306020c2c3328a8b0d2e1d9c33c916282b70f041ed80770c5a00340f7862b0e66056c1a8834f17ee055c1b786fd06961d443ab83d3081a10440b9844f04e50c0609781f121320c0418189df0e5607ec4dd92a703062c84ad9897e86030c043ce81df07660b2c2df887b05325b6a139c00d02ae126c09781f12132355431586db08aa354453183ab2b664b2c590811f00ce1cb49a18873059609cc425928f102e0734ab280930532515c0e089548e5b282c3778a068e5707249e5839888ab1b6c0f884550306266437789948db729343778a4888ab414c28c905682e707bc03b8351001a0d3c0ab836f0c5618b437e87510ece01dc0f78351069e2fdc1e084550dde282c006815706de1bf452687a10c5a137c3158751053a3d5c3ab8591069610441e9815b07b6077c399932702e6232c5318241023e0eac4eb86db1331115603b800d0c5a137c1a881ef069e055c1b7862b0dfa1d4414e8f570eae16441a5841107a62fdc1e0815b07b6077c3998a491546281c3ce8455264e05cc4658a630482047c1d589d3132a1b6e166973f03065bb222ac00d2e4d0d4603483c103e2056c84c833107b601dc0d2862d001a18ac0ae8851100606ac36d85750e5a3d5c36f87510e9e28341cb86eb08aa4a441a892bd0e06258c4c280f91e811bae28c851d1fcd1b6e316800d03e2137c51684550a3214742678fe7072e28c222ac1f11fd643fc381415b80d20f041ed807703de1bac1a788511006056c395876703de0d3c428880308aa1bd436d82ff0e561b140d581a50c5a1ccc3748a370aea143c0be92bd0e06258c4c28c152c1a307a36dc6f507ce0e04428880303563554316800d03de18ac0f88733141a0bdca6d95690dbe2174362874f146e137c5168843072e1b6c49388190efa19d49ab81cd0a3a21ba36dc5ad0c0911560f7834f10a2200c0d5862d001a18ac51c83310666115451194db2ad21b7c3a784df072e357222ac1ef1f7e06ac00682ff061208c422a872e82b70f0403b81ef0dd60d3c428880300d218b431587512ad2056c51c8a4d05e6288a0adc3c100ee07bc375834f10a2200c315862d0eae0e5c3a8956903560f6c00686f50e561b6c26f8a2d0e5e07bc1a78a0d001a15f422a870312c604040ad472b83561caa375c0770c5a0034315815d02ae0dbc37e87510ece07bc03b800d02ba055c1b7834b08220f4c37e8bf7025e01a41e083db1aaa077c71a932714c605cc12087a90f3a1bbc5248a0713a60e3437547a983be29345058aa313ae0e343d086eb859a497cb9f4173878201dc00681571c6a05740f7932714c60dbc315862d0dfa1d5c24d8069164205cc0d185190d9f1b3c184830b1f1d1b3eb378f5a82e72c84006815702e6232c2c841a39d12068c1848e8880d30f041ed8d5503be01dc00681ef0e6601a436785190f522fdc0ae815706de1bf41a5841110ce1bac993891713e243048c0891b16423dfc1878a6394461bbc50f491b83de441486082411c66246c11489d693e3245c006807707b60f0403486cf0f5205740f786eb264e055c1b7834b0c5618b437e81df1aaa2fdc20888670eae1ccc26f829d0b22232c590811f0482))) (q (ReplayFast.packedGroup 6 0xa360f7824514021acc144428b8982109a144c9cd151a07bc545864d1c9a0a4c70f427389420c840f7800b03e20a14161821705820b8c172809329a602fc4e682c912962a2c529847f06ce028c2b2803926d6044a12cc25903de09ca0d3c06903de003406d815d07ea055c1b7834b0f02056c50081a7038e07ac12c827386a63bea12cc1ef05220a5c88441eb83e20e5484c41c780160e5a0d3c069001a036c0ae83f503de055c1b7834b0f02056c5008b210e022a3409789af0c5a07c43148733034e096452181c70306264458e8a8f090e5c7c0f541c783e242641f181c714320c5c1e4831b07520f2c4c886c507322a3c43b8c14838f0f8c3d081df06c60eac1cc887510e2207c43d828b038d0966546862d03e21d14a6e8a8f0dca07ae50c86c91ef242da0d3c9af00d2003406d815d07ea07bc0ab836f06961e040ad8a0107c62c843808a8d0e66069c52187450e9a53745478a891432169c1db86c90ba60c041b18272834f00c42508a8d0f4226bc0ef83d9071a0e0c12789e92b3628641b181a7074e0b2407287ad12961f147a941a794322a3431683cf151e1b94364903d1ea9056e0f781f1058a0b0206dc9af03be01a40d2862d001a07bc31581f10c521ccc0ad8a4306a207ac3c187850f020ab45178711051204dc098896f0afa2cac1be9295084203dc250828d065e0bcc36e909914320e0cab4825901b61d5454784df14fa26442c0879f0b5a412482281a72442487c92585dd1552220a146c1ef001607c4146909922120c941608a01052e3bec1cbc0dd01790c960f7910903e2426400580e5058a02f450082971df50a364d7813112de0f640ef800b03e20c941cb828d01ca0b1405e8a01072b5c2c782428d83e244ec6bc81ef1aee0b041d48a01072a0a349df439783de002c0f883970582280410582910526273499a8f12872f002c07282c5140202f4148835385263c4a162c0e503de002c0f882c305c2534c026428986a201a40f58785055a28bc3c089af02b6290c1ec81ef03e20a247f28fc31fa63ffc1498a010582346c17082e305ca27a44e6894b151609b41ac822b08390a26314862d03d60d440348785055a1c44517815b148626bc0f8873305e62864ab48a8f058a0e340c1909913220c8c14442c583e23ecc0ad8a430c5218b40f5835100d21e141568711145e0bcc50c9569151e0ec43cf8781135e0f640ef81ef03e21ccc7d883230512264442985b5052628041608d43059203dc5f4428983be0f2418b8319074e048c36282c914fa16b491b41eb82b6290c03481ef0e660d3c5178289151a07ac3a18353058a0c9c1c683da864f07c484c83311fe50b16399815b05122a3403481eb0e860d4c5218a8f07621e7c1cb858103de0d3c5178351135e0f640ef81f120063f947e18fd31fee0c9c1d982c5102e21ec1648225048627321d9c1ef03e2024c1488a0107f2512c15f82e314e2025c4a542c583de3f4c0179003069e28bc4d781a50c5a0034765909514e2488c3048abd058a3fea1a9ca43151e0ec40f7834f145e26bc316813112de38d42be8b2b0d8a03dc1d9835314fa1ba42d680db0ec2264448f818317510ece4d781ef069e28bc19783330dba41320f5c1ef069e28bc52189af151207ac24d844e851307bc1a78a2f06a2056c52189af00d20ecc1448743151207ac24dc18d2ce50a2638a81ef069e28bc521862d151e126c50c86e505e61b24144449b951e26bc0f7834f145e04c44b78715148618b412c848714fa1b8c4c886c7030659cc83443b38e2a0d440ad8a43135e01a4227874309360ecc2438d7f13210ece54787150c5a0ecc50c449b83de0d3c5178a43135e0bcc50c84871322060c1ed44878c5a0f2418b92e70631113e0f7834f145e290c4d78a8903d606341edcfb106623eea1a8c9af02b6290c1ec80690c5a07c4314840f083610540d58a8d06a225bc1ed8a1906d60dcc517898f0e22273422a844f075e0eb44c889e905060204024896888ab07bc0f882cd05b628046d78a8a889f1e842fe819e87b70d444b781ab151a1e8420d840f135e056c52183d900d207bc0f883ab07b60d3c1b686ed0f0227341608a01059a30c43268651151654ac52943db85fe0d444b781ab151a056c52180690c5a18a4517898f0e220bcc0f58743151e0ece372954686a306ac546815b148601a431681ef0c520dbc1ba8a2f0e22286417981eb0e862a3c37286c920020a268858335232107ae52189af03de2a240c6906b1f6a0cd4821415b80d21d14547815b05120d444c7896f076606ac1ba81ea8767056c0348745151e0a241a8898f12de1b14a6d8a190d922eb45464289876626bc03483ef0e9a2a2418085d30e8a2a3c2d3873305122a340d582ad145e0f7c1e08a19076e0d5c13943c183e25072144c3b302b626bc03483ef0e9a2a2418085d30e8a2a3c2d38733078228bc4c783df06ba25bc1ed827307520edc1de8a191aa22642139c79f03be07bc0f88761122a248440b93a503960b24049828904e50f6e3cf81df03de07c41ba8379143227341db8761122a248440b93a503960b3416980931402107c4f443c18e8a2a3c3cf83ef03be07bc0f8834f0db20d241b686ed0f022b8c160835506de273450c8a0112de0edc1f182cd258e301a1d9c15b135e01a41f7874d15120c043a28a8f0b4e18b40f781f10e66) (q (ReplayFast.packedGroup 6 0x4bc314959d0942003414a83af076617640c183d90392206c46185270c02156c2ac957914b203dc2318aaa8767078425089b5136e1e842ad85b5183617544d584b7097612e425e82c7135226cc4d389350126192c036945e852b07844d28a49149617643d0855b0b6a306a06cc069001a07bc37680d902ba34f40ab40d98dda18a40ff959d0942036c034862d001a07bc1a780d9099a4fa426f87430e9a0a5413985210a3e14541d9844f0b1e41844d18a2503062612227c733066628dc3cf8faf13090ece08f95b3082a505a14ac6ed03de0a547eb83311f8618cc7fe43998c5612dc25d866a852b07bc1a7800b03e2268c51282951456512c25e89f5127e02f404a8ec2852b268c1ec81ef03e20a5476180a108c10a564d185d90016024ca6981cd144e206c2ac842f1186149206cc6ed03de0d3c31481ff2b3a036c034800b0c5607c41c1844f13460e6414a85190dd60ecc515849b017e031426184c901b241ca24dc1ef03e23b341488461812e27d449f83f908af0b8c15f43b383de0d3c005944b097a27d405e82911d990a560f78383069e002c0f88feb200e0a54513842f1456512c25e89f5017a0a4476842959346002ca6984c709720a547684399934618a40ff959d01b6002c277852108e2109ca6984c709723c6414ac93f012e28aa0ffc29507324aa40ff43839aba11841d941ff8c520e64224800d03fe057406d8069034a18b40f784210f06179427183831aba115c230c51d0a42444222bc1ef07670ecc8d74383834a01a421085e5001a18b427187830c520e6422481ff02ba036c1c19019235e146c8ce4383801a18b403481a5084217942718abd0c520e6422481ff02ba036c22789a3070628aa227c331066a1c8a1c1c00b034a01a455e84210f161e1c1a980c50bca003431684e30c520e6422481ff02ba036caa68331144e27d41c1842f014213bc78c4399852a00340ff815d01b601a40d281ef001618a42bd8395252a108455e87830f161e1c1a980c50732268c51589f501423bf41c18f2909de148478c439983de0e6409d89ab2a9a0cbc19996950767146c88b439983de35741cbc72717250e0e0d28421157a28ac4d1800b03e21e2c3c3835313ea0314050930f1da90d4e0f7800b03e20b0416182e3017d0a560ff8069034a18b4314829506a61e0c210937f1d310d4e0d5845686a307bcb5f429581b607fc139800d02ba18b40f781f10c521c4414a8351048a27044cd89d312b60f7c2ad86f306ba37ec8018ff31fc23f441a987f711fa059438d80f706121b1418d89be86a7176440b88bf039a14a402d8291171d0d460ff80db04e600340ae81ef046218a431681ff0e2200340ae80db04e60d4481382950c660d4a1a8c031052a18a431681ff0e22036c139800d02ba01a41c18395072e1c8c19889a312c628d44e085d90aba0da46fc804526a20d421cbc1a50c52118494a4395801a4fa46928590870707fc14a835301b609cc006815d00d218b40f786290892013c02582ed04860dcc1c18ff71ffa14647fd93e90e861b9431890008707002c19889a312c628d45138a0d06120c2c255864b14665d1c345868913ea031451580a118010d4e01886290c5a1c4406d8273001a057403481ef1fa23f0c7e583311346258c51a89c10bb215741b48df90e2e1fdc7e7881706a20bb4022824308920dcc98f86e51f921d0c9f44351934607bc00581f1127e55944fa83f928960b8405f82be852b18a431681ff0e22036c139800d02ba01a400581f104460a24024804f052a0d447e88fc31f823f2c1988a350c9a28cc17895550d121a2c4fa80c505223b121a8c223001a05741398289009e00c4314862d0e2208ac11390271ffa0cc44d18963146a15746fc87ff120e1c7c362830b141a0c6c1a984611a4a0d448044353834a18b4314929520122cdc1a8c51920390a5600681ff02ba036c03481a503de18a414a9295084235742f293e8852b07bc2308d251ab90a260f788d706a20a22139c703131e25620ffc0db00d2069400681ef03e20fd40ff841b06aa06ac1b6836b06de055c1a786ed0f061e0421082c10aaa1ad4139828d08ca013a146c1ef051a4b2414a88d706a308a42ff429583de343413b81f1064a0b341a89099052a0d4c09989b5134226cc3269107060630c21a9c27703de25844ba89730c9a2cfc883890906064e921a8c29322550c964cf813312bd0a360f781f105120c9409989b5133e0a344d9432583de07c44ba897312be0a3632690b321de0a4c851428983de235c7df822f1f9509ce0f781f11336256c4de813304e63f047e682931f7d09ce4ad89bf13a618b40068273071215cc09486e7139656143658f4c84e73ff4184877e83ff01a41fa81a5001a07bc1a4834b02ae1e0c0d3d2730841036e03481a5001a07bc06d815d02ae0fd41b7834b0f06069c0ff8420834f01a400680db02ba07bc1fa815706de0d2c3c081a704e607c484c81ef048a27348958e03045e42ca139c9af07ea07bc1a586ed0e022a341398a0107c612843d081df00160a341d38241075227341b384550f5a4e943e28909064a2a2c144858b06a2534c5294325ae8e54ac4a58a5300723d4a146ca01051a13ec4e6832506a307bc1628291052e342a162c1ef058a08bc1198ee8864b002c06f80bc86030a4414b9128858b07bc77882291dfd) (ReplayFast.packedGroup 6 0x131c25c8935156e26aa089c9b303e242640f789a70c9e0c0477f40d98992131402640cb80f2036431481ff2b3a036c034862d03de07c4065829502261e143c0871105860ab41b6835506d60dbc1928491076604cc2ae899b051a12ec26484c513560cac49a89a7085e02646e543b38922256c4ba855b1ade0a32089c295019601e406c862903fe567430e80db00d207bc1a7827302260de40bf804700820ecc09d8a27127e0ef425d8f1f14550ef65138a3503de07c451982430c960b848968f3522be0a444fa43b383de268c4da89a703e626cc32583bd225907ce0f792cc822707bc1a781af076600c40f989a3136a0d742ad83c1133e082c1668113225a26cc32884c5134d0f061ae81ef03e20fe416182bf0d160b244d9864d02260ef6197918883e700c40f781f1027628d42ad81f3077a27d41fc82c3057e512c33a868b05c628ac519893f0c9a025c83243bd86ce00c430a81f1050a0b341de83a907821e6c2089555146619340898f350522457a1e0c62b0c521e241d386b101ca1a6425c804c877b0b341f183670f42077c25087ad274a1f144848f53167e24fc2648a3283e7077c30a81ef03e2103c20d841506ea47643cd8a0d03e627d21d9c1ef069e06bc30e861503e205fc207841b082a0dd48ec879b06c6077c09d89f5146a28340f9c3e3076627740f990a91dee0a4485c43b3894218ac0f8828308ea1ab43358a330e8a34641d58a2486c707bc4d1899f045a082c854823322590a5603c81ff0c2a01a400594d301c60fe414a41af938204ec4cd40cb80f203640ff861500d207bc00580cb29a6038c1fc81af179a123434580bf01ba409c14482450711032e03c80d900d207bc0f880cb07f20b0c15f8bcd0d260b841718fd11fc23b5c813822b1336272404b89368197032c03c80d903e20d8c7f99003077a21344fb4363819601e40ff80db00d218b40f886290f0a1e0438882ad06da0d541b5836f09220a244cd895b138626fc4de836321324c3c7f7436383de0964127838d24d60c2407e8fbf2be63b12065c07901b207fc034862d0c520fbc1b180cb0766281c1de8711055a0db41b789d309220a221dec1ef03e23fcc7f082911dad0ece281836383fe002c03483ef00f21854a6980e3052b06bc246886c835f18b40f781f10c521e6c16086d90e21038e00580bd097a0312065c07901b207bc0f880e301960b0a071c0db0ab6038c2e681ff0c5601a431683ef0e8a01e406c86292b3a185425081ef035e0a5425b84bf09821a64230879b0b4e1c4436c82ad06da2b8c1aa836f09220a344ad8389199d0a562ad87a10b9a29ac4d48b9313f6169c0ef878107c60b1c3f080a114bd06be06d855b0f42038c0ff80690c5a0fbc03c80d90c5256742d28b930f021c4416382ad06da0dbc2488289133627245d889bc81c701a43a683ef0e8a03640ff84a101b607c44d88a95152e077c2ec87a10ab6038c53285b1119e2404a62941d1435038e06d80690e9a26c42ec8a9503fe0fbc03c80d9096e12fc260844f06a6032e5e6901880f3036431481ff2b3a187425080db00d20694316800d03de18ac399812f02ba055c1fa836f06961e0438080e309c601e43aa829507821e7c37281af13622a5450d81df0bb2156ca6283630d92241c59287c1132616b40658a7e835f187425081ef001607c42e685a7035e0ef42ad855709de0ecca6984c710160b0c4a888172aca281a1dec1df0b4e17343cf81a50c1e233c786881512020ecca628a170a2203dc08f8983077a4f0a1d9c5a7034a2a0c50f8511076e03dc08f93c3132906be4da89a10ab60edca6286c9268101e61fa87330e8a12ac43584ab001612841a980c5093613242628665011a01e44d88a7314aa253453289eb085e025c0378e5a80f3002c06283b300f226d44d489a7135624d43d085a503ca2aea03cc4ef00f21e8452481af031a352224dc3b30942126c26385150ab62a544da8a49140e29dc54d818d0cf641ea28ac2770a2a147c4d88a731526280c3228d808a3f002c0628079135626cc49a899f0cf60264792449b84ee002c06283b309de145422780791352269c4d589b3133e169433d8d9b157501e60ef8079147e297c0c683d90b4a51ca03cc1df093627dc4fd818d00f1145600580c5152a26d4503849b14ed12ae25084b7097e13042618353095613be2ad855914b112ae13b800b018a0ecc2778a95136a12ac53b44ef801603141d9844f09de269c4d589b3126a267c325842f01323c6a277c4ab147e251c4fe8a75149e063404a864b1dc512ae24d89f71276063404b8ee08937077c1f180a10fc23b842c28f20889f26c45398a551526113c50142958c3a1854250862d0c561d5454b8aa1078217343d0855b0dca0a5425b84bf09820d4c2304295936e077c0d28a6b0b4a3c3454285110c2e0d4c53c8bb11411038e0ff80e3052911864db8aa114b629e454e8a09089f192c6c043b38bb217544d543af8b5a16c453042958c2a06942cb40e380d21d343a1800d02ba07bc1fa815706de0d2c3808781025e03640ff80db099a533c14a83af01c625ec4cb81df0bb226543d0861d0c2a12840f78527117e23f4a628881130616c4687812103da262c56284c31b31038e0068157034a002c08f8aab036a038c23994d4875f0694005855b0ab2265452c811f098e12fca6a81b4852b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27044e189bf0f46104a1dec615034a00340f7800b03e212dc06082c1082e2d940db438b928a01c65cf807112710cb649c803712b908660f782ed00820902065c0390f0201a41fd800b097613241d980a383de07c417282c0807301a41fd861500165b1419683bd00d20f0406581ab00722a6c10c84150836185403496c50cea07c405189ef0506019c2cf40a3819606ac01c8a9b043201a41fd86152d8a0cb433a80a314d2100425f956714b2113c3d38388814701bc2cf403980d20fec30a96c5065a1874006803908d2115424684cb014634849f440a38196086405188ef0fc600e422a80930936185403496c501be123423481e5035609dc1c58415083619d430e84a108c212ac033932914ea10142ea8112895711a431581f120e5126e20a841b03e22a2c994806700de0a0c4f44461834a07c42ad85690ac22a2c4b78a7d26521444033806d00de047c141897e88ab5524034403981460864065806907f61854b62832d082a106c33a81f1080200e44f18a670506019c2cf83c18126552201cc8ef0fc6239c4508675094218ac31484b7097e1a648ec80930072113c1e089cc889f07bc2274039882a106c0f882d9019e0344033803905062782200c8ef0fc6086403486152d8a032c20a8629094206940f7862b05aa100425b84bf0d32476404980cf01a2019c0358031048a06e44be803913110f064e481dd1389028e10c80690c2a5b1433a80a318322a2a051c21900d20fec30a96c5065a032c20a841b0cea18740f8855b0782028c22a828308fa3064533445593da278cab384bf0c962782051c67505aa306425081ef0c5618a453384b7097e1a6453a8a5723b210bc04980a313a2113e1bc8409809609121e0c219019606ac13b80690c2a5b1420a841b0cea0f042348c19080b18ac6938a92880318acb5943c188d20794250862b0b9a1694468889d2d66169425081f1183227b4141806708dd086606581ab04ee01a41fd86152d8a0cb420a841b0cea1874250862b03e2252c4a789510ab60f0449c828308fa19ac4a28743129a17342d2821911de389c47086a3081224ec32591d92896254c0498112843306ac4a8855b04ee12843e08e1d080224c41b78379043224da1e0c94f0cea1284315862904d20b5c33786a7096e12fc4738699128e250c45091d901260772196c4c906590ef625d930707670304aa4438b8ece032c0d5861500d20fec316800d0dca0dac1ba8140838f28a45338a3d038e284a196c62b0c5212f406d80af0d3107fe5158a75147e28540e3c7a3035f0f5461740cb80d2032caa440e58ca244b206dc1ef0c5607c431484bd08ae1a62065c61d0e5e036c0f7806907f60d2c30a96c50cea18a4ace84a1012612340658243074e0ea406f9307015e03945178a8d139a2a2c4a5835d08aa19340ff81e50659039613b84a103de03940e38a35153625441ac82db03ca06bc323832da492419419684a2870b23ac60c41af83de06bc89081e505b60d64115822f218e2ce414ac3292b8506be0f781ae838f128410c81c714560a5453a421986ce07bc49f894f0de6193416d8dab225a4b7c8c441c78942071c25f8219144e295c14ac6f303fd086616c842f014507fe0f781fe838f07bc0e38a290432299a0e3c1e50baa156c30a84a1034a1ccc08982950e86165c26683850de628cc0e38a36870b156c60d85270b6222fc54e88fd167d0a560f78a311526086637981ff8c9a06be89690f304524192072c27709421ccc4e089d31392274449b855b0de617540f280e5097e271c0e389d502261d0c4e74113871616949e240e5938a0e2421791a481bf1234005862b0c52030426486988197123400580ca81b7185403483fb0809032e15580df018101a60ff861d019606ac034872e80f307bc00581f105c2090494c82be80d3032c0d580790c5207fcace80db00d207bc0f887850f021c040d7821901ca044c14a837785c20b0214ac0e3058d071e2d887a328c21d8a0adc1ef03e2071a089c1ef03e20d4c0718113135627f453a87a305a2056c4a38095038f3b2476382931da9056e51589fd07ba077c06382ed12a6092c1d38559006201041d4896b1ea20d6cabb411386a6038c3148ecf01320bb4add40998766267c04c893481cb07fc03c80cb00d21e143c08701035e08640f7829502b6071c072804d09720ddc08983851fae0ecc762822b1da50ece050809712750e160f7894713fa376c04a8ec681cb01e406581ff00d21e0438081af0f0a086414a81ab0c3a18ac26180e5074e1cc43b4866a852b0df46d881ef001607c414a94d309720b0c1bb8385076637cc01a8da5128e19ec4a743b383de2e8c2768ec6870b07bc7ee8fcd045237da1bbc1ef03e20b0c4cd893713a227244de867b012e3b5214ac37727a60a5210cc4bb0992131410c837d03e60ddc14ac5c912b507ce0d581f2843306ac0f792cd01b106be03480cb0e021e043c281ab00f218a40ff959d01b607bc139837d0062056c0e381af008e01049668219133e269c49a89b3058e26ac33d842f01323c7210cc13b13ea28cc513893f012a48b43ed88a104320b1c51542198cf607720d7c1c7006212840d780d9022604ec4fa8a33052a013451384bd0ab2193c515821925ba0e1214ac1ef098e12e449f8a2b012a19ec832828d9dfa08ac779411383de268c4cf820b0226) (ReplayFast.packedGroup 6 0x1cb40ed436186c215540f781650ffe241c3978d530492272a397c1ef0492274a38fc1ef1f0e09141b08555034a07bc018804502ce090c3fc87fd0ffe105c173924b0f8a241c0db81db0e3e354c5408b3912911c7e541899512a227bc2d7933e81f30fec314862d034a10842c2800d0e561c447469549025e15542b980f90d3b0d4427d40f98dda06940f7804f0d3a29644e2871f04920cac07c8989036e4cf4213469d85fe18b40f7869d0076092458d871f01f21b9458e89948d3b274c4e6871f006e24dc05889c9085e175429488c7117e1a7447e8c1f298a25f458e89d48e3f0d8458d81670d8a1ffc4838c068e3b01a439383fb0c5218b407681750072069421087230b0a003439587111d1a1bb4097855503de1cbc38f85730e9a287c4b08a1106d21d840b387ff120e1c74328835111d91d86018803b006e26fc49e82ed254d1d3601c817515ba0c6a38fc71f142d1cbe034872707f618a431680ed02ea00e40d284210e461614006872b0e223a340f784e50afe1cbc23282448e5f03b4006806902ea00e40d284210e461614393872b0e3e0fec314862d0e223a344b0857f137e11940ba81a50c5a07bc31582491ab2260c396c1b7163a0f0cb29472b87f615f438081408e4f01a407681750072069421087230b0a18a4aa092a08b0b00341ca85848e4701a4729862d02ea18acb15875700720694210800d0b2e13cc95c471f8c5a0c6c18b87690dc51c5e4c289dd144e28b449f84b301f616bc01b8c348e07255c4ae806b12611bbe0f281e312611bae00582e905be0302370c00b0c5618a415594088d9307c414c829721311a8e2408ebb1ddd197e2d18f0c8c8f0bc4ba3461783b635644b0458582b252dc954439583de5c820bac0690c5a18ac0f885e70be616143a783ed298d03b60768415081e00e403481a50aa61614210817503ad03b60d584150836103c01c8069034a00342a98585084205041b5836d0b4e0e54027857f295a11ac07686098bfa181619589371b12256a2fec1f11636287c4df8a11141e360c3288e2d071a37fa1cac1a5082a01a4207800d0aa616140a0836b007210840d585a706da0e542b9842b0cd217f21cac069082a154c2c281a500720e5431686018c56594a2ffc96d139600d44a445fd801a15cc09481ab082a106c0f7842b08ca2d0c23d80ed2a5a17244b089bf1306356412445c983de076c12489d3139624dc4be86cb00d639d22dfcfa9231a0c2487b45b59c1a18d472745b1809e256c4df89c5071224dc01b8b188b4f18b441a458f83560d544e989bf12fa27541c489248b0b18b431585e70be61d5a0edc76d104225b2038c62d0c561d441f68584807335bc01c806903b606ac30e80710e6111869648461214a08bc87745858c5a07bc005862b03e21d443a788bd0aa6030420b82c080e318ac27696f70c5a18ac0f886690ea20fb4af0406f80de01c44f1455383e25092276c62b2da511b60f781f109d90ef6314862b184e1a520edc0390c521854034862b03b61a5c34a848d2871076e01c80690c5218b438681db08120d940f781f1237a309c55a83f70582105c20d83bd08c611b2292ca770c9a29d2236c0390c3a18540d2862d0c5607c40c08b37073e58d21dec069007218a4316870d03b610241b28db1237a309c55a837703e20fdc0f782c1082e346c161959d001618ac265804d073e1d5c1de80890a4a11b41c48515154619dc54d446d83de07c48d2912d22be43cc7288eb3045209bc2364525801602244c68947149e29dc53a89e500d6192c75944ed81760b0a204c1ef07e650ba1b2c4ed10062a320edcdb10c5218b401c870d0c2a01a4006862b06ca12ac0ac84fb009612e434a83770812076c20784ef882256ea276c85115221bc451744ab87e6356a1bbc1ef03e20fdc1bb436580721ccc2488365097212ac27689d7126e27444e689c90bae1bbc33b8777070a24aa276c03909220d9425c84ab0c5218b438681ef09de2a7c545894f12e61bbc16c803509da384c1158e2489df00e42488365097212ac31586290d2a1134316870d05b619342a984ed12f213bc292896a89db00d4276455392aa252c4a986ef0a4b19dc8e744ab8c5618a434a8aa3153625444ba89d314ee00d433b846086cb124401c84ab06ca147e28a8a9b0c9e296228ac64d0ca2295a1b2c039092212ac19586290c5a1c34728836509df25bc4bc86ef12e90d9670681ef1c3e08940f88e2d0c52567471e862d00721c347288b41094201a42768a9b151a254451a852107e60d2c1b2890b05221cb2276ce51007213b44aa86ef129513b60f88e2d03de387c7288b41094201a42768a8b145e0fcc1a7834b025e242c2a98291140113b6314959d1c7a00e430a84a100d2214429083f30aa6024c0ec44ab8c5218b438689d713a624dc4e6895b0712271437780371ca1126e1b4877e88c307bc707865f1c4110260f7800b018212e4204436586ca0b6406885530fbe2a343fd84ef02cd0ece25b8d8681971934a4640399b6200e43c0806907f6002c0658d1b08e2109c25c83b28197032c2388d8688ab00d42a9441392fe276c07c895c80e301bc038897e8717118c026406f80de01ac1c5406f926601bc4c54405927e0bcc4a041c78b9e079406981c70fb6169446441ff928e07940ff4401858e29d45198a47143a0bccaa643c193a2)) (q (ReplayFast.packedGroup 6 0x1082035c11500d6034c13480d700e21c5c1ad800d024a05d40d880cd009618b40f7862b06ae103c1f683fb04821d44331806f0da620321abc0390bda069400581d906ae10841b0c4bb01821ab405143578072034c035807102ea0034092804b0ade364402581ef048a0034092804b0b9226fa066c071007217b40d2800b0822076406682e501820cb625d832ba5861082066c0390bda034c1348071007218ac33680cd08510bc602581ef03db13ec12485b081a701c401c85ed03da034c20882eb03b21bac96182d5834a108425b80ed09da17da14ac1ef03e2375c6ef8ddd04920e344e141ed80d601c406b80390bda277402581ed09f626ea0f6c27f12722784259856706b60cb401c81a5001a0b640f6831b01ee4ab498481690ad601bc3fe842111d6130494589ec84ff00e40d2862b0ece0454941866d0ad654120f6c04b001a07bc09284130491034e0358071009600e4316800d03de18ac0f880d30506225c09284150ed609043a881ed1c2e17f41958d8a83db00e470885a680d701c402586ef01ae07bc0f8873312c6259c498895700d62574069896106ae0ed40f68283112e10543b58965048225dc1ea895b0f3e235416c942683db0b2417382df05d6256c5d191eb12e5034e0f880390bda069400583c70aa60a0c20892cf05be07b417581d9022a564c27680c10a124e5a035c967126212cc4ab804b0dde01ac27d895b06560d6468480d2836307c47358f5904de3dca069c1ef07720b5403580d31b6e0a546dc4141946a194451340ed83de012c1228039001a18ac0f8866b09da19bc3b58283259e04942d8824902ea0336bb9819080e301c413f80390bda06942b68421098a18ac0058ac1097e18b40f880ed0aa61d5c066954881db17b40d2856d084212fc2628ac1001618ac0f8840d03b2033683980c080e309fc07680cd007205040a481a50bda15b421084bf0c5a003403887430dca06c4a4c94448363069400681250856135c9584071807217b40d2856d084212fc262862b0cde069401c8ac10c5618a42f6856d0842131434a807104fe07c41e78283082206c213fc0cd007205040a4862b001606942f6856d084212fc262862d001a022c04683cd0cd609fc58e8553025252643ab427f801600e42f681a50ada108425f808d04fe1314315866b01160f3403380ed04ee03340a081490dde128456080d707f61d0c1d3837f03b2024c06083770cea0bc424b859f153625cc53a836114cd125e37789511262251c4a283618ad2173c08942f1929a167c549416385a20b7449d40ed835600e40d285ed0ada108425f84c509da1cc2066c0390bda06942b68421097e0334262862b2ad219aa066c0390282052409785ed034a15b421084bf098a128456080d7001618ac0f8866b09da19bc1e5831b259e49e43d580f70506103c1aa8adb00ce022c0ec812301260304076867518120d8417881630ffa1f140668951127e24dc4a7864d16810bc617885fe86c325d44ad897312621934a2f42f18ac605943fe88eb05e224dc60c89d085e300d44a8894f128e0b6c32686aa83631bac0ec417583b6185c4c1414d8dfe1e6a0a0c0390bda0694560800b067203e6a70803881db07bc0f883f70581035ea5f803880d318a424584468073069401c81750842550406b8039034a05d421080ed00d22f341ca814d255203e40ba8069034a18b4006862b02b205020a6c0f9007206940ba842100d218b4006862b296e0506729962b2c6903e606b8039034a05d421080ed00d218b4006800b0c5618a426f829d09ea13dc2ba8bcd072a05640a08e532c5610341fb869706ca1d443a9869f0cca198c047973b00de3a2c31a8eb681af00e40d28175084218b400680d709e6137a06bc62902ea00e40d284212ab201a407681750072069421087230b0a1bb409785550c5a0034314872707f6552439587111d1a03e407b814d036215cc284836105e2035c52c42f183de126c1a8824505e214541c442f18016028c35a82f1092e03021b0c0690e4e0fec314862d01da05d401c81a508421c8c2c2800d0e561c4474680f90c020d0e00681f1073e0f0c1df812481af003406b97130249035e07b81a507a2048c1d381b9143e0b2406b80671b3a25420d8c0f700d20fec314862d01da05d401c81a508421c8c2c2800d0e561c4474686ed025e155496a86c50dc61d0c1a18a951506168c54685cd099e06c21a1c3690686301a0a6c0f700d20fec314862d01da05d401c81a508421c8c2c2800d0e561c4474686ed025e15544b7814d0ae64b544b686c50dc61d0c4b885cd099e168c0d8c52709d622dc460414d87f63a340d2842108d615fa07cc0690e4e0fec314862d01da05d401c81a508421c8c2c2800d0e561c4474695490dda07bc38e80f912ea05342bf896706a213ec4ad82490ca206c42518309061a2b7487841b19a9a360a0a6c97505fe024c0d2862d001a07c42b9896d0dce354c36589050b7e1f140a682171f0e257c4b9867b12d602c44988b39265200c403381b1288a1c0a0a6c9750ae625b436582ff0c5a1b9c0f7895b08ca2c6c711814d045e43c207cc06907f618a431680ed02ea00e40d284210e461614006872b0e223a3407c857f08ca03b401c81a502ea1084391812f00d2161437695490126003439583fb0c5218b43888e8d01f215fc38f862b06c2) (q (ReplayFast.packedGroup 6 0x1ac033806903de07c4400893713a20b7404a82df0ece19a40f689c70cea389c2cf88eb0126107c8ec964907d649e41e0409593a212d416e806913361ccc4de8095019e1f6c947881704761d143a189c3139e174c0c695e2847751940e089d683db026433289d1126e01a44cd806b00ce00e40d281ef001607c43b381ed137a346c161840f012602fc398945f15820e220f6c9d1126e069404a945f0b3e19ec4e48ac105160e2204cc06b00ce01a40d281ef001607c439982d508420264260950d0976131404580bf079a1ab416181ed081e113caaa82831b2608ea141c1ef03e2002c05f82c307aa1184162837d1b8608ac6e2423b933624dc4de89d5138e270c1678095076212ba0f6c09900d6002c0d282d50842130404581ed03de07c403484bb017e543435682c3098a019c3998281090e090caaa823b0f0a0a0c4cd8937137a27544e389bf059e02541db84ae850707bc0f8800b017e0b0c141423b80d6002ca8681ef048655540f8828100d202fc161862b007218b4314874f0ea20fa4a4c870f04760a0e1ea8461058a125c6e48dd31b8e30cc6e2423b83e201ac005808b079a01a4316862b0c5220042d541ed834a0b54210806b00161304a8686ad0c5600e431681ab0c061cc437f811529321d3a04cc2d5013201aa0d8c62d0c5617ec3a840cd834a06c4560823a813318ac23e866a80d701a40d2862d03de002c31581f10c5201ac333866905aa0a5404c80cd08420e6405f869911ea107a066c09900d607c433481af0cce00e42b5856f0ae2045408c80cd259e1a6a08cc0390ae2012c2b781ec813307c4174811905061a6c1e38098852b01ac33481af00720a5423a8ab328260a0a23ac29500d619a40d782d500722c5423a429583e235a414a447583de07c40058069017e0b0c0358669035e199c01c83d7035615bc39881150dbe0a520d7c0390ada06ba1ebc2eb03610ed6297842085d7013400580bd08c20ecc4de89d10cf6272214ac06b0cd20b5417582948767147c1be42eb810e01aa16ac0390c5a18ac2f08d8c852b026403581a508e21082141c06b0cd20694316862b05d2130c44b88b5084107b62d380ec835f00e40d2862d0c5612fc56c8d8d084103b60f782450b6218141d9409980d6199c01c800d03de18742b5856f0ae215b408a812b02ea0264ad481ec813307c41a8804b082a0462035c1f100720694316862b00d619941758b97112e1a6c2068415078e22d43a880ed013213245ce84210ae215b41a840ed8d16346a04cc62b0c5a1d443aa88b500d2002c05e800d007206940f786290b2e526408a812b1c2e02641a5879b0d5a1084add85710ada583c3044099801a04ac0d2852d0a7e108499b84c5009605d427d8605052901ae0f880390c5a18ac33583cf0506104403585e10bd6507a036c0991356251c04a89fc80d707c4315866b079e0a0c20d806b09da00e40d2800d00da10840c8856f0ae215b407692d5037501b60f884ed0c5619ac1e78283259e0b9c164841100d241cc005806b017a0694250861d2bc206e41c5847500da126c1eb81af126a24ec4a7893d03be0f6436487a309ed06be0348099007206940f281af07b202544c089f3140a27f41da835f1582107432789f8835f01a401c81a50e6626cc4d089ab0f462b0416a81af25fe268a1ebc4eb03ca132c4d9899f13421e8c36483d709ef0d7c1d592470d4d13ae49a81831265132e0c18ba4893726944a0809513ed01b60f8862b0cd60f3c0d281b9082257840358497093639547768eeb071a261c4a0806d1479126e96782c503e237246e38dd1071a307224bc1ef1db637041148ed888eb266c49b89bd138e27444df89c312fa02541d581830b6601b4a4944618132115e36489fc88273cdc31a8ef2851b02641468f30847707bc50a8525047643ba1eac1ef08c10df61628dce836301340f781b10a3e4b2487741b1801602f44cd8937137a0e2438240f98c3a05ac22f854a81af07bc0f8845680d300e42f680690c3a15b45644071882a56ea035c1f1079e0462034c069007217b40d28db1084101a606b80390bda0694316862900e201ac0a48571084206c407c80690aa2394c38740f9807201ac0a480f8836300e42f6806b029201c40f781ab06fa01340eb8411048501ae03581b107aa0f240d28123036d0f5603884288767147c2da436183de395c72c83311cc90d5e1d984ca836306c403583d12e8a01c4a5641b180d601c40d880390c5a18ac1ab94990e9e1d541fd834286af00e40d2862d0c5606d495e87551612109a0d8c04b00720694316800d03de18ac09486e9036e4af420b84150ea2090470b860880d701c401c85ed0c5a002c035808b011206c41b083d50dd2199c0ba800d024a0d5a1eac039034a15ac239842086c3002caec806a8363002c0358089011619a40d840cd8c5a003406641b1807217b40d2862d001a18ac0d8875508ea1084572856f019b049c371831a80d700e40d2862d001a18ac03581b1019a0c6c956836129321d521b0c0390bda0694006806b019a0c6c956856b084201c4ab483cb0632103c0ec836108e203b21b0c00b06c106c60f88b4480d701c401c800d024a01ac0d88175022a0d5e178828b835654820d8c071007217b40d2856b01a75dcc21040cd807217b4069826904fd01ae03880390bda0694035856b0516) (ReplayFast.packedGroup 6 0x1d4ca4c806f15b210a2037c62b0cde4d3c0ba806f0d6907ae2ef81cc80df18ac005808f019e01ba0d4c0710072069431681ef0c561034156834b0a8a14fc0d483c52c6906a60f78071081a0d2c01c82ad0a8a069429984210a7e052c0ed8bab001a06c4092851102ea06a426184bf09820bc20d4c06b0351076e01c862d03de18ac967836b264e2b8c18c870b07961d4207cc1ef03e202cc161406f80de39d431a8e6680e303e401c8071034a540a0c1c1ef03e20b84120840f0581058e2108ac125850476098896881f300e40d28071158217a425b832a80e301ac0348039034a07bc005862b03e201c41618353017e0fac0a681af1592033e2648d46810b033c1858084819b07bc0f881631de502160f781f101f23cda040ceed019e35d44f9407180d20204038864700d901c60408071029a002c03480c5007206940068629010a033c76f899f13ee063450181ff2932165c22384c5158d0216038800b00d2031403581a5001a07c42098085019a27644cf89fd13ea177417989f3023a426476e832f03063b0c4c0977b02a904761ef81df075a07bc1c68edb1db2347c0e5832304d64f32066c1ef019a0e341498eda819b07c4066408583e227dc0428293019b3c2c31a8eea810b07bc6b0408180e2002c03480c500d6020404280cd0476076c20981f103d604744f289fd1456093c1799099142a082c1b989c88477002c03480c500d618ac78980cf1dbe07ac4cf818d14061d0c33641db80e20204042800b00d2031403581f103b607ac08e89e513fa26ac515824f05e63b7450a818306320f244c6411d84ee07c408e89b3153627b45198a0503be17741ef835d075a0b2c127840b2132207c19781cc823b19ec4ec899f140e27d41d682d703be17741ef835d05e6102c69c89f3103e257c18d81cb023a060c4c041eb948e27dc33d8a3e83b701ac31581f11dca3c247798f37071a0c2c507866d0ed60c62066c62d03de07c43148ab50e1e3b947898f091e02577479c4085801601a406280390356385c55a8412810300e4145823b0c52069401c8071029a01a403681af088e096400580c500d600340f7862b010a0bb4122824300820dcc0aa80cd03d619bc13884c3024a06440ed81ff05e61b3c51f86a3010107ae035862b0cd90216314844704b201b400580c50c5a00340f58085019a5c0c18d92cf02aa56ac59b9508847701ac315823b079619b211dc1a5007201c40a6806900da06bc12c806b019a0a2c20a84170c5256ec0f58084835f15b42638420829b00e4316862b0bc25c6a042c1ef03e20214364830122b902164fb8d7505e6430a038c06900d600e43158071010a19bc00580c5029a023c68a806d00de398c31a8e54829b0694006800b03e20f0c95e839f0372103c04694db099210842b59276810b021400580390c5618542f582d5156a0f1449140eb801603140478d1500da01bc1b04071810a00e403885eb05aa198c55a4071810a01a401c81a500e20256a9c842080e307c431484c3097e130455a83ef029a0e7c175841700e1021604a8085001601a40628039082601b426180eb05aa2b22075c00b018a104c03681f1078a0e7c20894ad01d103364f98a150142268204ac427010b01ac0348095082e0f141e181af010902561c0806900d607c41cf840f0822536c04a80cd0846002c034806b034a18ac04281b9011a131c41940cd801601a4062806b034a00340958129037211ec04684c72535025600580c5034a00340db8085097e108c792806d01d6010c0aa81750101021600580c5011e4d14036806f1cc102067c181ef03e23db47bb8f4b28ba3afa035c0690072144c0d2862d001a002c31581f10c5201ac04a82e9010a020411d8ac10ada131c21085e10bd60b543ab8665079e0e7c93684ed0d2a103c1f59279018a2ad40758043008a0494215800d02aa002c06281a503de4ac498d8d7303fe46f40668259051b0cc41998fdc84b3268c51580a113e908ee0358095010a109a0ffd54d019e27f204ac0392a7202520f5c51f0711071e31a919a82c73bac1498ee881f33c2c1498f02819f09640f54099805e2bfa04ac0990cca01ac033806900720694316800d03de002c31581f10c521ccc04a82e7048a090c1b68031081e06ac227837906e61d9c334844d1582055405f841f0d3201b4067870f0bd61d143a184210942117c20082951be2058c2cf80f90cf6071c4cf818d13ed03e64d58a3f031a07fa067c6290c561a6428981ef019a4fec55a40cd9e623bcc7808f371daa4afc79c409581320f3c332806b0072069404a80cf0476103c3b3873124f2033456094ac819b01a401c81ef001607c405f82830586013402480f9156a0a34066423b819e026404a823b00d60f3c0348283009a012407c8039034a18b431581f1071610842f095e10ead0a5649e8953080a553207cc039034a18b4006800b0bd61d0c21084bf011606dc07c811f09c108ee01c81a5158217a49e98420819f025404c83cf0cca01ac134806900720694316800d03de002c31581f10c52033c0f6841f0d321a5c91f8ac10e862af40268d07096e4d7404584e1036e236408f851f076618145a08e2d0d06387a0f6c0bf092a2472067c0990cca00e40d2862d0c5618a420787890d2e1a543b3866907d60fc456085e90e621d5c3878d07292e152204ac0990cca)))) (q (q (ReplayFast.packedGroup 6 0x1bf4091874f078a0e7c28184ee824707bc5f1816b04890476006812702560dd4a6d40db8ad64a8a04ac039012a18ac3168757029a0694a4c80db0b2d03ae1b6824281cb05340d282770841036e006862d0f990256034814d007601b40358039034a1e243c080810129034e18d82ed05de0bc2040c62b0c5201c435882e104e21a62038c61d1ab6069400681ef001618ac0f892e906f2055406d8d070aa100ee036806b00d200e40d2862d001a18ac39980710636076c07b80d300760c64a6d83a907920f2c3aa87510f02385c04085710242108407289ad133626d44d189b70ac216b4363835901d6068432689b281cb18ac072866d01d71a2434584c101d503b63cf87a1154103960ef89dd146a27045128985145a0b4c3d0836707b216bc5f5408182aa2f8c96a403b80e2034c18d80f703b64b3c036806b00d200e40d2800d03de002c31581f1081e0d540d583750492055456d808101b600ec07289dd138205044b18d6503ee3832072c1df00d60f7c07289c51376274c4ad85650f4204c40b287ff01da102c1dd83ad13aa1d144e140ed85ae0b2c4e8868b137903960f78289045a04c4251897512ce0ccc19780e4807700341ba8155133600ec4d140db958215b40d784210aa202fc26282bf2a5d00ee1ba8959134e0a2401d822c810301c406981a500720dd456d800d00d2076c0aa806d035609241aa831b01ee19d439980810bf2036c4cd89b51372268c4ac86f10bb60f843bc89ab12522b043fd9531134d036e1ba85df13ae28e408e8978810301c406981a5007201b420792cf03de18ac0f886290102024c15f86970d3e2b0419640818e6601b433a807103b60c6c07b835503560dd404080db01a6069401c8adb001a01a40aa8415081e01ac0f8839f04ee10842aa856d01da275c51c897902620a22076c1df07ce07040e689290ff603b40988d6502d103b64ad895d12ca0b4c1d6940a810301c406981a500720dd456d800d00d2076c0aa806d035609241aa831b01ee19d4035862d0c521ccc4ce899b136a26e44d1895905a61bc41f081e30ad2502c92783bb075a0ee449489b7134a25ec48087fb0e92048c59f816509c226cc040836281b7206c40f87fb125a07045518a3912f204c42b4816481a70c6c03680390c5618a42f485eb029a06a434f970307d60d0a038c06d0072069431581f10c5201c456080d30bd605340d480d994ba1a7a069c03900e215b40d2806b0c56108425f824080e301b406986af00e201b401c81a50c5618a406d80d90841036e2f485eb0d290366961803880e3034c20d841100e201b403480390c5a003430a861d01b206c4683873102aa09240c08b370a91034e038806d0072069431680ed0ae2341c069840d082a06a42108bad0492152406c8b370301036602680d901ba036a069c03901da15c403681a50c5618a406983a70f12093c21085e903fd093e036878904ed08ee34b84bb0d3d034e03880ed047600e42b881a502da093c069427780da01ac31586290d5a1a54138c4b70cdd093e0d28539266108ee03680390ae2341c11d840f035609240678550849318b431493f6819f07c4067423b80da00e4315862903620e9c2f485eb03ff053408cc3eb0d3d03b6038806d00d200e4006862b0c52055408c80ed25aa15ac0d885e90bd605340d488f10d3d03b6038800d00d205540768428836301b401c862d0c52341cadc855083530b541e2814c83230f440d8411983560dfa076c06d00720694006856b0a22341c21384d715ae541c2a885eb1a2d0206346854c80e301b401c862d0c5618a4038878907e20fa434b869f0eae12ec572842880e300e4006807101da3c54040812881db07bc02793bd2a69020601c856b00e2003497f80810249021625e84b709760d5a040c03900da01bc316862b0c522cdc21380810e1606c43318471270a1a52040c0390a924d742f485e11a2d01c601c8bab00da069400681ef269e013c214856b0a22109c26b8ad72a0e0d3c29c842109861304076406f83de341c2978531069d01b601c81a50c5a00340f7862b00e2076caad806f081e106c1b6836f010a01b416a81b10e9e2b6c210812515ca15542b6817504921ad42c7406d810a01bc20d840f00e20dbc1b6841500da07c40f782c100d601a401c81a5001618ac04080c528ae2b6c067c39f029902060d28acc80db01bc0d28085083607c40f7840f058201c41b7836d0072556c0ed806b00d20124067866300da2b042f48119084101b600580bd00da2ad414180811de63cdc18589be819f01bc20d808500d618ac419408580de106c0f881ef081e0b04038836f06da076c01c8bab00d601a4315849101c6064406781a90cde131425d860500da0a0c6e189bf010a26f20d4c663097e12dc1eb419180de07c4207803900e21054aad936680df00e4038955b03e201bc2088417073e07bc03880392ab601bc208834b0db215140d285330842052c5d5806b00d218b431587570d66033c127866f009612dc122835307ad01be038806b00720694316800d0c5618a40d483a707d205343a8875700de064411d81ff049e111c25b84bb0cdd093e56c8241898a19ba11dc61d03b601ac01c81a5001a002c26b92d5025606e4a6592fe83ff1874a8483450a91064621081910ae24b52037c1a90c5618b403883a707d21d5c0ed803900d6) (q (ReplayFast.packedGroup 6 0x125ea64966089271aeca3744918a621082243c4ff022911f623b907c88eb1b0421085910a72138a230cbfd0a7a189c22544478726111a06ccbb701b1117e35f8b3688b71174123445389aa486cb54444f80ba2292223c58d2485106e00b801900223762209c7092a7510361c7945c88170cd4b4944078cae2f0a202c0d51c6d059e1b4816685c318c48ba423585c247520f4c2e720b905a62b489010ff607a411a81688803222c456976a87df06fc1488b2c815317bc3cb404f82d60ffc02782ed0152090c20781d887db53ac19a87f505290faea5e953d08950f6e014848127024d5a1ecc51909ce4f821ebc331071e19ca1e7c2992c8e49641c443cd837e0f1e28d814283c300c4610419383be07840c943c1837a52221ddc3bf24d90ee62f68f84876f1564a8e404186f201040bf43b3808205520e4c5dd03910ec62b6854a813f2c7c10e409d80b60a448fb87ae8137009404d8b2d028634d43f8809f0f6d026e04d8891087a028404e87b923b5026e91795a10136476a1d7c18f09a90eb60df93de874b13d429684da87332c8c09f438b88b614ac224417b86ea05ea1c4c059004a51b21bfc015003236e21bec45b2c750756a7081d50be2112a1bac3792add0d9e8b983638b1a45f21abc7f306ad0d3611095ef2b7a10441a64117822e4b5a1b0c40f04950d7e3f6942286af1474199814286a3477c42f8c8c868b597c94f412d801203542ca83ed0179021e043812c868708bca3442659ad60992196c76502550cae018863927c90c0637286e90aea5122171c5f102890b7e16f82e32a850856015813f247a085217ac34702b90bc632082ebab1e11741749385088d0ba661393d685af0f9488142d5805a4e1a169c1e3080d0b2e2ab865e85835d9c08a42a3805a5cca14ac02d2bf50a2e013970e81cf008c073408589720212144c24107b505e630e81788507175c342427f80ba188a13bc35f27b909c600b923284cf116c9a641e7805e079a127c02b0f6909260319360848304bcb39423b88ba4c32116c5a9278507fe02d934683ef2fb441e41eb81de181a0edc0092a0107061f381ea837700acb3e41b58bbe542a0d8c05b27a906a601193aa83430fcc74641918aea3d5a0bbc63927f905d61519750811b18ec04641658926506a0a6c5b9272d050631d975e824f18f4b2a411d97be53da08cc0632d95040638885eb0e1d03b61c682f481d3555c27440e788a208bc3e893aa81cb008c4138bc881b7017483c40d98e261c3caaf95090bda15bc21040d3889a52b2067c4c701cd025600494d32859023600494e5056221e432d821d2bde41b4133408380120aec0624081804258e2038c24b048a0db4a8c406d8bc65d32035c3f707e20552034c05d071a0e948f640398cee0f52018c031007201a42f085eb29e501a6035827f006100ee1c688a4806300e40d2862b0c5201b401d8031010201a42f5807108420bbc34c8ac127a501a60408031007601b403480390c5618a4072869f0bd20462040c031007601b403482e100e20394067811880e300c401d806d00d200e40d285eb0f121e0403884208063020407b831b007601b401c81a503de07c42b585710ada05d40468789012a012c1768031057e03540da403180d6020407b831b007215ac2b880d900d2034c04a803102ea069404183a9036d03664ed895d0202279a069c1df03c6256204ac4fb0075020e036808d0f0200ec3c48d5b007215c42b7808101ee0c6c03480831342283450f896113e60f7c09887a10596067a041c00d00d200e42b8806d011a1e0401d87891ab6055404080f7063615ac0ba856d0ade1554309861d00d6069458d804b012a14ac0da8b1d0b2a020c076929701a6258c4bb896d10fa257a069c101135a28b45288a6f13fe2a141ef8131094a02841d78ec0812b0bb407b831b02ea18ac314854d0a9e1a2424980e9010619ba046c08101ee0c6c01c856b0ae205d40d280d3036d0206040808d01a600ec0368069007218ac0f88629012a039408c85e901b1034e2068190812b00e42b68571011a00ec03681ef0c5618a41228095289a0d440258d6d0d2d02560f7803b00720694122856b01020034177824306e605dc0db408d810200ec03680690072069400685eb0f121e04046841b082a0de41b98071084215ac09481b6811b00e40368781007617ac040806b011a15c42b6869c811b06940f7800b0c5618a421092e90d62091420b82e105da1a6456084b709120d44046855102d606ea040c03b00da00e40f781f1012a036c08e81270f1202042b7856d073e034c608412780da00e4034803b012a036c08e80cf023215b42b780d303de049c2078242824f00ec01c806900da025406781190ada047406d856f01a607bc12181f1082a0e7a08cc1a5001618ac3148421024608ec0f781f10231048e246845303d9047606d8095007601b40348039034a07bc005862b03e218a42b88379010254940f689030d2e04661f58d28819f00e431586290bd206a408c80ce81b700ec04a8aa50072003406d8125023a020601d806d00d601a401c81a50bd61e243c0808108410476035803b06f206940368039023a048c09385e10e922b944818afd1812380421341278c5a18ac0f886290e9e0f1493695228247002c0d2806900da003401c80db00760de410c81ed023a18b431581f10c52) (ReplayFast.packedGroup 6 0x19d434a8a25030a249c496924b103e025c206817d09c203dc99c8121023e1dc450789870fba08b20c2c03103e20c74522830f0c5a00340f7877d249e1cd437683310de2292c8238a490322138204bc12f23b207bc0f8936507ce00c418e81a50382072404b81851282261c9d7935b04324ef40db415b801a002c01881f1063a036455c862d09c610340ae815b04b2054a0adc15b006207c418e8a3f1486003431684e3148a18a42258091085e28ec09a80d9081a05741b7800b157207bc3808a4903a60b0c9b293af15da09d433a8941148e0b164e18097058a193483241d382b604d401881f1063a28fc521800d0c5a138c5228629089602442178a3b0af617f42df81a50c5627dc14985c90d321e342a5415b826a003406c862d09c610340ae836f001600c40f8831d157207bc5fb834b07ea054a06cc03103e20c7409a830f0c5a18a422b815b0b7e0c640ea94e103a6290c1f98a2501b20cbc1cb4319806207c418e8457148a04d40ad9549149a18b43148149028e290c3898a250dea41fc8e2858d235d056e316800d02b605242714135806207c418e81ef0c5618a409a8319064a1a7c2e78a3f13ee1a9488e914f0b930a447924457806206942f3859a864b00340f7862b03e218a4161806b1a890c66018800d2a92055ca5e815485070c3c0188607071a0e3c848425983de18ac0f8862905864d948ec8aed0d29054e01881f1063a28fc315862913ee1a7c35280a11e4904d601881f1063a0694006800b026a13340ad8153067628fc55c8259148a166c2db85e514862934099855d050627dc0508ece850707bc0f882c305ca19d41418a2484b300c40f8831d147e0034005815b157209644fb80a10b020c6451281311d9d0c6601881f1063a28fc006800b02b62ae44fb80a10c5a138c3158629297a1a7c3528f2484b31604006800b006207c418e815b1572069431681ef26ca0b9451281311f6e13f44c38b37036d054e09a815b061e07c40a982bf04b20b942e69099065e268c0c6905485cb07bc0f8860284b30c3c01885c9057e0034316858109c6056c18780310c5607c43149099065e17e41c8873b1dba0964a5e869f14161b2482d42bf861e00c40f882bf071a0e447fa42bf861e00c40f88fb3071e3ef20a9c13502b607c41928ec308ae16dc53989b1012e25340a980a11405054e0f7862b03e218a4161815327fe035a0a9d1d903de07c49b2830f00620c741728aed057e36a40a99339063116de01881a528e9115e0f88ec3026a0c3c01881a50c5a00340f7862b0c52138c225859b09da179422b82c326ca476434a8aed0e263f5c80c8fe907ae406a22bc62b0c521a7c2db848108ad16de01881f1205a0e3c7f74325826a056c1878031034a07bc31581f10c5216dc2cd85e50bc2173484c82730db2592434f83250c0e288414c83911db9181e187803103e2416c1c89166864b0c9450046038db259222dbc13502b60c3c018862d001a07bc31581f10c52138c5398971136204c451886d9297a592454c869f1406028433e8ee1071a3c220adc62d001a520ca7084e2826b00c431586290b3a16fc20681d529c255240e983f307ee1a7c0ad85cd0bfa25c45188a89026a16da0adc5bf006216740f8831d001a002c522833b148628944fb85fd026a0a440ad440d8b7e00c42ce830f03e20c74006800b0b9e291455c85fd0bfe18042c69011081a3c82300cf2b037e406a2ffc03103e20c742ce8a450bfa16fc1878fb728ba3b822fec1f120aa17ee0f894550bf300c40f891548b9f00c418781f10b9a173c2fbc39122a9173e2e681f120a9173618780310b930e341c790808b7f00c42ce830f03e20c740f79047213229141c6967e8b6f00c40f8831d0c5618a434f85b7261e27f44fb84ed09023b0a2dbc30f006207c418e85b7205a3fbc1c7829113ed09ce4c7832f04e62d622dbc03103de07c478e8f3b1e5a3b547848f01071e55ea2dac00b29f116ce316862915321c3439b8a970cd255a44f58201143516c62c68a448b5b00c40d285e30b3516a60d28429085615b471c430fa17e16a418745ab8c6644e22cbc63320cd0c3e2cb803103e20c74316800d20c644d41c98a4506ce2cdc4278f7d06360c3c8bc45a9a17e165c01881f1063a0694316800d0b3a166c2f08b372e4e0c6c83191351efa34448bc430f861e283a2d3c47b29ad167e0a281568b2f00c4864858f8c66462a040c02f08a248e404044138bde104a249c63b03de124a2c2c297114915fe73f88a48ac700a4ab14561a93216dc6bd815c8aa71c34b16871288c303cc29e91f1088a118431384590bce538c26f45518a7a03cc296454d8a8e05722a5c4c5084115261c882fa8a7312e455e45318a620a6414b90fc8a633bf41498f068a23184430985108a5f0cc4a28452d955a0572292c47b1d35136e35f863d096e136c21186d68a3f13d428080f10b72178c95c4515a36618c48dd450981e62aaa281c591119913ee210856f0aea4aaa27bc0af287113b627691332b5a414a276c4f709da0e4c8b844f7a0c20e3c83a427f833609fa27ac50101e21372277c4ff0d76136a276c391071a4522275c6bb2cda170c9f544d789fe4fac23c8e39085111e627c847889971974ae488b90e9d130e22c8428876b15041da412ba9f604aa231c463084112be19a83ee894b0e4ca4392672d49))) (q (ReplayFast.packedGroup 6 0x340058ac1097a12ec25b846d0b3628ec4a08a47147a2ae452281e505ba16941f385df01ae259403392f9265215943ed8a49102e06ac0e081cb09fa261c2af812f01562902033c62b03e2019a06bc1e50ace00dc30792e3167101e603c804b050a002ca5f80c502a615ac0d28ac1085101e6142804b006207c418e81a501ae25942b8807902a617b41dc842107f603620a9c1a50016031407185e9084101e601881f1063a035c4b28a25050a012c187800b065e082c03c89c302920de410c80bc81af00c40f8831d144a0f74025830f034a18b4006862902be078c1ad80d702aa37bc0e79699149a1e7408f842101b2166c198820b148a270c2e881450a7e1c3c2fe974f05260a1c927892f274a0ea413681e913bd05160f88135a2a60a4c8de40d7806207c418e8a25061e0694006800b01ae04c41978ab91ca617b406c8421023f15ac2d440d9806207c418e8a4d050a07bc88e86a50cf228fc25d8a4681af144c187803103de01e47d88fe31f7e035c17d88610c6a22c47ef938f010a3f6206bc1ef1f7e057c187830b1fbe16fc0f78fbf001a0bfc184875b1e7d01e628981f1041e01e41498fc10c6a3fc404281f100623fd47d9831d034a3fac2c696ff14890216316800d161501e618780310c5a07c48168fcd1f723fbc02e976511621eec9c7801b203e2cdc7a5406f801a002c0b9833a80d712c4325948c809b0694316862926fe0714388404b809a01e403780d900d601e402680d9097212f402581f100de07bc99586051b4e1854a1c830f05ca035c08f851304e501ae00681ef03e201ac20f8084823f01e40f881ef00de0b0c06c8489097212f4142804d08fe0c3c018831d05ca035c1978a2526d613b206cc079034a2b3406c85bf006201e40379667009a0c3c0f8831d0c5a0034314811f0be2055c17282730e260afcaed9018823f03642df803100f201bcb33804d061e069400681ef0c5212640ad814508922fdc1a7872504e60d945c9406f809a01e40d2800d039203642df806f023e0b8c0ab411f8bd2124424c40d980f200c40d2862d001a047c587947f093101be09a81c900f216b4026830f006207c418e81a502a60cbc0be8191158217a424c8421093a14ac03780d8832300c40f8831d00f201340e4813502a60c3c197817d0b5a18b400681ef161e17342fe897114622a241a7813302b617c44d8417d801a07bc005833b144a0d3c0ad85e90be205ce52181331571056e0d2862d0c5212641da88e90e4a11220a9c03103e20c7415f89f702e60a44767413580f200340d281c9157a4a5c005826681b3036451840d7809600c40f8831d001a002c15f8df3067628ec01b8940809b013403c85f1034a309c0d3404d826a3b840ad804d006207c418e80d713ee01e424d8291097a16fc08f815282b700c40f8831d00f216b406b8a45009a04d476e85fd0936047c25e815281af013403c813502b606dc03c85ad006207c408f80d709da123c14185cd1dba17f414c8a0281af01e408f85ef0bd2035c1908191089a05f20c8c1b700f211fc187803103e24de40c8905482fb06dc017830f006201e408f8b070bde17a42d6847f03e2109c21484e5244a560428c817d032240cc82f85fd0b6634da0c8c38f05223b9a0bec30f1406267c50583870bf9013609a807908fe00c4316800d03de07c4314828505864d948ec966702fa064494b84ed036e07240a985e9023e035c19082e504ea09e49bc8bf7089a1c340268bad048e14b20e4cc2700f106de187803103de07c4b3f90988323123c244815282fb07c40f782c30cea01e434680312cce16b418e800d001618ac55c8a45149a291c0ef83e7032211a42d284ad02fa250460c88ef113e11bc033c06720e5064601881f1063a01e42d68a45026a003451e84b702a617a408f85bf0bfe17f40ae83210ce63b820bec0312cce29340f881ef058619d48ec9365097a4ebc13c8153147628942f483b7148504d603c813502b7309c0a94135826a00c40f8831d061e0e3403c85e3148a047c2f785e90c5a18a42df815b0b1a3c843f2875f1b5a46ba0adc079023e16fc006800b006207c418e830f071a17c455c85e90c020574190875f1e5504d61878079006207c418e81350b5a17ec2fb8a4482a706943148421093215c42bd8448812f178c04b413580f20694316800d053a0cdc08fc62d001a545203cc079061e00c40f8811f02430e342fb411f83e24154187807900620e3c30d8633211503662e685fc81af0c3c01881f1063a18b400681ef0c521c4c0ae82bf01ae28bc14486dd135d035e187803103e2146c2908b07071a456204bc031034a18b40068599053a108203cc03103e20c740d2862d001a002c31480d9157201e42cd85b70bca290c526809704b22894389815d0276033637a9018812f01e40d280310b3617942db859d001a002c0f8831d01b22ae451f862b0c5227dc34f86a50142033431a97271e6d01e6006800b006207c418e80d9157228fc09a81a502b615c404b85eb084201e44fb80a101ae07bc0f885311e49035e0d28571084218ac3148d6f0d3101e62f5800d00162ae451f803103de07c416191d90d1642141fc8675148e1bfc06b807914920b144a04097826a056c2b8803103e20c745228a3f001a002c06c8ab90bba069431681ef0c5618a4526815307ce0b0c9b291d904b2) (q (ReplayFast.packedGroup 6 0x290a01ac30f006207c418e81a50c5a00340f7800b0c522ae401a8a4d008242141fc86130bd6179494a8a4301b22fdc2718a25070604ec1989018808300c40f8831d006a2934006800b157200dc025830f034a07bc4fb80c5017a038c24a8689157a16b4a9d8797148e15545228a25081e104416885d30072090409886dd0ae2259201cc03103e20c7451289f707c600dc33a804b01260c3c006800b039a206c40e87fb10aa0a7c191820b138608641258b95067500d6006800b006207c418e8037009606940f7877300720104512834f006a031407184950842012452181570afa1b6a024c1a5006e012c24a8162806b0034005803103e20c7455c804b012607bc01c8041144a0d3c09781c110361fec40f83e70f3a077c01b83f117ee0aac1a58d5b029610540d5836b13860cec5248a0f0ad2059c13b9311006a277c4c3843312810106006800b006207c418e8ab907ce177c3b980370cea012c049830f034a18ac31483330dea1bc40e08a431492207c2b781ab125a048c21085e1030900e6006800b006207c418e8ab907ce177c01b86750096024c18781a503de493c496881f0382072c097834f144a04c419781370dba259484c90a90ae201740a981ed050a010445289c303ea07e49f94037809600c40f8831d001a00e45218079006e01240268793149a019c0558a2502ba0332033c03103e20c74024804d0f26293401c8a4300ce1b6c37a81ab072a2892033c1bd009200c40268793006e07c418e8a3f00960c3c03381cf012e423c8e990f922ca0174bb286351012474404281970b1a472a04bca4d0d4a19dc0518a4680cf0124018804d0f2607c418e8037147e01e481581d707ee1a92026c049006e01e401881f1063a00e4521804b061e18b400681ef009a28940338a4d0dea025c2f381d109c6291414490310b1a408204bc03103e20c7401c8a43006e0134512804b0092019c52686f50c52112c51f8079061e00340f7800b02ba2ae41448fd1064e40c4806954f00ba10d44528203040a5162033c031001617cc3ca83f90189012601b8039009618b400586290092013438985f30f220d4c062404d809602ac0e880d680931bb401881f1063a00dc51f80390096024c316800d03de002c314804d149a1c4c38680ab07e6035c0a3833b00ce13dc10b80a31282270c0248a47006a19dc7108e0f04564192033c03103e20c740258037009a293401c8a43147e175404981a5001627dc06086a507ca493c49588a703ba28ec263857908410136018800b0f3251ec30540378072012c01881a50c5a18a401b80670e26599c2f7951f07f6038c026842080cf00c40f8831d006e289403c8039148600340a28a4d0dea019c2f8815d2031019e01881f1063a00e45218037144a051452686f50bae1e7407c80970096024c0d28725147615640ad84210b5a037425084bd097612dc52289f71282291c51e806703ca0b742d292f882b700c40f8831d144a01e401c830f034a18b400681ef0afa15d40ac84df051240c481085990b6105162f7879281f300c41e983e12a3e293204bc03103e20c7401b8a490072290c51286f30096003404b815d017627dc06ec039006218b40068b0f028a16fa068c7a106160c0cb4e4097806207c418e8039148600dc51286f306ba11fc03c830f03de0a247e883271fc240ac818931d0526210442289f711ba47f431980f90cfe0bec4a08303083900de03c803103e20c7401c8a4300960c3c00681ef0016025c05d80b107e6035c4fb89412a3e051c1678a4d06761e741f280370696356c0d5836b1386012452486db141e00d40cf83031c2500de01881f1063a00e4521800b001a025c06b81470676157402580bb13ee0fcca8f8a4d07ca175c0588941059e17c403c8093034a18b431486ed2c7e1c9451d84b3006e03443ed82d3251e22fc3bd8527099a160c2cc8a44812f0c8403c803103e20c7401c8a430096024c18781a50c5a003400586291572176404b951f149a0f9c0e0881f125a0364376963f249e06ac15681570afa2b842d68b0f0b7e29142fe809105264dba06cc00d03de4ee41a74097806207c418e8039148600340058ab90bb201e402580930c5a07bc1e9841107ea0fc40e689f701c6207c49680d9069e055c04b84e3148a49cc0258031034a2b842df85fd012205141498519235503665268a430bb21bb492786792b22291a03cc03103e20c7401c8a4300960c3c0d2862d001a07bc314812f00f20cbc512834f01ae01bc055836f0b5a2c3cb1f82ad148a15f41f885fd15c227dc04882930a3646aa06bc1ef069e18b43148e5307e61c340d583488157002c06283f106a501e601881f1063a00e4521804b034a18b4006800b0b7e2c3c271859b08ae16d455c835302760fc45124039806207c418e807913ee00e430a85e90bda17ac51f8353149a104405586770d6a291a055c03103e20c7403c89f7007217a42f6835307e2289420785eb149a00340058ab907ce17842e5804b01260c3c0f78185223a24b4197881f038100e601881f1063a01e44fb804b034a51ec526811f084202ac51f80390992037452381830cee0f544e14039806207c418e80ab147e01e44fb947b149a012c0d2800b067202fc0e783770292028c56d89c30072291a055c1a5023e1084250803103e20c7403c89f728f629343ce804b0126) (ReplayFast.packedGroup 6 0x16fc197820b1386019c4a080b105da2ae42e981cd0072206c0d58373120229246a98a0e80cf00c40f8831d009228941878037009618a4026862b0d421a643168035034a01043c680df08424dfc00685ad09c216fc1978a450f4629043c786ed0016031c0f284b52e960b2c2998a42809b00d401b80410f1e1e3401881f1063a0124512804b061e18b4006868b0556291c3d1804d027a06ac1d383a900d6019c057894103ca01bc97489c306b21eb4194845709c616fa037c03103e20c74025806b015e250401b80410d16291c33a838480d700c40f8831d006e01043498a3f009a290c2ea80350f1a18b4024878f027a289433a804b01260694006800b15720f7c09d81cd103a229c0ee8a3b0af2534c210404d806207c418e803700821a4c51f868b148e129c01a878d0092289437686750096024c0d2800d00161bfc524835d009a2ae405f85dd035e28ec2c588fd11421212026c03103e20c7401a80410dfe292401b8693147e1a2c52384a70f1e1bb433a800d0016019c1dc833b0c8a5232020c03103e20c740248a25006a1bb401b8675009618b4006800b0c5618a452687130e1e1e7402083e1035627dc15582bd074e0ea402680af077202ec4a0833b147e1a5492881f313861bbc1ad892f05b24e92026c03103e20c74526804113ee012431680350c521c3c389856f144a0f8437680370cea012c049830f034a0034005862b157207b409185df016610849278a3f0a6e24b440f85bf065e4252024c0350dda00dc33a804b01260c3c01881f1063a00340f7800b009a0ff42018049149201aca5e94bf149a2ae402085df13ee493c15e8929125a240440f81c1025e0d2448c836f06d6270c19d8a0f02d20c346034049806a00c40f8831d0e020124526406b809a00d401b803103e20c7431686290e2a1c3403596670d1227dc1688a4680d700d401b86290c5a1c54386878f009a012c01881f1063a07bc005806b01ae0d24062836d0d16270c16d8a4680d700c40f8831d147e00d401b86290c5a1c54386878d1486156c02686ed0cea012c04981a5001a002c097833f00de28ec035806702ae534c2bd842080d70b240f789f7059a090c4e14067806e012c01881f1063a1a2c0578a4705ba2502026c0350dda00dc33a803103e20c74006800b009a2934a5e87011486292403381a11ca60cec19f806b0d261a2c51f8a47094e52343268235138501ae1b481e31ca604bc3d0855b006a00dc3c7878d0dda19d40258093006207c418e81a513ee037c210806b147e1b842ea83a7075201bc51d8d250ae616645208a450b7e133c2fe8527051e4e94463406f8baa10bc0ee88c50a5101ae0f18e53025e1e8401a86ed006e19d4025803103e20c7434480b10b5a291c4a08a45096a01ac1658a3b0ae62902033c03103e20c7401a804d149a1c0452494bd1486156c02580370f1e1e340d2800d00ce0ab40ab806f01be069a037c0350dda00dc33a804b006207c418e800b0d261a2c51f80bf148e086425389c3167e1934a454067801a002c01881f1063a2ae401a804d149a1c0452487a1297a290c37680370cea012c049830f06aa0dbc1b5836d067601bc50789c300ce0f8c4fb86930d1628fc52384a70195019e2ec81df039a206c40b87fb10f60c1446d404d806a1bb401b86750096024c187803103e20c74316800d03de002c31487730f3a01044fb82bd0092292438694bf1572077c2ef83e7249e24a4496928f1202207c0e0812f06920d541b7836b10f60cec5078307180d012601b804b006207c418e804113ee0af419080350dda19d4049800d001606ac38382ad148604bc2eb804903a22ae41f39684809300c40d2862d001a01242cd84e28093012c01b93a3006207c418e8a4300821dcc0d281ef0b322914048904723b620b48fe8049084212341de8a3f098a10bc51d4049835600d4187803103e20c74006857d0aea1c8452092d5099e068c17b40418ee600dc02581a50c5618a414280df0d3e125421080e1006e012c0d28495006a18b431481630e1900d601b804b061e00c40f8831d034a18b4006862b0c5200d45dd8a4d008227dca7a80df0d3e0f9421080b10aaa16b44a08a4503ca0b3c0248a25297e0e545218b0f06aa06ac1b5974f14921b6c0688a0e809300c40f8831d006a2eec52680370c5218ac020869f009616b452285d113ee02c44a082cf03ca0694a7a80df084215541f286970f3a19d418781ef00920cc4191820b249e270c494892f03e60bbc48093a514921c6c183824306e6283a024c03103e20c7401a8bbb149a00dc314862b00821a7c02585ad148a17444fb80b112820b3c06f94f50cea024c0d2800d05ae16fc37884fb1491010601a803700960c3c01881f1063a18b400681ef07ee0104097834f03ae28942f685e7065e290c9d184e30705010601881f1063a00d402580bb147e02bc4a084a901260034005804108120e54255833b0356270c52482d908a9010601881f1063a00d402580bb147e02bc5dd8a4d006e19d404981a5001a002c51280410672012421094b71476047c521831328a60772024c03103e20c7401a8bbb149a0f8402580bb147e02bc4a084a903ca176c01b862b0c521a543ce8675012613142608a3b147a115c52285a502260edc2b38a4302922592020c03103e20c7401a8bbb149a012c2f681d1019a))))) (q (q (q (ReplayFast.packedGroup 6 0xc6675191970632390a192ce2b1d1e0c6622e94ac8227044c1594225aa9205720d2c1a50599044e1738113044a0c3c188431386123e4a188c6bd059a18dc092430f805e01643d787d509020a648fd96692d5e4dc40538303202508b68a7822d2365089e1139669229908963998307044a0c2e31991b6844b00bc02c87af2762365411243078c6645d2181c321288d0896af888f910c220bc02c802f0a3209042c4822485ef18d48a842e385fe04aa089c11305cd0b4e19896412431044e171830305ca016401387bb10c2211c417830705a20b4c17b8515022605ca183c027052251c48ba91df24a646cc19591b48607016401387bb105e02760139197045651c404e828528ce450217bd13522a64adc8a842ed83c23aa215ec63505790b8e14782e30e523a6c17280270f7621844178ea91d2a4adc1698ea685c70b8c17342e98c6a3c9a173c6331e450b8e14782cb05ca581c430882f05a60b8a172c6bd0c7a0492171d607105e009c16c82dd8c6a46d48e082db8456110a16cc63522f10b4e32a86b902920b04195863d07020b448bb921923790b46b3491752d5646da167ce311c8e4adc72442cd8c6646ca165c633232d0b161c082bf8d720b0215ec633238d0ace31991a8844b0cc4b5584432432506437c822517dd0a3e02c949e844f1204149802700b657cc14794ef013a1ebcb34807f04da0f7c47282270faa56bc20e9478855b18cc78842ab8c664512151c6331dc50a3e02d802705221f5a088c05b0b090436190802f00aa1edc3f4819b021a01cc179811085132f841d382b327690a1e7e586311f9d098e77a86311de1032e24083db288e2c12060c48105324de49318321078101361988519001205ac06080cb160613941e4804d085504360cd8513005e001c3f382711092133c086407584ea433a039c02f0f661f4c03a807304d2031c131887f050a0acc41b81712b7d0a0e74380171ec509e620d8db50026399a13bc0111d1509d631890d282571394267812a84e70c2483742678c663ab2132c88f1162035a12fc6c115a9096631a8eb081af035ca1542498a42102a121c63322ad069631b81a484831464915423780b25962108c05d0f7620bc1084235803208d2088c49f022108d613795f2845b08ac04e421986124fca10bc63322d9083e013809c83e718d48e341f18c6645fa0f7c22905365b520f6c50f022907ae23d841883d308a40dd41e581e6051a0f1c0f308e9077e27f93d883bb0a649b641758cd20992071c0e306f6092a054c2b1028256f4a88817501523032080c10129c9074e1ba824a839f56c4157806305d656f4208841705ce0e8c12f41cd8b0213ba0e5c47b244d072615b8594835b187c1a39255296615342f8943c82df091c28780ef001e037421584bf08ce18640b781eb255a06b4026411f8d82047a0e2c657036d06e61cd809e817714fc05d41b78492195c15780632aa6544c56541afa10e18c48464025866600949b141ab805a22a20d3c01b29bd06968f091e90f021964017920d17920c841428bcf26d21a7a0d1cadd0dc502be35f8501248a533c26f832d0a6e02ba0d0c6bf0c32184c2cd83a4833f1afc0924191810a14ec35f838b0892567422585530b22136c83e8538830b22643e684f909e6108429b8d730bca154a0c1c47b04fa4e0c0478431085505f6031814a8017002c9cf4173801622520b4c00b0621059e00593e482c7002cbaa415b801657420a9c00b0b0d053600594a08297002c611414980164ad20a3c00b23dd003e005800e817b002c317404f889a02f4027413da90214f428f91f0809f522497585ed009d04de005946e826313fcb93884f09d651d2089c47b022504a63dc8442810b021404b4125801649d2091c1fb26c5047e29e8bfd01e6500a089c65504fa1d1c9c14101856218ec17883eb09d205d403840f980c205ac03e81250252510413040eb82aa54cc0ac40e7801618fc611816b25d603bc02f92db02aa15140ec40e38c7e1c3c388810128f6187ca8483b11591038623d93a881bf002cb5a40dd801605ac61180ef0a1e10ac97e81290792013206cc63d08ba0362055c51b0155036622482e90a822b2206bd3b3281d034628e83352d5248f40dd409989020a6404c40cda7c24ecc95940cb818205acbae40c1805e1464a15921d115611348f093bd0446110a05ec3ff277a0bb407540bb801618fc35f80f3299e0d1c36a87130bca50fc3a5862e81670ccc15140b184f60982057c5bb0b3502ae009816101cd028e83c86332071025e27793eb0716053422540858a7614d429584ff09d6130c210407f804e481a03ccae1088901be232846280d711349f740678042084c41787cf0fe630aca0396a8809b171403f81b8809714f407984dc80933c8c8d98481232d0106198832f203100e618486a8806f18cc6e74035805e00c602b826f003248c2006c26f28a1002e00586330019002e005830f006207c4b3a82370b8d0036005830f006200341c6838f21150036005830f006207c482c839122c1002e025803103e20c740d2862d001a002c01b8035009201043c6878f009a037c2108039148e1a240628e530a661cac09e4039806207c418e80350c5218b402481a5006e01043c6804b009a037c210937f1482155451289f707ba1bb4049830f001a002c31586a105a21a642d68a4509c2) (q (ReplayFast.packedGroup 6 0x51c751805704de18d48da811505ca0cac28791b31f26076c128830904bd0d2608980a284b3051c00a801b00323a746de8e7108b6096219fc1471d450cee0a38e908627035c8db41718d72018c08a876705820e7414481712e3a05642b084ca8623201490b430f9c8646cc22e816485a3525446f407380aa066c03942b5803600546f0425f907e211441191fd040e083417c42498c6a3a7a11dc05d00aa3a3a116c05f029508ae35c82c119aa5bda113c019003639ba04dc32f013507d6318913c809b013405141b5ab2622e4a79409b8a36026a04ed45b03690136026809d01e603c40fa8307045a006c17383591e8a3e640f083551f2907d6026809d01e203cc18381f5003600540f3cf451f123e4c6f0926f03be3e5a04ec09d0099076631c82ea828718e4b5d409d844e08ec00d809d1e423c8c7878ebd045603bc767832f0a36076204ec01b013a09240a191a91f2246ac07781e1202246bc19781e68287006c04e802f04be0cbc0df851b02860fbc3f887f32cee20b490295cd2299097e00d802f2c4e5a3c11581e12d1a07e4221922901ad092600d809d005e19d42408299079e589ca38882f1056223c42191df2c520924b118f90849300bc21c844d00360064a5682b501de39b204ec09d22ea58dcb1781e1045606fc168423b844e0c1c116c2e7005e016411682cd03c2092407781da845b00bc02c87b324ae0c4411b84810532088cada80a5abf20292113c2270036005412f822d1e2e3c8c75e8dcd01de116c767926f1e4d08b600d80150626000418782dd025e06fc07a822d0676078431c96bb047651ac937882f06ae470211dc23b1c850cee8d98e4524de116c8dd422d825e466411681e1105e0d5c8ce4313a3523e448ca8e4101de116c808926f23590c3e00d82dd065e591c41691fd040a0be216ec6332c4d097e78791752c6e58bc11581bf04be0b468bd95e70375097e8b480d91c61089e18381f585ce009c02c87bb105e07d416681e1044e18e4b5d82dc83eb009c02c87bb108e20bc33a966923be0b4412f96712299078e0178865283102768bb96372c5e12040fa404d809a02743198635090e3cca0d2c6c1113211f43e684f303c5027602694a9009a02740d2801b002a18d42438de8834b0694a54804c84e72aac26f41a5813a0164013804d04e60c1c3d7830f03b60cdc11481a484e70164013830703b6078418880270f5e478412f8abf04e50c460f796691c850b6e917886305a5048e3d791e10662048c221411f8a265c9a04ec307009a1b0404e8b37023d092602c80270f5e478416d824928d646da16dd01320320cc4ae6411f823e006400d833a823f0164013811f061e0c440ed4273a02a51ac8d941db8c663e4c13991b6823f016401387af23c2047c0ed8191045b4014a35919683b71ebc8f081db2cc651ac189411f80b24cb411681e104be18f408f425fa33259a48cb422d80b2009c3d791e10f6e1fa436082d1044e14f408f84df0c72139475287ef1f29089e8ce82db232d076e7a282732031027604e825f00990276183809d03b6006c7ba838d0fca1d7c19f8321065e0d220edc059004e089c11681e100b2009c3d791e103b60a443f29471236d076e7ba827322a50276183804d013a006c7c48f75071a234cb0c875e813b0c1c02c8027009a1b043d791e106da0d9404e834b282a144c29d81db0fca5b0495d434b804e1ebc8f0863d05a2009c1a5436d804e1ebc8f086c106ca003c04e811f166a18f4168822c86cb0194007434b8c7208b2176c6352369064631e8190859f18cc7c641db9fd2102c8a941d9a4de4cccbb48f268227080c10293f2809b0134173404f837e57f2026c2b302260b3c00a81d903b6013c026834b002a00646dd800106624dd2026c113059e07640ed804f00320134176435daed24702176c00f00c20bb2026c113059e07640ed801b003214640fc84d109ca01341ad91dd07d90d6e319901286b30cc400d8f931e8a079ea35923d052901360078061009a39b2027c0150036006400182b5009e39146dd81e71c85013e027833a856b0064000835900c20d6c0df851b065e2cbc0a18285251a5a0442d82b486b7000c80a901303cf08ac0f380c729fd0d667528e7b06ab12041e7404f8412003c996804f1d490cee9968e6c83b7044c00c81db03b107d614c838924c2562a0edd32d1d29076608982cf085a005400d81f506760d4c3f2838d0ebe0c84197833f03b607641a541db83c240620ecc00f25d60374a44806503b655242f681d91abe103c35e86372a450d4e319914c8677005400d80030676080c0fe852286933e540658f44867708248a78e2b1eea12041e780c11fd107d60fa833b06910d2e0f08e48869307848bd433f83c23e6219dc113059e005428c9135095e38c400d8f7d1ff20374170c2e122f10ce63198f9283eb044c16780151c6244d419c91770002120404c843d03ea222c42181b0867345dc28d85130522006c001800109023df47fc8b2125d606f4190925a8183003c027c04f018107e6459886311564784000844303f25062193c8432b190b3e08982cf265a0c9a19bc6331c850c9e00c83258c663a8a167c2cf05ca0b2a167c113064a0a44193801500360064000831928e220b48fe832d059e07b46f0432d88ba003ca568064864f46743f29168864b005400c83252281) (ReplayFast.packedGroup 6 0x4fc295853508820694210402586b60164216836f0c4e2cdc012807f03de006c0f38f7c86ef0ddc84f90db0c82021401e4025a2ee3e5480a801b00490dde1bb83798c66446a1bbc64106df0214176c63305d90db631991b880ff016403f436b807a436a1b4c631202d0d961c8957086c30c2402c83910d510d661c6811086af0e3c0884355a17e427cb2390dc86973f1c0398fd686930d4c85741438286446a19fd1750c6642fa026cefd009a3bba10fc2a5043e0d84a1d431980263cf2033c0671bbe00547ac40678036019a13cc2790836005400d8db28317442c3189106812f1afc29d863d012e03f4ace844b017a062c2a941fd80020cc40fe820525de110a189c32f03fa081497781ba861f03c400740ab81560c0216fd3eb09fe02142149435097e110428142d185a240ba16ed0290c62408a168c631204d0b063138b3685534634318918485134644318918880ff0cd403f41f38aee07ca143c6bb02e5095e1988fd084a33f2c87a90ef2c8642ca11bc2870c6a18cc81241f3a1f618c487941cbaae2479c9bb41c3874e0aa404f41a588e210920c5c5ef0d1e12720c4c633220d00961848024828718c431990a6815f03c405740e7868e039a09fc4ff09d5049620b82de8233018c144410d81e6069207fc4f329d103f631e837c81db03bca4440db8caa5bda063c63f2eb102ae1b587a48137195420c403b80ba00ea003c0730012001c86c80c72196026c86e825101da438406d83310002002403980ab0a3a028c8f290af0cba591416d87f3116223ec09f976d09aa4e3437b85a32c4a1c6442d970d038503b603980c705ca432a063c07321b2001c0048251018e43840f090dd01ae036eb0d90390026005c7048e8101ee01cc86e81eb08f652b486f842b08ca0d44bba90af04fa023a06bc0730802210c05191df215e19740fc9644818f000419893b103c6146445580d728562244084922f2c364e2c06340ab8a3a02aa068c1092855031e9d888ab065e078c43292190756035c44687f111ee093c9c686f706d215a497040ab800203fc97884d101fa4f3a052c48b27ad019e0098e04800f01cc86c800701ee42fcb0d80a303160624b6090cb21c259c4857400780e63d74128806720723f1c00390cb013643740528e0901b20bac87086270c620cc461990df2d5e42bc08c8eee814b01cc04d90dd004208bc10890af2ce243841989313105e20e49ba8e80813701cc0a1803d8c62437a003c0732072436412880071c1200f402c805d00aa07cc777408b88564b14045403d80e643641288067207200f487081e121ba1af40038e09005e3f1c7ae87bb0f7a1ecc41788471166495c8ef8655215e481404d8eef053251a42408223014a183204dc07321b2049432a80090232072c86f8e81021a4f8a01ec02f27620cc428c886511561ebc1d782fc800f00bc0398009045e1144aef90e103c2437411b82111dde42bc003805503063a02003c451045e00bc003944f106e1f2c23f8285007a031c580406780e643641288f5d065e026c86580671c124f6406c82eb09ca438431286392eda20a486e88b1052659148574067845e019c068863d21c1026e197802b025e01cc7ae809b0a3602ac77780db1c124c8c226842905a2139474095512ae6015c45880ed215d094603990be83e742bc0acc1cb1d01036e44691e90fe20e62039c63301b6006c00c8073009a05640f994a904ad07ce0ac8015003600640788e711bca076e23c85a682b305640f94117822e4f620acc01b03da3e7206dc0730c6646a406d802f004200ac8cb8e4311a6404a06dc04d0c66036c03991a904a2028c0ed815929523e4a0acc30905ba0c841978331202646dc0ac87e905821eda16ec30926c60b0602a833e83b703c47c9830901e6404c197914d2cc601549ba8ea282b314fca67815909ca573a076c65d2c89036e076863304a2028c06d87c881db01cc31991a90d820944026919701da00ac809853d01e64e8ca1480a3236630cc8db40ed8c66465c03991a90d82094407680f1285246dcbb080a281db18cc8cb807323521b0412880ed01e650a406d81da81db09443198f930612404c19780a301b65004076425180e618cc128917e84af051c73842518c6a121c8c34207911a07ec97641198cba226408a82c10ece106456e85050a1604640e8881304ae4e620a7c113101d01ce128804d060e0c3c32e8073065e053c90281f9911e22c4bb5414f8c6601341288307061e01cc8cb9671014646dc28e818903f2134400a84e527b2390a039c65d0012053c01782dd00360c2431990792026078c8db81e100e6390c1148635040e46d441c81eb1d4501ce319801b0cba18d48da841903d611a40398ea2839709f40e5414f8c66589c83c91970612053cb3891b7283221843f58635236a04540f584e524063a8a187c633061e005400d8019060e09448a69627065e028c1c691e505fa46cc42d886103c20c648f488b106250c3e319830704a201348a6830f2d82028a187d0792c4e01741c6830905f6218442e87bb108600bc01091df061e465a0f5c65503d50cee1979374840f2094430820705f609a4b834251809a4b4c319825100320c1c026834906750966319833e84a318cc1288307229a00bc007805106950946319804d04b20c1c128804c86971d74051425f84de4fca128d14d232e))) (q (ReplayFast.packedGroup 6 0xce04080328353438c1eb90e0810302047e390db005a028c0d2838d0c62437c27f82c127d610a47ae844d035211ec74041a9802e48d40e692b281ab2c4411040cb8022224a040c0f3001e0ae41b54033a1b242bc06a909f00663f1c8f280a28067035484f8293005e00cc216812f01023bbc16382c30902028c1c691df0f6231bc420884506420ca4191831d0faa23748fe80cb28f256bc17d80072c360c1420e40818526022c74080a3071a00ec8ef87b1002e211c42283211eba22c48fe80dd25d60bec86f85130da21342019c0d51c36427c704829301023f1c197851b042a0a3441880e1105e00cc74080570f75020670482930352020486d41a9852638242408eef035e06a474080110afd06a611681a51eba004c45240d5a15e06a486c409b8caa026c08a408b88f608b402f80d5080a022a0d4c36b044a2a9c08a865521c2139428c942b03d6436c45591e90352382404dc09b0456108cb1994e6844b438c1c782a7068a438431f86b705be3bbc1128005005a3f1c30f828501465d3c12a8847108a22c415442df8902016c14b935707b6499442085132bd1089635b94370c7e438c1c7842d056e0b7c7e3851b080203849d488431d02198402b822504aa3d74142850f013e0c5437442dfa1c60e3c30f828501465d3c0d2816f04aa22940348f5d108a040c8fe8548854f438c1c78e0900460d2c15390e105be3bbc14b835707b61f6400985130a3606f4b0d82f51f8d0b7e7048023085a0b7a153c0230a320a9a1a5ce09004610b42408eef0696438416fc0e31f8e146c153c0e11d02015c16f90da81c71adc30f8347018e0a9c071434ba1c60d161c785192e9e51da196c0131ed10c4e2738d66839b144c0e642df8022077a16ec8af2725033628c80cc83fb0e440fe42d380ae39f2160c6bb166d0aa692e9392851b0a4c8ed424180460902144c3932dc1077624081dc850f12042b14251890256ba03bd0df00ee4f8211ac01707b1089600b80cc83fb163491a41f589020164a1941e789020a6404041df8046114495941b984de4fd20dac50f1805048e0fe812283134c5cbb241718e7e1f1c0ca40ab8156028a0abc325046a0b9a09ad1570c6642c208bc7bb105e218416940ab815642fc18380ab88ba055c0128171022e02ac969842901b213940c490e121b6482400390e2815703640b8845d02ae10a427281350156438490490e28157055c0b8845d0852139409a90e102ae05c408b82eb0c72117421484e5026a189c312802504123bbc86d83ad0c62001c1a580ab21bd0596039836c822f05c40ab811701b211740b28429031243848578c3321b90626272813580e618cc8db92092371045e06c817102ae117401282eb08524c9431286270c72139409a8073031222cc26884d30a26160422295270c2617bc3ab874f078a0e7c20881b50a2252b4196889b022d06d62de881283131efc0c4413584120b0c2ce831d036a0e442c69209026a31c20dad155238a1f94795417182e20bc484f417185e20de2055c1150ece05c4055856129e606d41124191a1ba058c7774189a15e477c86e4157804a04fe8d4863321b104f68bf8633218103fe8508633224902c61ce82b1037101e632c82b10282027c1cd80b08097446c319909e804b01e4079838301fe012c00780790a7a009405b846109e62cca025c07901e614f40ab85510a12510c02540ff80f20b0409e4085a1c2436c85f93131c1101e601280790c7a14ec22493a30df6049c35f81912c7e15e4042855303ce1cc203cc079217e03fc03c8073027e0b8207fc079004a03fc2038189213501e603c91b70c6643820ddc32f0056593a03cc079027e00f601e82ed21b5062e75886351d0900f6319803c80f303fc0c5807920260b7c1b44079804a19741988063005601cc05193751d0252a402a807904f2072a0c5c0ff004a19745e18487028501e6012845d001e4f6427c84f309b201e20a2d6cf028a112a07fc0ff031506be1c680a2834b017405140ff804a4e8c29a852b02ee03fc5f98420831706ec0d281af03be04fc0c582a905123fe414993db1056210c0fa863120ce521c8c541f5a0d2521c8c941df835e0b7c17041bb835e44e40dd813f03e906ee89c82df03e906be1be81a5069e077c1438351063a04fc1a2828d035e0b741c693f12d82216c18991e129fa06ec65c864904a10d461be81df05be01cc168d0f70c6243ba143d15d05a204fc14342d1a2ba0b7c14341df86fa077c1a8813f070a0dbc1684351a9520b7c1c283771f763d3c1a8902e870b30cc05141df870a01fc09fc02503be04fc0424385890e01fa1bec1a506fa050a1c1c02508ba4f6499284f909e611c457080ff08890df601281df010a121c09fc13f27de10fc22093eb09de11dc23d859b0bce02521bbd1e5212618c4844436fa3ca590c84b4345a39e18c48e842878c62458a0d2c0a30c8206943208085068a07cc14382e0868b1904042807e850f0174320838d0666499414282eb069907be3ba83a083cf103c3cc417f86ea05fa0d2c085046d025e4528861050a0d1203fd1510c624532012c02505ce3bba012c02500fe025c870407f804a436c1bb803d0dda13340ef8287027e382486e80f32c2e40e47e3801300fd009604b830b004a0a1c176402586ee009429e80f32e4e0bb2012c025014504fe04284ff2e4e) (q (ReplayFast.packedGroup 6 0x6ce1848548809b013486840db8cea0132065c3730496221c18f82ef01b501a619a851d00d24e3a038c3932b0501a6b258aee809b007c026802500d2433c012848704e9013602680ab03c9013685f807103660794034801f041e072c0268e09213e032c1528e80841f1974320814906d503a632080e905de50320f3c1b303ca01a400f81591dde382484f90af0396436c117820e836742fc00f806903ca06cc32e8bc300c6382484f81cb0042436c00381470066045cb3890e0836706cc0388e0500ce40d4855909b0042128c1084071a15e06cc00f80a3071a01c20eacbe500fd06ce0f2815900d1066e5f282e082b32f941b54069803e01a4096c025219501a60f280ab217e01a486c812d21c6028c7778e09021a041c7ae412da1b2028c034801f025a59d40d98071014659d418e81e52e9e167400f86410336075460b8eb900260562083c0590722163400e95a70f761edc4598861100e041c9c941b39c06376410a8dc2825b385409690411df242ec00e835880d342fc86c806900c606cc32b938308f609f4827808f07a219c20d9c1e521c601a405182251c123d74740909f004207f2034c31d21c6079400f859d2e9e028c1c88069028e03d40cd8071839601c20cdc0a3072219040d6814519c21dd487040699eba09e4051839100d201c68578e0903ce427a034d0af1d02066c0348bc5050a06cc274841700e1041e0838194844b19040e742158b1a5ae414b8847108a01a445891fd09a6041e083854883cf0a4c010844e83cb007c86541cd865e095a065c0210532014c145937701960cc47e3847f296643820e5d0cb1eba02ac0098e0882b3432c85790bf1dde438c0558357003a3822096c32d1c29013e0838194803f007c86e4033860a028a00fc0050066007c02794a91eba005c040ce8100c20202086c2a504f1035e18c8dec810311e423d827d27064af4047404f803e0014019804f0d7e020485f82251dde028c06b80f31f8e0f3c84f863f2735035e22f8f5d002e4cb47404081800a1334019808125a6585c00b8158810302bc70480131eb9013e00f80050066013c87190bf21c208949408fc701e6003c0308e81002e00447ae81cd1c11013e11a90e2803f001412d8033003e028c85f90db009e3bbc04095f103ea20bc2288e09293604341aa8fc6809f028c32e9269213e00bc02780551d02079419d8fc6809f1974934909f00c6072c0f38fc6803f001405186c121c242fc00f82251dde00a402781f500b20c8c7e3844d0f6e144c07987e927d25c9c26f94b90b26437c2728f5d0b3e057cadb401f8066001405190e10d821974266842d042a3f1c290833325a6585c9f680d700aa3a043218fc70cba0abc99790db025a007c70440d7805a018c0e5968b26e2035c84f421580c6079a040c2150176020212dc00504b642fc871825d1dde00a405195f103ea2184226854927de52e439c425d800a00cc03181e71f8e00b405190bf0cae49a484f832f03964dd4182425b800a42fc87190e10eea08d4777802901460e44af881f510c2244c22685490e7a4fbc36690de846b438485f80330cae018c11a8fc7005a0a9c29083812c7a4cbc47d82db213d08d60198063000a079e079800e824b0e4415340e18c7e071206bc47f037a4e82002d0dd000a42fa060c26511f1001606090d900660494002865d01c200b4870833310ca0bf41c0869121be4e24112970901ae427a002c033024a197481c8fc72c360014070d27d213e01de00390da800b438428c800501c23a0400b8055046a01da002c001000a008c1a28e0903a600bc84f41d38cba4cbc157839d2a360462092d0d9024a00cc28d865721c6028cba78d9f29e2074c197822524d2427a092d0d90066079c0928029005e3f1c77795c1213d049601980a321c6195c0048fc72c3603bc0fe8e81295a519c23d827d024a54ac33741e781465d3c0e9d0e307225b8487040ed86660a52060d0d903a603040768033044a562c448922f03ce526c1aa8eee83cf0894ba794f082d7004474040c181da05ac0e98fc70066526c0f3932d0146003c0288081044a427c7778e81053203047ae801706525abc3d7851306421f54ae9815c82d7074c7e38225085a0b1c019800f01465d3c2ce834b02d6438c1c88cd104b631cc84f82991ddd05ae1a3861f01d6330412e825b02d650dc668831b05e632721a5c0a3044a438c1c88cd104b6187c0f342a588f652b413e946724e251f20f3d09f1c123bbc0f390da83a74b4c01941a38c7e0d1c30f80c7054a074c075418d8d6e1c840d140ed806603b486c90e1031a4b4c112418da9e257f4486818d014508962408eee81db00cc07690d91f8e003c028806300c20d141a590a91dee3a2c112801701823d9a1a5c5191dde1f0c84f40ed806643647e3971100a2018c030834501da14641128e8b002e3d9c06e81f281db0d14000842d1dde3a042408011002e48947048f5d09ca03740b592f701d90d16870851906450ca619182d385a63bba191c28d1ddd0c1602a8e8085bf16341c896e085a7014c74042c3820a4e4a153c52103dd0776b55862103b90a36014848126e109de02e82d2806700cc86e41798a6e1082076c17901da357c975422ba1d218c4872422584ee384a019d0bf006642ba10ac029005a3b120e6c0f30a0205ac97e928525590206014802f1dd1) (ReplayFast.packedGroup 6 0x570440488b1242a135428c94671d5102e61b680ad81122f7c00682a7000a03dc85e90d701465bcc04883912afa038486a40898172022415580ad0113022405c80c70b56028ca94832122aa367c28c851b1fd2567c8a940c7811254a415d80b9001a028c02e859d063a031c1b3858f0726038c07b80ef2c5e146c0d58cd9003200542a78e95039238c2071c0f52d2e05448bd851919b1031ea9483210cea024c104838d05fa2174421890f018e16346cf9319290e1d0428c851704d60b5a063d52906420e3417e885b23d24a3443088b1018e01740eb901b011603bcacf825c818f54a4190851b005a0f1caa881bd09ca020c214847f086d022605c808905560224056c1350172003405196d70b3a0c7410b839300ba02b4bb284e5101222c4214842b032e4e3c06396f12afa4c5c099919d1c762d8c31f8047291d031e10a8524811302e41a9813501720034051831d0112031c077858d22ee3fe428d94f10802111c421867d290d031e00680f5072616347be8239042a3a5431a91790116038a044c00d015a5d9427288b108524e3c28d808901de0d6a044d76511624e3c28d85190a261634006805d072620240cb81bd0b3a002407a80892d1a5a5cb3280c681135d94458938f0a3201742c68393101206540cc80ad0612085409c80fb27e618fc5b1826904ea3aa40218088826b0db405cd0cb062e54a419090e3014602e485582592dea367a05cc58d2a520c8400680b901de0c6205cd52906420034b4b8256816b006400d8e72815b5a8cbb2407d8032006c734400d801a0acc86c800d826a06b4006859d03de0894055831d060e028c0a3823b06a60704bb288b12726155c1c8858d101206542d78199032e17640c98513178253043208093001e04acac680b9015a03a4ade82ff121e2bac66d82c903725b8c25a92f8801b4b4c0f78135035a167407b809304120c740a3813b0cea0aeca9480a3064208ec00691350b1a0e4417e8d9f2c0631c443083e3054220244588857032a4e4c45d85af0aae18d4278400d814608ec2c693152a520c8415d8675063a03dc1c98c71001a0e4c11d858d063a45a474a80b5003209bc00781ab0482313c7fc8d6900f900361c9858d01260824bb29603253a003440488b107c609b4135819527260a7c2d78810827704d40d6814703de04ec051823b0b1a45047478019035618d47f4816f22a104ee73f80a302760adc05ac3930b1a45a474a80190422003c0d588471ff222c430f8347271e02d4a1842b78726163411cd16922f65b848bb413b8726163473f9765101222c40cb938f272606f4289823905ea16341c98197056e146c09d800d1d350ade73d82e3037108e6bb288b1271e0e4c2c68809032a06640cb81bd04723a6c19382108473144c28d851920323aa40ae8321001907be1b681ac83af0e3417e885d10860e341088eaa835b07bc2ce974f25a605fe18e90af2982028c87182390636049c15b81ad03ae305c0558641217e3f1c0e080fd026605fc5b1431ba1c619040a28ce121c21dd486e41efa5a6438c0f783172a52567c190974f01460c6412c90ac8633432c85f92d11f8d0c5e00290ca83df438c18e81ef215642e485690330a320014aff8d9e83df438c11c859d2e9e07bca9480a30642095e12b90ca83df001485e90d121aa1dd4a3b81ef19c2144c5dd879506820572182c005219907be33a800521ae43547e2931f03dd0bbe1bd8371043504d69698134854f0014026427fa32e45d41539012826b09fc7c88135298209fc8d5914b01b609fc0a380a3236245cc7508393052b0c240dcc05703710a4e31a91c284ff09fc09a80ab0146167414a81ad05263df47ba81a52eca378498b8f4485270c1c1a9831d014619041494295863a167409a80a304fe53043208145052a3df4163cf751f323e547cd838d26f50a5605182950b560d8c0a386332316085474b42b5a2ee45ec8be87750726338214ac6412982051418e80a30526453c8a9937d22a90a4e18481a527e609bc14981471d550a4e1c6858d02710a2e7cd8de11e8a39b41c7805704de2222144c6332d4e4f9a13fc135298208d606d90dc83834e3c6cf88ad0642210cb669518833b06ccb009214826b04d40ce82ab2159067609a90cb046a028c04882cf042a18cc0a38e9c8273006c04983092eca365c0d98c91101222c43dd885d2ada0c5c1e58195032e13544878cdf033a04e43a08915102e070211ac135219618cc8d34135826a452c13f8135826a028c11a835304b3001485d90ab2a52567c1908da31f8108d609a823501460db419c858d042a096212dc1471d2908d605182b7000a5d3c15d95292b3e0c8411a413584b604d412d827f85660014ba78f5f2a520c8481d90ed0726430494f814710c22214741425b84b60d4c12d8005206642e485d95290a320c846cf90aa84b7096c144952901460c84183838d05fa09fc430425d856a09041c682fd10c21eec011825d1c910a26051828b06c645ec8bb828922f90a2ebb2827f91620c2c28c938f06d909d60d280a3056a090412e8e4900461d7212ec5192eca22c43dd938f0046392a120c36322f60904718425b800a54a4190825a846b438c7ae8fc7072608d40168e09246a1654740425b8146095e85f90e321c214646cf424b8f76537c0118df2846b146c229421584de09fa108c05726e5)))) (q (q (ReplayFast.packedGroup 6 0x1643db87f10a3606ac083828d030e0bcc722810b1f29041e01483cc81bf028c00e95f110c20bec8ff80df0cba05242d040df8c7e57c443082fb06123d1402c851b2db20a347d540d580c207da04dc4e51805025e1c7805b06ae22943db80df050a47f431d80d4803b025c8658097217e02ac04b8eef012e007404d90db0c6206d486f409b8146009404b90d901363d7470481cb020d0076178809b02b203dc012809705a643647778e09023a028c00e96912b4e1eec3db8fc72c3604c204dc0970136438a0acc0ab04f2009404b809b21b2438c7778f5d1c12041c0514151a5ca1b0a099c80723fa04ca0a2c58d0722067209dc84710c20bec100825282731eec91888612ec5025e04b82ca825701643d988050b1a033c095922a826b15ec23340cf80b20b7204bc30705ce033c04d836d071e016c09a8015003a0a6c04b413581560cda067c0cf05cd04ce9078100826322cc430880702030e442c6938f02020bf2092c51d2c7902be00e80ae82030c0c0cb40af80a602ba067c02505660d4c0558641004a026c19b801d0c6a18cc8dc91b5054a20ec75191b7020203248d981450eea04947c982470b3a028c067858d15f104960fe80a28137049404d819b21790496092809b042d04965f282e10137026c865809b059502be06486868137026c0578be504c502be5f282e8813702bc178809b0c82059c1b5864102ce0bb204dc09b21ba016c1268297024a0c840d79264824b190410f9518815f02bc09281d52159049610790ca823b05ac70440fb81b63d8a057c0af03aa0aaa057c0af059502ee02c80a2815f1974320814905d9027e3b3972c80fb0ac410e811d294e19740a08ad30162027c07c8261062a49e2018c0b9154e02ec05c800502d2007c018800500fa3a5423d93eb05b100c605c800502d202e431f80050d7e02bc9f680f300fa007cb688ff9005a00c41c99062815f02bc05dc07d017218fc0e29134815f03ec00280b9017601f400f80a31ff245f401683930062096a03ec07d0172001431f819e80fb02e431f81c5000a02bc0518133072204c405c863f01e603c4092831d1fd201f423c847b0b4e4fac0bd94d11ef22d3c71581611ee901f607880f31fd201f411d94df10c206cc7ba4133826202e431f81c522a904c60578125000a069405180f12eca04c498b94df034e046423c85a71bc104c6bb2838d034a03cc07884cd2c42006c18481b90496076c73d40fb81f602e2057c0af0172001431f86bf161a0612057c125017202bc31f81c506a502be00280b9024a04c41b6838f025e051c057828b06120bec0dc91fd051236ea098c1250172001405d835a824b02e400f80fb8c7e001435f813681c3194c09b869708261a6206fc01f21a102e600280b901be121c17640b9867e001405c80a301e6009406f80e117be5c241c080fa8233006400d8e6c81c3038408ac49305d90386079802501c20e3407dc633236e46e413f91b281c345048aa9153229e04947f440df800a00940f280cb89260daa05cc0050172124c01e40b9800a04c4002802505da0792044c01f0c76002a006c2c11ee9001600680050112026e5f282ec811300340ac800480f7006400a8dba800b003400280b900f602240e980f503da026a044c089013502e600280b900f5031e0f682e0817300345ef801f0172074c07a81ed05d902e65ef801f05da02260f682af0cba4cbc1ce811905de018c0db86272a261d9cb8e86e50196086a03dd2d3000b01ec04480050172003431d96bb057902e6006863b2d7608aa044c07b001a0014044863b2d760b82044c07b001a0014044863b2d76026e0e390ca8113003431d96bb00fe003431d96bb05da00340f0863b2d7654a419080a3071a0bf49798088800b031c04d8353000a42b204dc31705960c5c00680a30c660174bb280df1c860bb40f5809a80f701ec07080b90c7600340b382bc80f7038405c807a81d31af4071c63b026d01ee03d822a81c302e418281f101720384121830481c302e418282bd028e3a84137800d03da3e4410c80a2817302e407082e100f70aec98a952900f60032070c0b9018f0c1c00290bc80f71ae415f876701c60eec9ac86e50d5a01ea05cc00d014602e48659141071a18d48cd8115028e143c74d82951f1102e600680b901c218ec063800d2a520bb4071c6b9057e1d9c1dd830081c302e41a980b901460694bb280df0c6600340a38e4301360bb206fc01500461eea05cc00d000a42bc31d80b9018f1af409b40b9aa520c8431d80a3071a0bf442d88f301be022687090db21be14649c640718a324a4a006c13f011219040e78071015a003404494c10c82029405c9255024e03f421080f508d62fca05cc2f10c8205142ce80a3063a16340638391017255f48a98e49034a062205cc0e9059a16341c88ce1017203dc3ba968c818f0ad489a40b98b1a0b1c0d9839110ba336c67088430cf21dd4a43915280e3022403880fd0c82029409384211a5e5d3c0bf4071815a003404482f12982438486e90af03ce03dcb0d80a32e9e01c2056c36d21c5022605682cb0112028c05c836722fa03845ef823907025c2205cc0a301720e442c680ad0112003406380e3025e146cabe80f5271e367c459832110c64e748ff863f06ba487a071cbdf001a5a3c16f80e12d19031e1c8858d055e03dc0d980f510c2) (q (ReplayFast.packedGroup 6 0x7c31d800b03c2226432c935f085a035415880b129ca01e402394b504c20fd45e38bcb0cce1264288842a81133a0400b8f5c80fb437cb308f5c80cf0074000801f085a0034033807d08f652b42498653085613ccb9486ad08cd01f60008067003a007c03e800d02d20224079863b01460b4c08e80652cea21641878861280a03aa044c63b015101f6033800d003a000400f80a302d201f4b3a809680fb18ec158834c80cf003400e80010111003600090d900ce003404f807d0002007406f80a32cea04bc0018e0921c642bc009961b0142068c87040a180521464011923b25121efc050948681bf027c033807d000200748718fc7215e0e3c9a980a2813f0074000801f26be08ac00e8001003e4d7c033802903c211ecaeb81f2812f43847e3835f01d900360068067003a00a4000842d054a025c871400d8002436400e8001003e019c03e800d005242bc02d80cc80fb007400080d5003d019e03380010239019e00e8029000210b403390e31d023824029848310c201f404bc097215d01f600e8001003e539405183212d0d019e00e80290002007c86c8e8100a60334006c1e121c1000617383070002019c00d80370671000604f807d00ce0064000826701aa0432000c09f001a01f4033801b0032007419280d5000218cc8dc8f93229a039c1c780a326a6404a000c01d00ce0064192863b0036000423d813702a2037a04fc07d00ce003400e809f113211ec0748633040a080c8dc94592299027e04f8019020e18fc9908100821b18cc102820322ae51648e4409f80320c9400d800108f610ac06f850f05d901f6033801d013e01f49af847b154e07cc00095d70579037e7cc95d71f2101f604f807d00ce0074a5681eb089a18d4319820300fe07fc8e6409f80ce006c00c8633020207b4738407d801a01f403080d5113211ec06f407d80ce006432e8119013e0402023caa70cba18ecb7782b1011a02c403e823f04c252d493c827b178e5d5c3338047084d041e319820504063a44a2c8eb4820318cc0c540f98c760504a4881c30ca60ac40fb827b01f20efc130406b8a36146480c4067860e0b9c033811500ce0074051863305da01ac8d940e980c2037a033c06705cd037e13e8657295619ba053d15302a6454204ecf9902a63e5a033c01d005202ec42c87bd0c66019c05197652299019e319865723520bb40119437236d008e44888b301bd0036006802300ce0dfc0da81008047028c00682ad0202003400e809d2bca2244216806b1c62029c9f7844d01d245ec0d0917508ce008c30a84d681d3133401494eb087658c408f40a7a6be45da04ec01d0202041c006805d014e38c48b98241013a18fc35b813722ed029e9af917700520b14088402380463a5204ec02900ba1ebc3ea95e511221eec471884709020a5c07496b903620944143944f0d02029c04e8868820f00342cb800d1e1e003400e8101226a041c21682b903ee552c02c806b1c62513c8c2410780b210b48b98e31020e552c32d935f02b60902083c059289e45d2080c00d05b1008e2288100801b028c006802302260054715400d801a0a8c0068023003a041c783810b80ba1d72006c023003a028c086812b021600a4243915506c20032095c01d0046028c086810b014657c443080290262452c8aa839106c25a442a48f752c520bfc095413180b238ac9af914f0902513c8a6410d803a028c01195f105ee01641c6813a821757c4bb2406b80d603a2080c233015d03a601481f481bf57149d9942a806f0b04176402380460a9403d40238146042c01b801d01be03a40808dcd00460e443db91fd05fa0c84a728f24820303a421682e9020200b4011816f1b7d0406123844d0cea10b4a198633009103a61c880f700522164af287b710c222cc40382fd23fe0c84a7280e92376040416091aa82035a44b478101202903a601481f5089a091c17640df81be3cac06f803703da0ba206fc037003a037c074810d061e0ae4149410dabca22440148293048e11348df91b10cb6056cae291c481d300a40fa844d048e0a4a06fc0372952007401b80df0cba027c31a80e8813f091c2879437013d03a601491bb235a03a406691c081bf0074af28891005200dc0fa844d2972526c31a844d048e470414391ac806f043419c80df003a00dc05d82e682170a941474037821600dc3db91fd03660a8a085c02906c2028a06fc36d021a037c17341078046373201bc023006d037e00e802901be18ec0fb94e500a20c8442c88a310c24eec93d8f9681bf028c08380df003a016409881490c4e042c07981610a2609cc9f485e718ae167c207829d0301042e7cf8de302163e720a4c65d029104c600e95f110c2016406f842d061218cc17d838100921834226813127de0bb2098c2bf0579041e051801d005201643db87f102b218fc0b5813101da041a0b5d5f110c25794448842d061218cc17d83810092529422682ed27de0afa0a4c635293a05247d04161851a3e520acc0df0cba18d4a4e81492359041e7a48dd502163d2a06fc01d01be028c0838381099a0afc1764107abe22184af2889100b20bec17e91ff06120c84083863f02620a1c28c8fa303be379a098cfa71f5637ac085c481289d041e097865d01d649f493d95cb050e3eb2075c22101d60dd40c086130ae24bd206fc01d01be028c31990130052) (ReplayFast.packedGroup 6 0x3c5a003c01129520044039800d000e018c03b800e800f00d40088033014602ac039800d1c1242bc86d8021000e051c03d976105ca4382019c033002201cc0f68074806700cc01ac0c70021008e01780228067004403980330a1e091c00f87670cb2056cb96403380660044039801f006a05f40f08064806b004403980a3006a4364017807f03e621949f84035802201cc03e4033802200b6039800c802300442808025006a00b4019822d26aa00fca408473085215b4233403f8a0203c401294b929024aac23992ae806f06948574033805a004428080f1004a025ca408471085204d4956402d8022140421480f1006a051c04b92ad00862cdc35f806f0066028c160802d158217b401b402d8022140421480f1006a051c04b92ad00862cdc35f806f0066028c16084f5005a179c01bc0c3050a01fc1708d2d03e500d60088037001900ce00880f100664b4c0064033806e004200ac02f00565bea008c087002200cc01a82b3048e1134028801501ba0c1c165863320260cbc28d9323040e4cca00ac051059a091c97284bf089a143c02f801508ce02143348661060e18cc809804900c606ea00ac03f00c60054017806b278e2244447922f0cae023c02095f4811f3fe471881e922f5017e02882cd048e11340be86330093019c8cb8e4300923c8c1148439245251a201fc08f007e0054601807b012608a402f95df05323ca2049cdcd03ba392200ac24d2dce005201fc03f233d023e71891691e1e45ec114851901310146166845b00a218cc8dc91751c86404c114832f282220b441d88f7024a46da028c0ef02fa052c050806700a201ec05187b70c6646e40999174802300cc15980350066021c3198911237245d48db83310022404c28e808e802345d448891b7066200448cb8519011d00460be8f23048e113431c82eb0142390c75182290021021e176803280cf009c0108dcc80bf08a45e480e5105e223ca078f2901923aa201fd17d238a024c72540159c7646748b48021045200541988443105e20b43e787bb23fa00fc028941902be593c17f8086806b00d41a9809e806b027c054803500be025c183836d05da18cc8d98ea32c8609bca289013066205bc05291b680bf06d417640358152027c329805f006a056c1b683070c663a8c8db826f0a5d00d6054805f013e025c033829305c204040e3838f0069017e3298097295a300c23d81b50a0e5ca403386ad08ce051c08d805e8153027c05481b502ad02a6176809e814b049c31e80fd014a1082049c2292bbd01a611d80a280cf4e8c0b98177076a1b0a019c00d013e05f403180330cae019c18290cd1f92439401790c1065e57d4318888f21d2091c0a9844d29d643aa033c09f001a05f40198657001a018c86590bf1f8e00bc0334033a1c6003404f817d0126028c0468033107606447e3806921c1014e1c88758806702ac0518053217e3f1c03d803306c9027e87180af06d6027c85780b1060a43340a980a921d502c6123844d2e9e432c90f8fc6813f438c057800d06d6091c9728097097e143c22d94350842028cba7859d063a049c9438209069e091461c8cb7039a027a057c00d041203bc116859d06d6143c123816f286a116404b92ad08422b840b6812703a2150c0ae8d3b0be9019e19780668153091c2268fc921820e3c00e402d8a3e520200ec02d0039022608c808880230044057407b80f60472046c02521b10216309818c80bf017caf54079800a03fa038c0b50505013600f804c80b70714000403180620002014c0b9000100160028000801b3bbc01490d90002427c03890cb001a08d41b5800d08b6437470490db068620bc0da8078801b0dac195800d0cb60dac0ad863905d6438c042882f054a0232006c63906d6059c02d80270052438c857829101465d3cb4d8393094a113c4238845101222c48fe8195272604142728f5d2c36003485f40a181de4cb204fc4a31c09025e23b850d0855014e32b8052811b22c403c958f0a264e3c051407180524364000909f011a0dac85f809721c20cc435c801f0cb2436c9d8885b115648641c080c100e1025e00f865902b5023685f836b011a438c87085190662023e6cf80a2811b054c00f407d83c2007a011c2db0045016e02d90ae80f33a0408e960680cf07e4afa405380c211ec9c1827d0856023c33885c107861dc2014c12d0002007c0b490bf00ce196c014909f21c20dac19882b905824dd4740808900a6045a033c001217e019c84f8079090e52a485790e106625bf4900807c80f306a485740678d7e053400f40479f9200947e2400b81b63f32000c001217e002c0008eee803b148496c9422801b0e340ca920b05f5002e000800b003a032c00f400b80160074000800d215e438c86c90db0c620e3c02d801f21be054c87080a101450036000800b001a0074014801f01aa0234b7780a305a608f402380f92c0a025a023c01f2e9e5394190865b0562011c19e827b04c20e04b0181bf1f8d011e00f82b10c76539407080e30cb6035401494b50d860fa4130866725ca025a005c067003a000400f863b26be19640f0800b00ca0504a4881c30ed6011c140847b0ce1019686c90df21b643847e3964d27660b52023c067008e0074000801f03c218ec00580290176028c03280790296025e86c90e10112033203cd0af071a025a023c01d0002))) (q (ReplayFast.packedGroup 6 0x3e8fa800080170934000400380d6436a000c349007218cc00183490002001c19f80a3004e01540118ea280070d24000800700560064005833f0006028c00881d9008218cc2c68391242600bc31a8f23006a0272005c003067e00440518349000202ac0078041028a00bc01a800b1cb900661a481650001000e1a4800100e6006c00c80070006008c73b4003867e028c00883910c6a163400c801b000608142a4886110ba202448781708023005409e83490002001c0228011002a089c01cc02b0019004600a80450692000400380a30412436403b91b100723a841c880550d5200ac008404580160d22021c22f025100f6101820527e900960148278802b005401e400f9f2618cc07d40018002012c002802500ce0124026400180960004031830f00090026004800e807f0024296403780120eca019c00902a900c6004815c8057002496940298012051a011c0610305005eb60833e8027005402f400ba65a0026005804b00121334002400b80160024266812f00a5002619f8017002a0024011801701e2004c0144009801218cc31a801701e200547d240299eca18c4b0f4023802e008c0148031009500a6014802500a100a6078802500da0132011c0230062005c078802500123e22011c045002d0076089810a802f005c0038078802f5b24005401380260c3400a90de802703dc012801500160cbc015812f05f2007442d8003002e004c94691e10046084c11180291c0e36d470980d3010d00a60058075006607ca011c02502d2013200ec0a30016598c01b8055010100261598023003a005400d80290146002c3198309003603dc004966300aa060c0c540298146002c00a96c100fd007601f80150612009407b800b0092016c0008029003a18fc35f84ed014602f417d88610fd6010c12484791806169c2728635021e38fa021c30904be5b9a01fc0150062013a011c2b3002a0b62005c023001603cc86c8023001603cc1594039a2e60c247c84023808e0cfc01180ab001603bc01c81a50146009c0068e091eba08d401080132cd6010a01cc03f0692008c00580ef0012028c02a803903063a8a01cc0ef0c6600e201fc349004602ac00580ef004e00e600681630469009e051863300e6390c7c991b900420e4401c4023808e017485f805d001600fc013801f0cb6028c077800900463d74870891103c2437c6cb90e280bb00fc01380a3001603bc004818301de01cc017836d0c6601a201fc03f226a00fc01390af00e600bc051962922aa0484184858d03fa484404d8e8e807f009c01f8047808e012a01fc00b01e60cfc051805d071a019400f807d007e0784870802f10ca4862021c33f2ec2438201fc02f2246484c01f83130f6e438c870804321bd00fe01f810302120c440ca403f85f6218401f90e280fb028cb0d8065829e0cfa013c08300fa40dc19f800b01de0194865838d00ba0c2401c825f0022009c0458e9a8107011c887407da06e011c00580ef01e60024865804b22d245047c48073061202448cf854907222184404921503063a6a034cf9322ea07f475140438d6e010a023c00b01e60012005c07d00163f5c02380048017001c034835b001501f6034835b003d01a6034806d1fae001c07a8047899a009400a96f9008d01b60148169000901a60348031046101a60348153046d01a67fc901900d23f1c31a9017002a4042034c3310a3209940f1882f11f2483437b81fb0c923f2a029c00701e9014600a8050808b0054027402d80e600b400390cb1eba42fc11a90e12746017c198851321be125c86d401d954e00a200ac33f27d6005404484ff004a2c3421480f3089a15b425f80a3003a012c0188041a32e18cc865401d8a26009400e885b23d247849e39005232e51ac865401d87221aec2a482fd05fe01040428178802b13fc35d842b09de16e42c080890e665c9c03680f327de113403e82b9058200942cd85e7008a0054034804a802b028c39986c5067e04840298845003a5a6c0d28255050a031400a800d00723af200ed1411fd20074053406981060002022d727011213fc35d84ef0b0203cc03e82c1004a01340518045180601a43998119067e0484b6e9571005e4012022d72701460094160804d09de022439984ff085616e42cd85e70b0201b49f7807d0572300c034804b000200c40148095017e13b431f8045011e523c8a0408fa2663dec10a8e9280fb01f4044873305721aec27f93ef0856023cb95407d9222022439982b90d7613fc1608657085601f404795890dd2566c336408f8cae1dbc0ba4089890e02b2043c02f20de02cc06b40858b7a170c374407d8982195ca55407b800e012a03bd11900e6436201cc01b00710046017801080df001c044406797be000202fc16700b318dc09f805900be019c19f806f06160c240f1406fa1b6016419f8077027e017c28c8067276201ac03788ab09aa063c05140778c6e4382037c02f2762216c45587af01a25062035d3b110b64862033c059000e0ce47ae4065859e3d6a02fc05f0c720b2a02fc6392195016e88986332139016631d804a80a3444c3189114809301241bc863f00b5013e31a911e809318cc014911a80870e442c6920f055100fe2c68003101222c41618194806b0e442c680cf00b21edc3548807009d00ce0599613049d009e01780211c75004601380670156) (q (ReplayFast.packedGroup 4 0x26008802f008202ac004400b834a0002003c007002200bc02080d90013004400186330042390a003c00100060cfc00e80a2800b00440398003802a0004008833f0012000c02080a32e9e0e34002957b21b100160008011067e0e3400280090082001c0068f3d005209c473c4005800a0034014806f0021001600a800100120034014800500220cfc051838d04ee010401780070f6e00ec40391fd050a000cba7800b001e065c19081bd006e00c401980c311fe2c5a001c011000e01340f08002800b000400880a304ee01040178007009a001419f8003048a09e43db803b23fa0784005c001002a002c008833f01460e34ba7859d063a003c1058c3880130044003800d0006002407e80ab002652cc2a380b7007d004e000800d0022028c00380ab004a005c7e34003803200040018041001a00a400280db0026429474390f900e243bc02b801b0156383a00dc33f0042010a009c01500060104006800500b20bac122802500960054000800b00060104006801b0052028c009974f0b3a4e8c2898277067e438c0469675063a367c915820d1871006e00a80030036001c06d82d100b204dc01686c2803700140a14003803e0cfc00880150002001c86c90e11eba1464198930121be004c871838f00050066002807a8023012c002c0150009) (ReplayFast.packedGroup 1 0x2c0048003067e00440918005067e002c0008003001200f409c400580020cfc00280071a9d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42130 : (runProg 6 (evenMask 217) (s42130,get4 s42130 0) p42130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h37 h50 h66 h67 h77 h82 h89 h98 h101 h116 h118
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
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
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s42130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R Z7350 u89 89),(R u1 Z3 1)⟩,⟨(R u50 Z901 50),Z4398,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u32 Z1634 32),Z5235,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2461 48),(R Z6793 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z287,Z3617,(R (R (R Z7467 u37 37) u77 77) u101 101),Z287⟩,⟨(R u118 Z1141 118),Z4658,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1996,Z5587,Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z6951 u37 37) u82 82) u101 101),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z475,Z3860,(R Z7579 u89 89),Z475⟩,⟨Z1309,Z4906,Z1309,Z1309⟩,⟨(R u98 Z2171 98),Z5855,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3032,Z7103,Z3032,Z3032⟩⟩,⟨⟨Z617,Z4134,(R Z7715 u89 89),Z617⟩,⟨Z1466,Z5041,Z1466,Z1466⟩,⟨Z2295,(R Z6505 u89 89),Z2295,Z2295⟩,⟨Z3248,(R (R Z7242 u89 89) u116 116),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,Z7381,(R u1 Z91 1)⟩,⟨(R Z988 u67 67),Z4462,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u96 Z1658 96),Z5280,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),Z6814,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z320,Z3680,(R Z7494 u82 82),Z320⟩,⟨Z1174,Z4722,Z1174,Z1174⟩,⟨Z2030,Z5631,Z2030,Z2030⟩,⟨Z2840,(R (R Z7009 u37 37) u101 101),Z2840,Z2840⟩⟩,⟨⟨Z501,Z3879,(R (R Z7610 u37 37) u101 101),Z501⟩,⟨Z1360,Z4927,Z1360,Z1360⟩,⟨Z2209,(R Z6113 u82 82),Z2209,Z2209⟩,⟨Z3081,(R (R Z7145 u37 37) u101 101),Z3081,Z3081⟩⟩,⟨⟨Z680,Z4202,Z7778,Z680⟩,⟨(R Z1514 u89 89),Z5068,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2348,(R (R Z6625 u37 37) u101 101),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7275,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3519,(R (R Z7410 u77 77) u82 82),Z184⟩,⟨(R Z1036 u82 82),Z4526,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1799,Z5432,Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R (R Z6856 u37 37) u101 101),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3718,(R (R Z7515 u82 82) u89 89),(R Z349 u67 67)⟩,⟨Z1196,Z4754,Z1196,Z1196⟩,⟨(R u112 Z2070 112),Z5682,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),Z7050,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z537,Z4006,(R (R Z7652 u37 37) u101 101),Z537⟩,⟨Z1403,Z4968,Z1403,Z1403⟩,⟨Z2232,Z6287,Z2232,Z2232⟩,⟨(R (R Z3131 u53 53) u57 57),Z7176,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z737,Z4266,(R (R Z7815 u37 37) u101 101),Z737⟩,⟨(R u96 Z1547 96),Z5139,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z6733 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,(R Z7308 u82 82),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3560,(R (R Z7435 u77 77) u89 89),(R u65 Z226 65)⟩,⟨Z1090,Z4594,Z1090,Z1090⟩,⟨Z1853,Z5493,Z1853,Z1853⟩,⟨(R u118 Z2768 118),Z6897,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z391,Z3823,(R (R (R Z7544 u37 37) u82 82) u101 101),Z391⟩,⟨(R u96 Z1232 96),Z4779,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2134 u97 97),Z5746,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2991,(R (R (R Z7074 u37 37) u77 77) u101 101),Z2991,Z2991⟩⟩,⟨⟨Z567,Z4070,(R Z7677 u116 116),Z567⟩,⟨(R u32 Z1425 32),Z5006,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R Z6389 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R (R Z7209 u82 82) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4330,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),Z5184,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),(R (R Z6756 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,Z7330,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3447,(R Z7364 u116 116),(R u65 Z28 65)⟩,⟨Z936,Z4414,Z936,Z936⟩,⟨(R u32 Z1639 32),Z5247,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2465 48),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3644,(R (R Z7477 u77 77) u116 116),(R Z294 u66 66)⟩,⟨Z1151,Z4674,Z1151,Z1151⟩,⟨Z2009,Z5596,Z2009,Z2009⟩,⟨Z2821,(R Z6956 u82 82),Z2821,Z2821⟩⟩,⟨⟨Z479,Z3864,(R Z7584 u89 89),Z479⟩,⟨Z1315,Z4913,Z1315,Z1315⟩,⟨Z2178,Z5955,Z2178,Z2178⟩,⟨Z3038,Z7114,Z3038,Z3038⟩⟩,⟨⟨Z632,Z4150,(R (R Z7721 u89 89) u116 116),Z632⟩,⟨Z1480,Z5049,Z1480,Z1480⟩,⟨Z2308,(R (R Z6569 u37 37) u101 101),Z2308,Z2308⟩,⟨Z3252,(R (R Z7257 u37 37) u101 101),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,Z7392,(R u1 Z101 1)⟩,⟨Z992,Z4478,Z992,Z992⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5297,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2514 113),(R Z6818 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z328,Z3688,(R Z7499 u82 82),Z328⟩,⟨Z1181,Z4734,Z1181,Z1181⟩,⟨(R u48 Z2039 48),Z5637,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2865,(R (R Z7014 u37 37) u101 101),Z2865,Z2865⟩⟩,⟨⟨(R Z509 u66 66),Z3883,(R Z7619 u116 116),(R Z509 u66 66)⟩,⟨Z1371,Z4931,Z1371,Z1371⟩,⟨Z2214,(R Z6145 u116 116),Z2214,Z2214⟩,⟨(R Z3099 u116 116),(R (R Z7150 u37 37) u101 101),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z695,Z4218,(R (R (R Z7797 u37 37) u101 101) u116 116),Z695⟩,⟨Z1519,Z5072,Z1519,Z1519⟩,⟨(R u48 Z2352 48),(R Z6657 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7287,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3525,(R Z7416 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1040 u116 116),Z4542,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5441,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u50 Z2643 50),(R (R Z6861 u37 37) u101 101),(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z354,Z3733,(R (R Z7521 u82 82) u89 89),Z354⟩,⟨Z1201,Z4761,Z1201,Z1201⟩,⟨(R u112 Z2076 112),Z5696,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,Z7056,Z2959,Z2959⟩⟩,⟨⟨Z545,Z4022,Z7659,Z545⟩,⟨(R Z1407 u89 89),Z4974,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2236,(R Z6315 u77 77),Z2236,Z2236⟩,⟨Z3141,(R Z7182 u116 116),Z3141,Z3141⟩⟩,⟨⟨Z747,Z4282,(R Z7822 u116 116),Z747⟩,⟨(R u96 Z1557 96),Z5145,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2399,(R Z6737 u89 89),Z2399,Z2399⟩,⟨Z3339,(R Z7313 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z250,Z3569,(R (R Z7441 u77 77) u89 89),Z250⟩,⟨Z1095,Z4610,Z1095,Z1095⟩,⟨Z1924,Z5515,Z1924,Z1924⟩,⟨(R u118 Z2780 118),Z6905,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z403,Z3828,(R Z7549 u82 82),Z403⟩,⟨(R u96 Z1241 96),Z4847,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2157 u34 34),Z5788,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z2997 u114 114),(R Z7082 u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z591,Z4086,(R (R (R Z7697 u37 37) u89 89) u101 101),Z591⟩,⟨(R u32 Z1432 32),Z5011,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),(R Z6400 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R Z7214 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4346,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z5194,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),Z6761,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3417,(R (R Z7335 u37 37) u101 101),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3455,(R (R Z7370 u37 37) u101 101),(R u1 Z36 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4430,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z5259,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),(R Z6803 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3651,(R Z7485 u77 77),(R Z299 u66 66)⟩,⟨Z1160,Z4690,Z1160,Z1160⟩,⟨Z2021,Z5603,Z2021,Z2021⟩,⟨Z2831,(R Z6976 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R Z484 u9 9),Z3870,Z7598,(R Z484 u9 9)⟩,⟨Z1330,Z4918,Z1330,Z1330⟩,⟨Z2185,Z6029,Z2185,Z2185⟩,⟨Z3049,(R (R Z7122 u89 89) u116 116),Z3049,Z3049⟩⟩,⟨⟨(R Z639 u9 9),Z4166,(R Z7730 u89 89),(R Z639 u9 9)⟩,⟨Z1485,Z5058,Z1485,Z1485⟩,⟨Z2327,Z6597,Z2327,Z2327⟩,⟨Z3256,(R (R Z7265 u37 37) u101 101),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z141,Z3506,Z7397,Z141⟩,⟨Z1001,Z4494,Z1001,Z1001⟩,⟨Z1772,Z5304,Z1772,Z1772⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z335,Z3704,(R Z7505 u82 82),Z335⟩,⟨Z1187,Z4738,Z1187,Z1187⟩,⟨(R u48 Z2047 48),Z5645,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2876,(R Z7024 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z518,Z3974,Z7630,Z518⟩,⟨Z1375,Z4935,Z1375,Z1375⟩,⟨Z2224,(R Z6190 u89 89),Z2224,Z2224⟩,⟨(R Z3104 u116 116),(R Z7159 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z716,Z4234,(R (R Z7802 u37 37) u101 101),Z716⟩,⟨(R u32 Z1523 32),Z5100,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2362 48),Z6705,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3320,(R Z7294 u77 77),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3533,(R (R Z7423 u77 77) u89 89),Z194⟩,⟨(R (R Z1065 u17 17) u53 53),Z4562,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1828,Z5462,Z1828,Z1828⟩,⟨Z2648,(R Z6872 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z378,Z3759,(R Z7535 u82 82),Z378⟩,⟨(R u32 Z1210 32),Z4768,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5727,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2966 50),Z7061,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z554,Z4038,(R (R Z7664 u37 37) u101 101),Z554⟩,⟨Z1411,Z4985,Z1411,Z1411⟩,⟨Z2240,(R (R Z6325 u77 77) u116 116),Z2240,Z2240⟩,⟨Z3153,(R (R Z7188 u77 77) u82 82),Z3153,Z3153⟩⟩,⟨⟨Z768,Z4298,Z7849,Z768⟩,⟨(R u96 Z1561 96),Z5165,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),Z6745,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3359,(R Z7318 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z267,Z3589,(R Z7454 u77 77),Z267⟩,⟨(R Z1117 u54 54),Z4626,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5537,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6911 u116 116),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3832,(R (R Z7554 u82 82) u116 116),(R u65 Z441 65)⟩,⟨(R u96 Z1247 96),Z4876,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2162 u34 34),Z5826,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3006,(R (R Z7089 u82 82) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z599,Z4102,(R Z7704 u89 89),Z599⟩,⟨(R u96 Z1446 96),Z5020,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z6433,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,Z7225,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1603 96),Z5220,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R Z6768 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3427,Z7340,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3462,(R (R Z7375 u37 37) u101 101),(R u1 Z41 1)⟩,⟨Z971,Z4446,Z971,Z971⟩,⟨(R u96 Z1650 96),Z5264,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z6809,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z310,Z3660,(R Z7489 u82 82),Z310⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨(R Z2025 u101 101),Z5616,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2836,(R Z6989 u89 89),Z2836,Z2836⟩⟩,⟨⟨Z491,Z3875,(R (R Z7605 u37 37) u101 101),Z491⟩,⟨(R (R Z1355 u82 82) u89 89),Z4922,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2203,Z6098,Z2203,Z2203⟩,⟨Z3061,Z7138,Z3061,Z3061⟩⟩,⟨⟨Z671,Z4186,(R (R Z7772 u37 37) u101 101),Z671⟩,⟨Z1490,Z5063,Z1490,Z1490⟩,⟨(R Z2344 u77 77),(R (R (R Z6608 u37 37) u101 101) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3261,(R (R Z7270 u37 37) u101 101),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z160,Z3512,(R (R (R (R Z7403 u37 37) u77 77) u82 82) u101 101),Z160⟩,⟨Z1014,Z4510,Z1014,Z1014⟩,⟨(R (R Z1788 u33 33) u51 51),Z5368,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z6836 u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z342,Z3710,(R Z7510 u82 82),Z342⟩,⟨Z1192,Z4747,Z1192,Z1192⟩,⟨(R u112 Z2061 112),Z5660,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),(R Z7039 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z530,Z3990,(R (R Z7637 u89 89) u116 116),Z530⟩,⟨Z1385,Z4960,Z1385,Z1385⟩,⟨Z2228,Z6230,Z2228,Z2228⟩,⟨Z3115,Z7168,Z3115,Z3115⟩⟩,⟨⟨(R Z721 u77 77),Z4250,(R (R (R Z7807 u37 37) u101 101) u116 116),(R Z721 u77 77)⟩,⟨(R u32 Z1533 32),Z5125,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),(R Z6720 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3325,(R Z7303 u77 77),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3543,(R (R Z7428 u77 77) u116 116),(R u1 Z205 1)⟩,⟨Z1071,Z4578,Z1071,Z1071⟩,⟨(R u98 Z1845 98),Z5486,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2718 113),(R Z6890 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z383,Z3763,(R (R (R Z7539 u37 37) u82 82) u101 101),Z383⟩,⟨(R u32 Z1218 32),Z4773,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2113,Z5738,Z2113,Z2113⟩,⟨Z2979,(R (R Z7068 u77 77) u82 82),Z2979,Z2979⟩⟩,⟨⟨(R Z562 u67 67),Z4054,Z7671,(R Z562 u67 67)⟩,⟨(R u32 Z1418 32),Z4996,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),(R (R Z6357 u82 82) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,(R (R Z7204 u82 82) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z774 u77 77),Z4314,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1575 32),Z5176,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R Z6750 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3388,Z7325,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z276,Z3613,(R (R (R (R Z7462 u37 37) u77 77) u101 101) u116 116),Z276⟩,⟨Z1129,Z4642,Z1129,Z1129⟩,⟨(R u98 Z1968 98),Z5570,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2796,(R Z6918 u82 82),Z2796,Z2796⟩⟩,⟨⟨Z471,Z3856,(R Z7562 u82 82),Z471⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4897,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2167 98),Z5842,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7094 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z606,Z4118,(R (R (R Z7709 u37 37) u89 89) u101 101),Z606⟩,⟨(R u96 Z1456 96),Z5035,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),(R Z6451 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3233,Z7235,Z3233,Z3233⟩⟩,⟨⟨Z897,Z4382,Z897,Z897⟩,⟨(R u96 Z1607 96),Z5226,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),Z6776,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3433,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,(R Z7351 u89 89),(R u1 Z4 1)⟩,⟨(R u50 Z902 50),Z4402,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u32 Z1636 32),Z5236,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),(R Z6794 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z288,Z3618,(R Z7470 u77 77),Z288⟩,⟨(R Z1142 u82 82),Z4662,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R Z1998 u37 37),Z5588,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2816,(R Z6952 u82 82),Z2816,Z2816⟩⟩,⟨⟨Z476,Z3861,(R (R (R Z7580 u37 37) u89 89) u101 101),Z476⟩,⟨Z1312,Z4907,Z1312,Z1312⟩,⟨Z2172,Z5862,Z2172,Z2172⟩,⟨Z3033,Z7104,Z3033,Z3033⟩⟩,⟨⟨Z621,Z4138,(R Z7716 u89 89),Z621⟩,⟨Z1471,Z5042,Z1471,Z1471⟩,⟨Z2301,(R (R Z6510 u89 89) u116 116),Z2301,Z2301⟩,⟨Z3249,(R Z7244 u89 89),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R Z7384 u116 116),(R u1 Z92 1)⟩,⟨Z989,Z4466,Z989,Z989⟩,⟨(R u98 Z1749 98),Z5287,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2487 112),Z6815,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z321,Z3682,(R (R Z7495 u82 82) u116 116),Z321⟩,⟨Z1175,Z4726,Z1175,Z1175⟩,⟨(R u48 Z2032 48),Z5632,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2861 u54 54),(R (R (R Z7010 u37 37) u101 101) u116 116),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z504,Z3880,(R (R Z7611 u37 37) u101 101),Z504⟩,⟨Z1362,Z4928,Z1362,Z1362⟩,⟨Z2210,(R Z6115 u82 82),Z2210,Z2210⟩,⟨Z3082,(R (R (R Z7146 u37 37) u101 101) u116 116),Z3082,Z3082⟩⟩,⟨⟨Z681,Z4206,Z7780,Z681⟩,⟨(R (R Z1515 u77 77) u89 89),Z5069,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2349 48),(R (R Z6626 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7279 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3521,(R (R Z7412 u77 77) u89 89),Z185⟩,⟨(R (R Z1037 u82 82) u116 116),Z4530,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1812 u97 97),Z5436,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2626 u116 116),(R (R (R Z6857 u37 37) u101 101) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3719,(R (R (R Z7516 u82 82) u89 89) u116 116),(R Z351 u67 67)⟩,⟨Z1197,Z4757,Z1197,Z1197⟩,⟨(R u112 Z2071 112),Z5685,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2942 u89 89),(R Z7053 u77 77),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z538 u9 9),Z4010,Z7653,(R Z538 u9 9)⟩,⟨Z1404,Z4969,Z1404,Z1404⟩,⟨Z2233,(R (R Z6293 u77 77) u82 82),Z2233,Z2233⟩,⟨Z3134,Z7179,Z3134,Z3134⟩⟩,⟨⟨Z739,Z4270,(R (R Z7816 u37 37) u101 101),Z739⟩,⟨(R u96 Z1548 96),Z5141,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R Z6734 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,(R (R Z7309 u82 82) u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3561,(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),(R u65 Z232 65)⟩,⟨Z1091,Z4598,Z1091,Z1091⟩,⟨(R u98 Z1857 98),Z5497,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u118 Z2774 118),Z6898,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z392,Z3824,(R (R (R Z7545 u37 37) u82 82) u101 101),Z392⟩,⟨(R u96 Z1235 96),Z4780,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2135 u97 97),Z5768,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2993 u114 114),(R (R Z7076 u77 77) u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z586,Z4074,Z7682,Z586⟩,⟨(R u32 Z1426 32),Z5007,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z6393 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),(R Z7211 u82 82),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4334,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),Z5185,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),Z6757,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,Z7331,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,Z7367,(R u65 Z29 65)⟩,⟨Z941,Z4418,Z941,Z941⟩,⟨(R u32 Z1642 32),Z5251,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2467 48),(R Z6799 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3645,(R (R Z7478 u77 77) u116 116),(R Z295 u66 66)⟩,⟨Z1154,Z4678,Z1154,Z1154⟩,⟨Z2010,Z5598,Z2010,Z2010⟩,⟨Z2822,(R Z6957 u82 82),Z2822,Z2822⟩⟩,⟨⟨(R Z480 u9 9),Z3866,(R Z7585 u89 89),(R Z480 u9 9)⟩,⟨Z1316,Z4915,Z1316,Z1316⟩,⟨(R u98 Z2179 98),(R Z5973 u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3044,Z7115,Z3044,Z3044⟩⟩,⟨⟨Z633,Z4154,(R (R Z7722 u89 89) u116 116),Z633⟩,⟨Z1481,Z5050,Z1481,Z1481⟩,⟨Z2311,Z6573,Z2311,Z2311⟩,⟨Z3253,Z7258,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,Z7393,(R u1 Z102 1)⟩,⟨Z993,Z4482,Z993,Z993⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5298,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2517 113),(R (R Z6821 u37 37) u101 101),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z329,Z3699,(R (R Z7501 u82 82) u89 89),Z329⟩,⟨Z1184,Z4735,Z1184,Z1184⟩,⟨(R u48 Z2041 48),Z5638,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2866 u54 54),(R (R Z7015 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z510 u66 66),Z3884,(R Z7620 u116 116),(R Z510 u66 66)⟩,⟨Z1372,Z4932,Z1372,Z1372⟩,⟨Z2217,Z6153,Z2217,Z2217⟩,⟨(R Z3100 u116 116),(R (R Z7151 u37 37) u101 101),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z697,Z4222,(R (R Z7799 u37 37) u101 101),Z697⟩,⟨(R u32 Z1520 32),Z5083,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2359 48),(R Z6665 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7288,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3527,(R Z7420 u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4546,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5442,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2645,(R (R Z6862 u37 37) u101 101),Z2645,Z2645⟩⟩,⟨⟨Z374,Z3735,(R (R (R Z7531 u37 37) u82 82) u101 101),Z374⟩,⟨(R u32 Z1203 32),Z4762,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2079,Z5700,Z2079,Z2079⟩,⟨Z2962,(R Z7057 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z548,Z4026,(R (R Z7660 u37 37) u101 101),Z548⟩,⟨(R Z1408 u89 89),Z4977,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2237,(R (R (R Z6317 u37 37) u77 77) u101 101),Z2237,Z2237⟩,⟨Z3145,Z7184,Z3145,Z3145⟩⟩,⟨⟨Z748,Z4286,Z7828,Z748⟩,⟨(R u96 Z1558 96),Z5146,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨Z3351,(R (R Z7314 u82 82) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z261,Z3572,(R (R Z7442 u77 77) u89 89),Z261⟩,⟨Z1096,Z4614,Z1096,Z1096⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),Z5516,(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6906 u89 89),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z404,Z3829,(R Z7550 u82 82),Z404⟩,⟨(R u96 Z1242 96),Z4854,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2159,Z5796,Z2159,Z2159⟩,⟨(R Z2998 u114 114),(R Z7083 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z593,Z4090,(R Z7698 u89 89),Z593⟩,⟨(R u96 Z1440 96),Z5014,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R (R Z6417 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u118 Z3193 118),(R Z7221 u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4350,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z5197,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),Z6762,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3418,Z7336,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3456,(R (R (R Z7371 u37 37) u101 101) u116 116),(R u1 Z37 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4434,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5260,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R Z6804 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z300,Z3654,(R Z7486 u77 77),Z300⟩,⟨Z1161,Z4694,Z1161,Z1161⟩,⟨Z2022,Z5606,Z2022,Z2022⟩,⟨Z2833,(R Z6983 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z486,Z3871,(R Z7599 u116 116),Z486⟩,⟨Z1333,Z4919,Z1333,Z1333⟩,⟨Z2189,Z6035,Z2189,Z2189⟩,⟨Z3051,(R Z7124 u89 89),Z3051,Z3051⟩⟩,⟨⟨(R Z640 u9 9),Z4170,(R Z7731 u89 89),(R Z640 u9 9)⟩,⟨Z1486,Z5059,Z1486,Z1486⟩,⟨Z2333,(R (R Z6601 u37 37) u101 101),Z2333,Z2333⟩,⟨Z3258,(R (R (R Z7266 u37 37) u101 101) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z156,Z3508,(R (R Z7399 u77 77) u82 82),Z156⟩,⟨Z1005,Z4498,Z1005,Z1005⟩,⟨Z1774,Z5305,Z1774,Z1774⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z6832 u89 89),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z336,Z3706,(R (R Z7506 u82 82) u116 116),Z336⟩,⟨Z1188,Z4740,Z1188,Z1188⟩,⟨(R u48 Z2048 48),Z5646,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2882 118),(R Z7025 u116 116),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z519,Z3978,(R Z7634 u89 89),Z519⟩,⟨Z1376,Z4936,Z1376,Z1376⟩,⟨Z2225,Z6197,Z2225,Z2225⟩,⟨Z3105,(R Z7160 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z718 u77 77),Z4238,(R (R (R Z7804 u37 37) u101 101) u116 116),(R Z718 u77 77)⟩,⟨(R u32 Z1530 32),Z5113,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2363 48),Z6714,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3321,(R Z7295 u77 77),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3536,(R Z7425 u77 77),(R u1 Z195 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4566,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1840 u34 34),Z5471,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6878,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z379,Z3760,(R Z7536 u82 82),Z379⟩,⟨(R u32 Z1212 32),Z4769,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5732,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2973,(R Z7062 u116 116),Z2973,Z2973⟩⟩,⟨⟨Z557,Z4042,(R (R Z7665 u37 37) u101 101),Z557⟩,⟨(R Z1412 u89 89),Z4989,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2241,(R Z6345 u77 77),Z2241,Z2241⟩,⟨Z3155,(R (R Z7191 u77 77) u89 89),Z3155,Z3155⟩⟩,⟨⟨(R Z771 u77 77),Z4302,Z7851,(R Z771 u77 77)⟩,⟨Z1572,Z5170,Z1572,Z1572⟩,⟨(R u48 Z2405 48),Z6746,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R Z7321 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z269,Z3591,(R (R Z7455 u77 77) u116 116),Z269⟩,⟨(R Z1119 u54 54),Z4630,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u98 Z1963 98),Z5561,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6913,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3852,(R (R Z7555 u82 82) u116 116),(R u65 Z447 65)⟩,⟨Z1255,Z4883,Z1255,Z1255⟩,⟨(R u98 Z2164 98),Z5837,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3009,(R Z7091 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z600,Z4106,(R (R (R Z7705 u37 37) u89 89) u101 101),Z600⟩,⟨(R u96 Z1450 96),Z5029,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z6437,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,(R Z7227 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z894,Z4370,Z894,Z894⟩,⟨(R u96 Z1604 96),Z5222,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R (R Z6771 u37 37) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3428,Z7341,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3463,(R (R Z7376 u37 37) u101 101),(R u1 Z43 1)⟩,⟨(R Z983 u67 67),Z4450,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u96 Z1652 96),Z5265,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),(R (R Z6810 u37 37) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z314,Z3672,(R (R Z7490 u82 82) u89 89),Z314⟩,⟨Z1170,Z4710,Z1170,Z1170⟩,⟨(R Z2026 u101 101),Z5626,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2837,(R (R Z7001 u37 37) u101 101),Z2837,Z2837⟩⟩,⟨⟨Z492,Z3876,(R (R (R Z7606 u37 37) u101 101) u116 116),Z492⟩,⟨(R (R Z1357 u82 82) u89 89),Z4923,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2204,Z6105,Z2204,Z2204⟩,⟨Z3075,(R Z7139 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z676,Z4190,(R (R Z7773 u37 37) u101 101),Z676⟩,⟨Z1501,Z5065,Z1501,Z1501⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z6613 u37 37) u101 101),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3262,(R (R Z7271 u37 37) u101 101),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z161,Z3514,(R (R Z7404 u77 77) u82 82),Z161⟩,⟨Z1015,Z4514,Z1015,Z1015⟩,⟨(R (R Z1789 u33 33) u51 51),Z5397,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2614 113),(R (R Z6848 u37 37) u101 101),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z346,Z3713,(R Z7511 u82 82),Z346⟩,⟨Z1193,Z4748,Z1193,Z1193⟩,⟨(R u112 Z2064 112),Z5665,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),(R Z7042 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z3994,(R Z7639 u89 89),Z531⟩,⟨Z1394,Z4961,Z1394,Z1394⟩,⟨Z2229,(R Z6237 u82 82),Z2229,Z2229⟩,⟨Z3121,Z7169,Z3121,Z3121⟩⟩,⟨⟨Z723,Z4254,(R (R Z7812 u37 37) u101 101),Z723⟩,⟨(R u32 Z1534 32),Z5127,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R (R Z6723 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,(R Z7305 u77 77),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3555,(R Z7430 u77 77),(R u1 Z206 1)⟩,⟨Z1082,Z4582,Z1082,Z1082⟩,⟨(R u98 Z1846 98),Z5488,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2720 113),Z6892,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z385,Z3764,(R (R (R (R Z7540 u37 37) u82 82) u101 101) u116 116),Z385⟩,⟨(R u32 Z1219 32),Z4775,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2130 u97 97),Z5743,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2984,(R Z7069 u77 77),Z2984,Z2984⟩⟩,⟨⟨(R Z563 u67 67),Z4058,Z7672,(R Z563 u67 67)⟩,⟨(R u32 Z1419 32),Z4997,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3164,(R Z7206 u82 82),Z3164,Z3164⟩⟩,⟨⟨Z775,Z4318,Z775,Z775⟩,⟨(R u32 Z1576 32),Z5181,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),Z6751,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3392,(R Z7326 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z277,Z3614,(R (R (R Z7464 u37 37) u77 77) u101 101),Z277⟩,⟨(R u118 Z1130 118),Z4646,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5571,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2797,(R (R Z6924 u37 37) u101 101),Z2797,Z2797⟩⟩,⟨⟨Z472,Z3857,(R Z7564 u82 82),Z472⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4903,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2168,Z5845,Z2168,Z2168⟩,⟨Z3029,(R Z7096 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z612,Z4122,(R (R (R Z7710 u37 37) u89 89) u101 101),Z612⟩,⟨(R u96 Z1457 96),Z5036,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),(R Z6452 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3234,(R Z7239 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u50 Z898 50),Z4386,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1608 96),Z5228,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),Z6777,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3434,(R Z7346 u89 89),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3445,(R (R Z7362 u37 37) u101 101),(R u1 Z8 1)⟩,⟨(R u50 Z903 50),Z4406,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u32 Z1637 32),Z5241,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2463 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z289,Z3619,(R Z7473 u77 77),Z289⟩,⟨Z1148,Z4666,Z1148,Z1148⟩,⟨(R Z2001 u37 37),Z5590,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2818,(R (R Z6953 u82 82) u116 116),Z2818,Z2818⟩⟩,⟨⟨Z477,Z3862,(R Z7581 u89 89),Z477⟩,⟨Z1313,Z4910,Z1313,Z1313⟩,⟨(R u98 Z2176 98),Z5868,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3034,(R Z7107 u89 89),Z3034,Z3034⟩⟩,⟨⟨Z622,Z4142,(R (R Z7719 u89 89) u116 116),Z622⟩,⟨Z1476,Z5045,Z1476,Z1476⟩,⟨Z2302,(R Z6525 u89 89),Z2302,Z2302⟩,⟨Z3250,(R Z7245 u89 89),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,(R Z7385 u116 116),(R u1 Z99 1)⟩,⟨Z990,Z4470,Z990,Z990⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5292,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2511 113),Z6816,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z3683,(R Z7497 u82 82),Z323⟩,⟨Z1177,Z4730,Z1177,Z1177⟩,⟨(R u48 Z2035 48),Z5633,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2862 u54 54),(R (R Z7012 u37 37) u101 101),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R Z506 u66 66),Z3881,(R Z7612 u116 116),(R Z506 u66 66)⟩,⟨Z1368,Z4929,Z1368,Z1368⟩,⟨Z2211,(R Z6125 u89 89),Z2211,Z2211⟩,⟨Z3088,(R (R Z7148 u37 37) u101 101),Z3088,Z3088⟩⟩,⟨⟨Z692,Z4210,(R Z7785 u116 116),Z692⟩,⟨(R (R Z1517 u77 77) u89 89),Z5070,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨(R u48 Z2350 48),Z6641,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7280 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3522,(R Z7414 u77 77),Z186⟩,⟨(R (R Z1038 u82 82) u116 116),Z4534,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5437,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u50 Z2639 50),(R (R Z6859 u37 37) u101 101),(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨(R Z352 u67 67),Z3721,(R (R Z7518 u82 82) u89 89),(R Z352 u67 67)⟩,⟨Z1198,Z4758,Z1198,Z1198⟩,⟨(R u112 Z2073 112),Z5687,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z7054 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z541,Z4014,(R Z7654 u116 116),Z541⟩,⟨Z1405,Z4971,Z1405,Z1405⟩,⟨Z2234,(R (R Z6307 u77 77) u89 89),Z2234,Z2234⟩,⟨Z3135,(R (R Z7180 u37 37) u101 101),Z3135,Z3135⟩⟩,⟨⟨Z740,Z4274,(R (R Z7817 u37 37) u101 101),Z740⟩,⟨(R u96 Z1549 96),Z5143,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),Z6735,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,(R Z7311 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z3564,(R (R Z7437 u77 77) u89 89),(R (R Z244 u77 77) u101 101)⟩,⟨Z1093,Z4602,Z1093,Z1093⟩,⟨(R u98 Z1859 98),Z5501,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u118 Z2775 118),Z6899,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z398,Z3825,(R (R Z7546 u82 82) u116 116),Z398⟩,⟨(R u96 Z1236 96),Z4782,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z5773,Z2136,Z2136⟩,⟨(R Z2994 u114 114),(R Z7078 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z588,Z4078,Z7683,Z588⟩,⟨(R u32 Z1430 32),Z5008,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R Z6397 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u54 54),(R Z7212 u82 82),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4338,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z5186,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),(R Z6758 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,(R Z7332 u89 89),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3452,Z7368,(R u65 Z31 65)⟩,⟨Z944,Z4422,Z944,Z944⟩,⟨(R u96 Z1643 96),Z5253,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2469 48),(R (R Z6800 u82 82) u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3647,(R Z7483 u77 77),(R Z296 u66 66)⟩,⟨Z1155,Z4682,Z1155,Z1155⟩,⟨Z2013,Z5600,Z2013,Z2013⟩,⟨Z2823,Z6968,Z2823,Z2823⟩⟩,⟨⟨(R Z481 u9 9),Z3868,(R Z7586 u89 89),(R Z481 u9 9)⟩,⟨Z1317,Z4916,Z1317,Z1317⟩,⟨(R u98 Z2180 98),Z5977,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3046,Z7117,Z3046,Z3046⟩⟩,⟨⟨Z634,Z4158,(R Z7727 u89 89),Z634⟩,⟨Z1483,Z5056,Z1483,Z1483⟩,⟨Z2314,(R Z6577 u116 116),Z2314,Z2314⟩,⟨Z3254,(R Z7259 u116 116),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,Z7394,(R u1 Z103 1)⟩,⟨Z996,Z4486,Z996,Z996⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨(R u113 Z2519 113),(R Z6823 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z330,Z3701,(R Z7503 u82 82),Z330⟩,⟨Z1185,Z4736,Z1185,Z1185⟩,⟨(R u48 Z2044 48),Z5641,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2869 118),(R Z7016 u116 116),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z511 u66 66),Z3885,(R Z7621 u116 116),(R Z511 u66 66)⟩,⟨Z1373,Z4933,Z1373,Z1373⟩,⟨Z2218,(R Z6178 u82 82),Z2218,Z2218⟩,⟨Z3101,Z7154,Z3101,Z3101⟩⟩,⟨⟨Z714,Z4226,(R (R Z7800 u37 37) u101 101),Z714⟩,⟨(R u32 Z1521 32),Z5091,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2360 48),(R Z6670 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3317,Z7290,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3530,(R Z7421 u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨Z1042,Z4550,Z1042,Z1042⟩,⟨Z1818,Z5452,Z1818,Z1818⟩,⟨Z2646,(R Z6870 u116 116),Z2646,Z2646⟩⟩,⟨⟨Z375,Z3756,(R Z7532 u82 82),Z375⟩,⟨(R u32 Z1206 32),Z4763,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨(R u50 Z2964 50),Z7059,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z550,Z4030,(R (R (R Z7661 u37 37) u101 101) u116 116),Z550⟩,⟨(R Z1409 u89 89),Z4979,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2238,(R (R (R Z6318 u37 37) u77 77) u101 101),Z2238,Z2238⟩,⟨Z3147,Z7185,Z3147,Z3147⟩⟩,⟨⟨Z749,Z4290,(R Z7837 u116 116),Z749⟩,⟨(R u96 Z1559 96),Z5147,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),(R (R Z6740 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3352,(R Z7316 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z262,Z3575,(R (R Z7443 u77 77) u89 89),Z262⟩,⟨Z1100,Z4618,Z1100,Z1100⟩,⟨(R (R Z1946 u34 34) u37 37),Z5519,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z6909 u37 37) u101 101),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z405,Z3830,(R Z7551 u82 82),Z405⟩,⟨(R u96 Z1244 96),Z4857,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2160 u34 34),Z5817,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2999,(R (R Z7084 u82 82) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z594,Z4094,(R (R Z7699 u89 89) u116 116),Z594⟩,⟨(R u96 Z1444 96),Z5015,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R Z6425 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3201 118),Z7223,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4354,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z5211,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R Z6765 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,(R Z7337 u116 116),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3458,(R (R Z7373 u37 37) u101 101),(R u1 Z38 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4438,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5261,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R Z6805 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z308,Z3656,(R Z7487 u77 77),Z308⟩,⟨Z1163,Z4698,Z1163,Z1163⟩,⟨Z2023,Z5611,Z2023,Z2023⟩,⟨Z2834,(R (R (R Z6984 u37 37) u89 89) u101 101),Z2834,Z2834⟩⟩,⟨⟨Z488,Z3873,Z7602,Z488⟩,⟨Z1352,Z4920,Z1352,Z1352⟩,⟨Z2199,Z6065,Z2199,Z2199⟩,⟨Z3052,(R Z7125 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R Z643 u9 9),Z4178,(R (R Z7769 u37 37) u101 101),(R Z643 u9 9)⟩,⟨Z1488,Z5060,Z1488,Z1488⟩,⟨(R Z2342 u101 101),(R (R (R Z6605 u37 37) u101 101) u116 116),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3259,(R (R Z7268 u37 37) u101 101),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z158,Z3509,(R (R (R Z7400 u77 77) u82 82) u89 89),Z158⟩,⟨Z1008,Z4502,Z1008,Z1008⟩,⟨Z1783,Z5306,Z1783,Z1783⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6833 u89 89) u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z340,Z3707,(R Z7508 u82 82),Z340⟩,⟨Z1190,Z4743,Z1190,Z1190⟩,⟨(R u48 Z2050 48),Z5652,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2891 u116 116),(R Z7026 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z522,Z3982,(R (R (R Z7635 u37 37) u89 89) u101 101),Z522⟩,⟨Z1380,Z4955,Z1380,Z1380⟩,⟨Z2226,(R (R Z6202 u37 37) u101 101),Z2226,Z2226⟩,⟨Z3108,(R Z7161 u116 116),Z3108,Z3108⟩⟩,⟨⟨(R Z719 u77 77),Z4242,(R (R (R Z7805 u37 37) u101 101) u116 116),(R Z719 u77 77)⟩,⟨(R u32 Z1531 32),Z5116,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),(R Z6717 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3322,(R (R Z7296 u77 77) u89 89),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3540,(R (R (R Z7426 u37 37) u77 77) u101 101),(R u1 Z199 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4570,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1843,Z5481,Z1843,Z1843⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6887 u82 82),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z380,Z3761,(R Z7537 u82 82),Z380⟩,⟨(R u32 Z1215 32),Z4770,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5733,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2975,Z7064,Z2975,Z2975⟩⟩,⟨⟨(R Z559 u67 67),Z4046,(R (R Z7666 u37 37) u101 101),(R Z559 u67 67)⟩,⟨Z1413,Z4990,Z1413,Z1413⟩,⟨Z2242,(R Z6347 u77 77),Z2242,Z2242⟩,⟨Z3156,(R Z7199 u77 77),Z3156,Z3156⟩⟩,⟨⟨(R Z772 u77 77),Z4306,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1573 32),Z5172,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),Z6748,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3384,Z7323,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z272,Z3595,(R Z7460 u77 77),Z272⟩,⟨(R Z1121 u54 54),Z4634,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1966 118),Z5566,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2787,Z6914,Z2787,Z2787⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3854,(R (R Z7556 u82 82) u116 116),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4892,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2165,Z5838,Z2165,Z2165⟩,⟨Z3018,(R Z7092 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z601,Z4110,(R (R (R (R Z7706 u37 37) u89 89) u101 101) u116 116),Z601⟩,⟨(R u96 Z1451 96),Z5030,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z6445,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,(R (R Z7230 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨Z895,Z4374,Z895,Z895⟩,⟨(R u96 Z1605 96),Z5223,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2453,(R Z6773 u116 116),Z2453,Z2453⟩,⟨Z3430,Z7342,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3464,(R Z7377 u116 116),(R u1 Z89 1)⟩,⟨(R Z985 u67 67),Z4454,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u96 Z1653 96),Z5266,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),Z6811,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z315,Z3675,(R Z7492 u82 82),Z315⟩,⟨Z1172,Z4714,Z1172,Z1172⟩,⟨(R Z2027 u101 101),Z5627,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2838,(R Z7003 u116 116),Z2838,Z2838⟩⟩,⟨⟨Z497,Z3877,(R (R Z7608 u37 37) u101 101),Z497⟩,⟨(R (R Z1358 u82 82) u89 89),Z4924,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2205,(R Z6109 u77 77),Z2205,Z2205⟩,⟨Z3077,Z7141,Z3077,Z3077⟩⟩,⟨⟨Z677,Z4194,(R (R Z7774 u37 37) u101 101),Z677⟩,⟨Z1507,Z5066,Z1507,Z1507⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6617 u37 37) u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7272 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z164,Z3515,(R (R Z7408 u77 77) u82 82),Z164⟩,⟨Z1021,Z4518,Z1021,Z1021⟩,⟨(R (R Z1791 u33 33) u51 51),Z5425,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R Z6850 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3715,(R (R Z7513 u82 82) u89 89),(R Z347 u67 67)⟩,⟨Z1194,Z4749,Z1194,Z1194⟩,⟨(R u112 Z2065 112),Z5670,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),(R (R Z7045 u37 37) u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z533 u9 9),Z3998,(R Z7640 u89 89),(R Z533 u9 9)⟩,⟨Z1395,Z4964,Z1395,Z1395⟩,⟨Z2230,Z6265,Z2230,Z2230⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7174 u82 82),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4258,(R (R Z7813 u37 37) u101 101),Z724⟩,⟨(R u32 Z1535 32),Z5132,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R Z6725 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3327,(R Z7306 u77 77),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3557,(R Z7431 u77 77),(R u1 Z211 1)⟩,⟨Z1084,Z4586,Z1084,Z1084⟩,⟨(R u98 Z1848 98),Z5489,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2725 113),(R (R Z6893 u37 37) u101 101),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z386,Z3820,(R (R (R Z7542 u37 37) u82 82) u101 101),Z386⟩,⟨(R u32 Z1221 32),Z4777,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2131 u97 97),Z5744,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2985,(R Z7070 u77 77),Z2985,Z2985⟩⟩,⟨⟨(R Z564 u67 67),Z4062,(R Z7674 u116 116),(R Z564 u67 67)⟩,⟨(R u32 Z1420 32),Z5000,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R (R (R Z6372 u37 37) u82 82) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3179 u54 54),(R (R (R Z7207 u37 37) u82 82) u101 101),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z777,Z4322,Z777,Z777⟩,⟨(R u32 Z1577 32),Z5182,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),Z6752,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,Z7328,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z281,Z3615,(R (R (R Z7465 u37 37) u77 77) u101 101),Z281⟩,⟨(R u118 Z1131 118),Z4650,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1970 118),Z5575,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2807,(R (R Z6932 u77 77) u82 82),Z2807,Z2807⟩⟩,⟨⟨Z473,Z3858,(R (R Z7570 u37 37) u101 101),Z473⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4904,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2169,Z5846,Z2169,Z2169⟩,⟨Z3030,(R (R Z7099 u37 37) u101 101),Z3030,Z3030⟩⟩,⟨⟨Z614,Z4126,(R (R (R Z7711 u37 37) u89 89) u101 101),Z614⟩,⟨(R u96 Z1458 96),Z5037,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),(R (R Z6461 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3235,(R (R (R Z7240 u37 37) u89 89) u101 101),Z3235,Z3235⟩⟩,⟨⟨(R u50 Z899 50),Z4390,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u32 Z1629 32),Z5230,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2459 48),(R (R Z6782 u77 77) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3436,(R (R Z7347 u89 89) u116 116),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3446,Z7363,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z904 u17 17),Z4410,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1638 32),Z5242,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2464 48),(R Z6797 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z293,Z3620,(R (R Z7475 u77 77) u116 116),Z293⟩,⟨Z1149,Z4670,Z1149,Z1149⟩,⟨Z2002,Z5592,Z2002,Z2002⟩,⟨Z2819,(R Z6955 u82 82),Z2819,Z2819⟩⟩,⟨⟨Z478,Z3863,(R (R Z7582 u89 89) u116 116),Z478⟩,⟨Z1314,Z4911,Z1314,Z1314⟩,⟨(R u98 Z2177 98),(R Z5899 u82 82),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3035,(R (R Z7110 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z628,Z4146,(R (R Z7720 u89 89) u116 116),Z628⟩,⟨Z1477,Z5046,Z1477,Z1477⟩,⟨Z2305,(R Z6529 u89 89),Z2305,Z2305⟩,⟨Z3251,(R Z7247 u89 89),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R Z7386 u116 116),(R u1 Z100 1)⟩,⟨Z991,Z4474,Z991,Z991⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5293,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2512 113),Z6817,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z326,Z3684,(R Z7498 u82 82),Z326⟩,⟨Z1180,Z4733,Z1180,Z1180⟩,⟨(R u48 Z2038 48),Z5636,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2864 u54 54),(R (R Z7013 u37 37) u101 101),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z507 u66 66),Z3882,Z7616,(R Z507 u66 66)⟩,⟨Z1369,Z4930,Z1369,Z1369⟩,⟨Z2212,(R (R Z6137 u37 37) u101 101),Z2212,Z2212⟩,⟨Z3094,(R (R Z7149 u37 37) u101 101),Z3094,Z3094⟩⟩,⟨⟨Z694,Z4214,(R Z7786 u116 116),Z694⟩,⟨(R (R Z1518 u77 77) u89 89),Z5071,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u48 Z2351 48),Z6649,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7281 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3524,(R (R (R Z7415 u37 37) u77 77) u101 101),Z187⟩,⟨(R (R Z1039 u82 82) u116 116),Z4538,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5438,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u50 Z2641 50),(R (R Z6860 u37 37) u101 101),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z353,Z3724,(R (R Z7520 u82 82) u89 89),Z353⟩,⟨Z1200,Z4760,Z1200,Z1200⟩,⟨(R u112 Z2074 112),Z5691,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,Z7055,Z2958,Z2958⟩⟩,⟨⟨Z544,Z4018,Z7658,Z544⟩,⟨Z1406,Z4973,Z1406,Z1406⟩,⟨Z2235,(R Z6313 u77 77),Z2235,Z2235⟩,⟨Z3138,Z7181,Z3138,Z3138⟩⟩,⟨⟨Z745,Z4278,(R Z7820 u116 116),Z745⟩,⟨(R u96 Z1556 96),Z5144,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),Z6736,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z247,Z3566,(R (R (R Z7438 u77 77) u89 89) u116 116),Z247⟩,⟨Z1094,Z4606,Z1094,Z1094⟩,⟨(R Z1869 u116 116),Z5508,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u118 Z2776 118),(R Z6903 u82 82),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z401,Z3826,(R Z7548 u82 82),Z401⟩,⟨(R u96 Z1238 96),Z4811,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2146,Z5777,Z2146,Z2146⟩,⟨(R Z2996 u114 114),(R Z7081 u77 77),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z590,Z4082,Z7684,Z590⟩,⟨(R u32 Z1431 32),Z5010,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R Z6398 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u118 Z3189 118),(R Z7213 u82 82),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4342,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z5192,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),Z6760,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3412,Z7334,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3454,Z7369,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z953,Z4426,Z953,Z953⟩,⟨(R u96 Z1644 96),Z5256,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R Z6802 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3649,(R Z7484 u77 77),(R Z298 u66 66)⟩,⟨Z1159,Z4686,Z1159,Z1159⟩,⟨Z2020,Z5602,Z2020,Z2020⟩,⟨Z2827,(R (R Z6974 u37 37) u101 101),Z2827,Z2827⟩⟩,⟨⟨(R Z483 u9 9),Z3869,(R (R Z7597 u37 37) u101 101),(R Z483 u9 9)⟩,⟨Z1327,Z4917,Z1327,Z1327⟩,⟨(R u98 Z2182 98),(R Z6005 u116 116),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3047,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3047,Z3047⟩⟩,⟨⟨Z638,Z4162,(R Z7728 u89 89),Z638⟩,⟨Z1484,Z5057,Z1484,Z1484⟩,⟨(R Z2319 u37 37),Z6589,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3255,Z7262,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,Z7395,(R u1 Z104 1)⟩,⟨Z999,Z4490,Z999,Z999⟩,⟨Z1770,Z5303,Z1770,Z1770⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6828,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z334,Z3703,(R (R (R Z7504 u37 37) u82 82) u101 101),Z334⟩,⟨Z1186,Z4737,Z1186,Z1186⟩,⟨(R u48 Z2045 48),Z5642,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2870 118),Z7018,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z512,Z3886,Z7627,Z512⟩,⟨Z1374,Z4934,Z1374,Z1374⟩,⟨Z2223,(R Z6180 u82 82),Z2223,Z2223⟩,⟨(R Z3103 u116 116),Z7156,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z715,Z4230,(R (R Z7801 u37 37) u101 101),Z715⟩,⟨(R u32 Z1522 32),Z5097,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2361 48),Z6697,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3319,Z7291,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3531,(R Z7422 u77 77),(R (R Z191 u66 66) u67 67)⟩,⟨Z1044,Z4558,Z1044,Z1044⟩,⟨Z1824,Z5459,Z1824,Z1824⟩,⟨Z2647,(R Z6871 u116 116),Z2647,Z2647⟩⟩,⟨⟨Z377,Z3758,(R (R Z7533 u82 82) u116 116),Z377⟩,⟨(R u32 Z1209 32),Z4767,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z5720,Z2084,Z2084⟩,⟨Z2965,(R (R Z7060 u37 37) u101 101),Z2965,Z2965⟩⟩,⟨⟨Z551,Z4034,(R (R Z7663 u37 37) u101 101),Z551⟩,⟨(R Z1410 u89 89),Z4980,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2239,(R Z6321 u77 77),Z2239,Z2239⟩,⟨Z3152,Z7186,Z3152,Z3152⟩⟩,⟨⟨Z767,Z4294,(R Z7838 u116 116),Z767⟩,⟨(R u96 Z1560 96),Z5160,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),(R Z6742 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,(R Z7317 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z263,Z3579,(R (R (R Z7453 u37 37) u77 77) u101 101),Z263⟩,⟨Z1101,Z4622,Z1101,Z1101⟩,⟨(R (R Z1950 u34 34) u54 54),Z5534,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6910,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3831,(R (R Z7553 u82 82) u116 116),(R u65 Z434 65)⟩,⟨(R u96 Z1245 96),Z4858,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2161 u34 34),Z5822,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3005,(R (R (R Z7087 u37 37) u82 82) u101 101),Z3005,Z3005⟩⟩,⟨⟨Z595,Z4098,(R Z7701 u89 89),Z595⟩,⟨(R u96 Z1445 96),Z5019,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R Z6427 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3202 118),Z7224,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4358,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1602 96),Z5217,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),Z6766,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3425,Z7339,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3460,(R (R Z7374 u37 37) u101 101),(R u1 Z40 1)⟩,⟨Z967,Z4442,Z967,Z967⟩,⟨(R u96 Z1649 96),Z5263,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),(R Z6807 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z309,Z3658,(R Z7488 u77 77),Z309⟩,⟨Z1164,Z4702,Z1164,Z1164⟩,⟨(R Z2024 u101 101),Z5615,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2835,(R (R Z6986 u89 89) u116 116),Z2835,Z2835⟩⟩,⟨⟨Z489,Z3874,Z7603,Z489⟩,⟨(R (R Z1354 u82 82) u89 89),Z4921,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2200,(R Z6077 u116 116),Z2200,Z2200⟩,⟨Z3054,(R (R Z7137 u37 37) u101 101),Z3054,Z3054⟩⟩,⟨⟨(R Z644 u9 9),Z4182,(R (R (R Z7770 u37 37) u101 101) u116 116),(R Z644 u9 9)⟩,⟨Z1489,Z5062,Z1489,Z1489⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R (R Z6606 u37 37) u101 101) u116 116),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3260,(R (R Z7269 u37 37) u101 101),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z159,Z3510,(R (R Z7402 u77 77) u82 82),Z159⟩,⟨Z1010,Z4506,Z1010,Z1010⟩,⟨(R Z1787 u33 33),Z5312,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2612 113),(R Z6835 u89 89),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z341,Z3708,(R Z7509 u82 82),Z341⟩,⟨Z1191,Z4746,Z1191,Z1191⟩,⟨(R u112 Z2058 112),Z5658,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),Z7034,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,Z3986,(R Z7636 u89 89),Z529⟩,⟨Z1383,Z4959,Z1383,Z1383⟩,⟨Z2227,(R Z6209 u116 116),Z2227,Z2227⟩,⟨Z3109,Z7167,Z3109,Z3109⟩⟩,⟨⟨(R Z720 u77 77),Z4246,(R (R (R Z7806 u37 37) u101 101) u116 116),(R Z720 u77 77)⟩,⟨(R u32 Z1532 32),Z5122,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),Z6718,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3323,(R (R (R Z7299 u37 37) u77 77) u101 101),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3542,(R Z7427 u77 77),(R u1 Z200 1)⟩,⟨Z1070,Z4574,Z1070,Z1070⟩,⟨(R Z1844 u34 34),Z5482,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6888,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z382,Z3762,(R Z7538 u82 82),Z382⟩,⟨(R u32 Z1216 32),Z4771,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,Z5736,Z2110,Z2110⟩,⟨Z2978,Z7066,Z2978,Z2978⟩⟩,⟨⟨(R Z560 u67 67),Z4050,(R Z7667 u116 116),(R Z560 u67 67)⟩,⟨(R u32 Z1414 32),Z4995,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),(R Z6349 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3157,(R Z7202 u82 82),Z3157,Z3157⟩⟩,⟨⟨(R Z773 u77 77),Z4310,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1574 32),Z5173,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R Z6749 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3385,(R (R Z7324 u37 37) u101 101),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z275,Z3596,(R (R (R Z7461 u37 37) u77 77) u101 101),Z275⟩,⟨(R u118 Z1125 118),Z4638,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5567,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2795,Z6916,Z2795,Z2795⟩⟩,⟨⟨Z459,Z3855,(R Z7561 u82 82),Z459⟩,⟨(R (R Z1276 u17 17) u57 57),Z4893,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2166,Z5841,Z2166,Z2166⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7093 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z605,Z4114,(R (R (R Z7708 u37 37) u89 89) u101 101),Z605⟩,⟨(R u96 Z1452 96),Z5034,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R Z6450 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3232,Z7234,Z3232,Z3232⟩⟩,⟨⟨(R u50 Z896 50),Z4378,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1606 96),Z5224,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),Z6775,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3432,(R Z7344 u89 89),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3465,Z7379,(R u1 Z90 1)⟩,⟨(R Z986 u67 67),Z4458,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u96 Z1655 96),Z5267,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),(R Z6812 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z316,Z3677,(R (R (R Z7493 u37 37) u82 82) u101 101),Z316⟩,⟨Z1173,Z4718,Z1173,Z1173⟩,⟨(R Z2029 u101 101),Z5630,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2839,Z7006,Z2839,Z2839⟩⟩,⟨⟨Z498,Z3878,(R (R Z7609 u37 37) u101 101),Z498⟩,⟨(R Z1359 u82 82),Z4926,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2208,(R Z6111 u77 77),Z2208,Z2208⟩,⟨Z3078,Z7143,Z3078,Z3078⟩⟩,⟨⟨Z678,Z4198,(R (R Z7775 u37 37) u101 101),Z678⟩,⟨(R (R Z1513 u77 77) u89 89),Z5067,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z6618 u37 37) u101 101),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7274,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z165,Z3517,(R (R Z7409 u77 77) u82 82),Z165⟩,⟨Z1023,Z4522,Z1023,Z1023⟩,⟨Z1797,Z5429,Z1797,Z1797⟩,⟨(R u113 Z2616 113),Z6853,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3716,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R Z348 u67 67)⟩,⟨Z1195,Z4751,Z1195,Z1195⟩,⟨(R u112 Z2067 112),Z5680,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),Z7049,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u9 9),Z4002,(R Z7641 u89 89),(R Z536 u9 9)⟩,⟨Z1396,Z4965,Z1396,Z1396⟩,⟨Z2231,Z6285,Z2231,Z2231⟩,⟨(R (R Z3130 u53 53) u57 57),Z7175,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z735,Z4262,(R (R Z7814 u37 37) u101 101),Z735⟩,⟨(R u96 Z1546 96),Z5136,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),Z6732,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,(R Z7307 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3559,(R Z7433 u77 77),(R u65 Z221 65)⟩,⟨Z1089,Z4590,Z1089,Z1089⟩,⟨Z1851,Z5492,Z1851,Z1851⟩,⟨(R u118 Z2762 118),(R Z6895 u116 116),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z389,Z3821,(R (R (R Z7543 u37 37) u82 82) u101 101),Z389⟩,⟨(R u96 Z1229 96),Z4778,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2133 u97 97),Z5745,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2988,(R (R Z7071 u77 77) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z565,Z4066,(R Z7676 u116 116),Z565⟩,⟨(R u32 Z1424 32),Z5004,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),(R (R Z6378 u82 82) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3180 u54 54),(R Z7208 u82 82),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4326,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),Z5183,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R Z6753 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,Z7329,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z282,Z3616,(R (R (R Z7466 u37 37) u77 77) u101 101),Z282⟩,⟨(R u118 Z1137 118),Z4654,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1977,Z5579,Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z6938 u37 37) u77 77) u101 101),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z474,Z3859,(R Z7572 u116 116),Z474⟩,⟨Z1307,Z4905,Z1307,Z1307⟩,⟨(R u98 Z2170 98),Z5852,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3031,(R Z7101 u116 116),Z3031,Z3031⟩⟩,⟨⟨Z616,Z4130,(R (R Z7712 u89 89) u116 116),Z616⟩,⟨Z1463,Z5040,Z1463,Z1463⟩,⟨Z2292,(R (R (R Z6501 u37 37) u89 89) u101 101),Z2292,Z2292⟩,⟨Z3236,(R Z7241 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z900,Z4394,Z900,Z900⟩,⟨(R u32 Z1630 32),Z5233,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2460 48),(R (R Z6787 u77 77) u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3437,(R Z7349 u89 89),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42130 ok42130)
