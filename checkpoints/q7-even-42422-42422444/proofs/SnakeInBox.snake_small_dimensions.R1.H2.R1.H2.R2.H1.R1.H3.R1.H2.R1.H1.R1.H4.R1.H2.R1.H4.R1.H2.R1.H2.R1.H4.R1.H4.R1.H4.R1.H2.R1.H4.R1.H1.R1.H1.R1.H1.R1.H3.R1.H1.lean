import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s39652 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3326251) (lf 108859033698324) (lf 2113540)) (node (lf 1342104577880981547) (lf 9371765728147973521432) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 2105533) (lf 8043708259921224646714) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 17248436274) (lf 1777825) (lf 1777825))) (node (node (lf 1215997190170869775) (lf 3473761) (lf 91269800181786) (lf 1215997190170869775)) (node (lf 11879702673) (lf 7527109337371195686940) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 725157614459142152) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846315699) (lf 135250735710316) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107194376) (lf 6198808649475800924176) (lf 765703203366191142) (lf 84628054252200188107194376)) (node (lf 135802102669479) (lf 8855364983772758523934) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 1157518572252381198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827377979451) (lf 1107962482066096140) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1318945) (lf 7895909108658213191704) (lf 111063962566726) (lf 1318945)) (node (lf 138001260109979) (lf 9298077843139431333934) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855771) (lf 1157536165243994138) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326211) (lf 7748398200965493506062) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1630375) (lf 3522871) (lf 6125057705276382412822) (lf 1630375)) (node (lf 59926403964965) (lf 7896134288639582126104) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023109831) (lf 9371864833728054919240) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 17248632906) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 3441009) (lf 1098962979259252762) (lf 26939175854093)) (node (lf 133603213615283) (lf 9371927859933582409756) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448525) (lf 945830694041690120) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576213) (lf 6051171642093026263048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120407194837147) (lf 7895918111459421437968) (lf 9224317884044176670758) (lf 120407194837147)) (node (lf 1515577) (lf 9371765736944066543656) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1157562552718147598) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034554964132026) (lf 801717706868277260) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3020201989) (lf 9297870665461944008728) (lf 135254024044626) (lf 3020201989)) (node (lf 4094009373) (lf 9371927869829187059758) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 945846092506480676) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 137448483930126) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13490069641) (lf 3293511) (lf 765694407407386646) (lf 13490069641)) (node (lf 846773498580074636) (lf 6641539521041959993372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 181425459019851) (lf 9298122896727891165262) (lf 181425459019851) (lf 181425459019851)) (node (lf 8389533805) (lf 17249026170) (lf 8389533805) (lf 8389533805))) (node (node (lf 15944596496389) (lf 3506553) (lf 9076563786369625047076) (lf 15944596496389)) (node (lf 101716973740197) (lf 7600842271570151194654) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410953392339) (lf 725164211797442572) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 9224119709167897591816) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 85837127537679366701088780) (lf 7895990169053459496976) (lf 891806191956049962) (lf 85837127537679366701088780)) (node (lf 12416622745) (lf 9371729710346070769708) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 17247862804) (lf 14564384921) (lf 14564384921)) (node (lf 69827243729007) (lf 1107962482066817036) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11745435815) (lf 9371702677753190219800) (lf 1126008766681956422) (lf 11745435815)) (node (lf 4228341791) (lf 9372026952319524274228) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 891803996489564198) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 1107967979624251412) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9887797121270329483268) (lf 3195219) (lf 9076689879462610255894) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 7527046286976412385308) (lf 105015105904783) (lf 105015105904783)) (node (lf 990906280989769868) (lf 9372026971011221946454) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648386740367253550) (lf 141300801044554) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 47832447000599) (lf 3383707) (lf 7748524313849688014884) (lf 47832447000599)) (node (lf 31339772698647) (lf 7527109338470707314718) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206611) (lf 141296640294924) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957162926262) (lf 9224263824355973709832) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 52231030431771) (lf 9371864802941729341456) (lf 11946262578) (lf 52231030431771)) (node (lf 94905178124558541550665770) (lf 7822230230848925761582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 141297311383574) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056889) (lf 6272631653468280750094) (lf 1056889) (lf 1056889))) (node (node (lf 97318121824421) (lf 9150368770466037219352) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325167) (lf 8043744286519220420662) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 11409825834) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 11408850964) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1409392645) (lf 3457325) (lf 1126010965704917012) (lf 1409392645)) (node (lf 102816082665643) (lf 8043618169236979400728) (lf 102816082665643) (lf 102816082665643)) (node (lf 1450145) (lf 8043735281518988918842) (lf 1450145) (lf 1450145)) (node (lf 1925351) (lf 1157540564901183538) (lf 1925351) (lf 1925351))) (node (node (lf 10671497359) (lf 3424613) (lf 9076563780872066908186) (lf 10671497359)) (node (lf 16174686381) (lf 8855274910680699322396) (lf 16174686381) (lf 16174686381)) (node (lf 936862535504150670) (lf 725162012505718792) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389599349) (lf 141303619682414) (lf 8389599349) (lf 8389599349))) (node (node (lf 7969822190145161576584) (lf 7600761199080276983824) (lf 108862791794726) (lf 7969822190145161576584)) (node (lf 100617327796375) (lf 8043735266125826129950) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 891801246435426318) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936701104186) (lf 90169349013516) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 270353) (lf 6420178589958019465240) (lf 134153707094086) (lf 270353)) (node (lf 9224227824150620029082) (lf 8043708253324154880046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1157559254988521498) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 7305712371992677990414) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541129293829) (lf 3522875) (lf 7453223278585886048278) (lf 22541129293829)) (node (lf 90673421238059478307602444) (lf 9371873814539030609944) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 8043708269816829296716) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081577) (lf 1056876) (lf 16712081577) (lf 16712081577))) (node (node (lf 82208726765350394861289480) (lf 3539313) (lf 9224480007033692536858) (lf 82208726765350394861289480)) (node (lf 133053122248883) (lf 6420223629252828135454) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432137) (lf 141296371859464) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 74774172827656) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119857371906203) (lf 9297870661063897497616) (lf 7305712387385840779306) (lf 119857371906203)) (node (lf 8120639543) (lf 9150485872852442087464) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 141298250317844) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084845) (lf 9396125708) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 98967590600869) (lf 6641584554839210524696) (lf 16509747308) (lf 98967590600869)) (node (lf 12685107373) (lf 9298276001523035996206) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 1157559255659610148) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 945833994456023054) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261243017) (lf 3162443) (lf 7453286328980669349910) (lf 110512261243017)) (node (lf 34637770743847) (lf 7600770212876601507868) (lf 34637770743847) (lf 34637770743847)) (node (lf 129207314800843) (lf 9298140911126400680014) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 1157540566243360838) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46730922074117) (lf 3219847) (lf 801730901007810596) (lf 46730922074117)) (node (lf 134702322573477) (lf 9150368773764572102686) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055269994707) (lf 747686058225090572) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672215) (lf 97865662087176) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 103914386186381) (lf 9297942718657935556624) (lf 909820590599782442) (lf 103914386186381)) (node (lf 16711622809) (lf 9297996777246626889772) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 747686058896179222) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 9224470992137856385036) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 127005875364007) (lf 7527046284777389129752) (lf 111058057265226) (lf 127005875364007)) (node (lf 8523341879) (lf 8043618185729653817398) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 91270270517286) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 11006148628) (lf 3195163) (lf 3195163)))) (node (node (node (lf 112711552868493) (lf 3342675) (lf 1107967979624955926) (lf 112711552868493)) (node (lf 855780697969082510) (lf 7600842270470639566876) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 44535523139655) (lf 9298239996915272777818) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 1157559258209747018) (lf 1974385) (lf 1974385))) (node (node (lf 1252047979033067543) (lf 3539327) (lf 9224281854147646013476) (lf 1252047979033067543)) (node (lf 65424633258023) (lf 8043618172535514284062) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155184308437) (lf 1157560353560641548) (lf 134155184308437) (lf 134155184308437)) (node (lf 113643749955258445950812216) (lf 1107960283043561480) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550798358) (lf 9371873810140984098832) (lf 137450899849266) (lf 86441664369572614550798358)) (node (lf 103916399648923) (lf 9150404811357684154414) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 1107974029086474262) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 7748371179367729233934) (lf 2105593) (lf 2105593))) (node (node (lf 12416524455) (lf 7379508360984463310872) (lf 12416524455) (lf 12416524455)) (node (lf 516145) (lf 9371909859828724056118) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 1157533967294447658) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227943) (lf 1098971775351734292) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1237129) (lf 3195187) (lf 135247849947156) (lf 1237129)) (node (lf 102266259734699) (lf 8043681219631762702360) (lf 102266259734699) (lf 102266259734699)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 958573) (lf 1157559256599134258) (lf 958573) (lf 958573))) (node (node (lf 113811198713999) (lf 3211631) (lf 115459056353306) (lf 113811198713999)) (node (lf 1466419) (lf 8043681221830785957916) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 747686057956655112) (lf 5436465229) (lf 5436465229)) (node (lf 8121131061) (lf 141304022384750) (lf 8121131061) (lf 8121131061))) (node (node (lf 50029859676187) (lf 6346391609265000529936) (lf 11140972582) (lf 50029859676187)) (node (lf 135802505322663) (lf 9298140884738121613342) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 945844441963970574) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067163867) (lf 7453232280287582666764) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1319057) (lf 7379409281792660979736) (lf 13556875338) (lf 1319057)) (node (lf 1548349) (lf 9371873826633658515502) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 1157562553523453978) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 9076599803072016171022) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 9224110709665224228886) (lf 22541666230281)) (node (lf 95119232770189) (lf 9371909843336049639448) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 9298140910026889052236) (lf 14564270279) (lf 14564270279)) (node (lf 136355549855912) (lf 16375513121) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 79724190736521) (lf 3277175) (lf 7748380198661611896868) (lf 79724190736521)) (node (lf 33538661834773) (lf 7379454321087469649950) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 1107974028146950152) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513849524) (lf 82472499068936) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1286173) (lf 8043537100045640073232) (lf 115460130095146) (lf 1286173)) (node (lf 3825541145) (lf 9371909852132142661672) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 141299189956628) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 137448349712396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 7527028270378879615000) (lf 16778215534) (lf 1368103)) (node (lf 12685058205) (lf 9371765743541136310324) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 765703206922960934) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 1107963581578461198) (lf 3277077) (lf 3277077)))) (node (node (node (lf 42332338626565) (lf 3293515) (lf 10067214358) (lf 42332338626565)) (node (lf 34637770711055) (lf 8855148809891132719132) (lf 34637770711055) (lf 34637770711055)) (node (lf 128657491869899) (lf 9372062995410194464846) (lf 128657491869899) (lf 128657491869899)) (node (lf 7315497005) (lf 141300532625478) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801122309) (lf 3342715) (lf 111061680865316) (lf 46732801122309)) (node (lf 9002857885867424759972) (lf 6862999530218191224862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 1157522970164740108) (lf 48933972369429) (lf 48933972369429)) (node (lf 135805995245751) (lf 115457848393736) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8117414157133615939724) (lf 9150404794865009737744) (lf 93465871220778) (lf 8117414157133615939724)) (node (lf 34638576115739) (lf 8855364991469339918380) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626206978123) (lf 801729254424723478) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204578693311) (lf 9529622542) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 26940786663461) (lf 6715398552731947221016) (lf 9224480033421971603530) (lf 26940786663461)) (node (lf 12819325111) (lf 7896125297933001785398) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 1157559255793827878) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 765703198936973332) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112161729937549) (lf 3424599) (lf 9224470997635414523926) (lf 112161729937549)) (node (lf 7583703087) (lf 6862999529118679597084) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 9372081028500401651824) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 141301337915474) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429708439) (lf 6715299469142098378768) (lf 1125990074984267812) (lf 14429708439)) (node (lf 65425170161687) (lf 9371783745845017919518) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106488855) (lf 141296773791758) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554777) (lf 639588120148426764) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 105014032031895) (lf 5829873772398985314328) (lf 891810590136778802) (lf 105014032031895)) (node (lf 105015911276715) (lf 8043618181331607306286) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 738678859909857306) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 9076536752677232869390) (lf 3195139) (lf 3195139))) (node (node (lf 101716168319113) (lf 7379517368183718068248) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564861) (lf 9298276005921082507318) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 141298653560874) (lf 2105567) (lf 2105567)) (node (lf 3408169) (lf 13288128532) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1368207) (lf 3326259) (lf 1126035154961088532) (lf 1368207)) (node (lf 1417261) (lf 9371846792941266337816) (lf 1417261) (lf 1417261)) (node (lf 179226167328839) (lf 9371927876426256826426) (lf 179226167328839) (lf 179226167328839)) (node (lf 2023655) (lf 13288874054) (lf 2023655) (lf 2023655))) (node (node (lf 113811198828687) (lf 3309935) (lf 135250265948186) (lf 113811198828687)) (node (lf 168229171789875) (lf 8043735265026314502172) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448841) (lf 17248092168) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1157562559697469558) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1270064574955225115) (lf 6862900443329807499280) (lf 7453376409769309945894) (lf 1270064574955225115)) (node (lf 9076653869361651925142) (lf 7600842277067709333544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 141296774529038) (lf 135804116066455) (lf 135804116066455)) (node (lf 138004481663163) (lf 9076563773175485513740) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 29139809902597) (lf 7895918115857467949080) (lf 137452510462026) (lf 29139809902597)) (node (lf 8389107771) (lf 9298122879135705120814) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 17248321572) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 9530343438) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098951421956) (lf 3547567) (lf 9224119716864478986262) (lf 9740061028098951421956)) (node (lf 846773498580123812) (lf 9372080980121890029592) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 50033081294923) (lf 9372081008709192351820) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 16510099574) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697043081) (lf 3408249) (lf 93469494558756) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 8043555122140730982430) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1522266157846528083) (lf 88520081440780) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511223) (lf 90169080578056) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537051025421) (lf 7895981161854204739600) (lf 135251339690026) (lf 33537051025421)) (node (lf 12416639145) (lf 7600842279266732589100) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 111061479538708) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 9076707888363561631756) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 161631296618535) (lf 8043537104443686584344) (lf 909835983762571334) (lf 161631296618535)) (node (lf 16980091037) (lf 9371864822732938641460) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 11140382753) (lf 8523604059) (lf 8523604059)) (node (lf 3277079) (lf 909809593067159572) (lf 3277079) (lf 3277079)))) (node (node (node (lf 42333143932933) (lf 3457357) (lf 137449020801046) (lf 42333143932933)) (node (lf 97318524510375) (lf 6862945485923151052828) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285802504204) (lf 9150566962934502342742) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574767) (lf 1126008769299300422) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182981059645553156100) (lf 3473789) (lf 134151425392676) (lf 10182981059645553156100)) (node (lf 1098981675520925860) (lf 8043600158137004769310) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400632852) (lf 891801246301208588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957968363734) (lf 135249057988616) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 34636696870935) (lf 7600959357463881646096) (lf 9224480015829785559082) (lf 34636696870935)) (node (lf 32439015923739) (lf 9371927868729675431980) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 1157533965952270358) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153061708849987774) (lf 82472901722126) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 31338833174537) (lf 7600842268271616311320) (lf 134148204118124) (lf 31338833174537)) (node (lf 12819292335) (lf 8855364996966898057270) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 1157562554328760358) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 91266713174036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 25840603766799) (lf 3318163) (lf 7748371185964799000602) (lf 25840603766799)) (node (lf 7583703081) (lf 7896026204447548293148) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330831) (lf 17247879201) (lf 61029271330831) (lf 61029271330831)) (node (lf 16846348531) (lf 1157560358258262098) (lf 16846348531) (lf 16846348531))) (node (node (lf 1253401) (lf 7895891089861657165840) (lf 9224480012531250675748) (lf 1253401)) (node (lf 101717107957927) (lf 7600977379558972555294) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 738678859104550926) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 765688905285664780) (lf 16712114361) (lf 16712114361))) (node (node (lf 8191075032088930599054) (lf 7379400274593406222360) (lf 97863917731890) (lf 8191075032088930599054)) (node (lf 138001528610987) (lf 9371783754641110941742) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003676356811) (lf 1157522971104264218) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260675) (lf 7453232281387094294542) (lf 3260675) (lf 3260675))) (node (node (lf 6789194545579406164104) (lf 7896026202248525037592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 2105535) (lf 8043699252721969889338) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 1157562554597195818) (lf 2105565) (lf 2105565)) (node (lf 3195179) (lf 901140) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 872488965) (lf 3375405) (lf 1126008766681628692) (lf 872488965)) (node (lf 163830319906859) (lf 7379535382582227583000) (lf 163830319906859) (lf 163830319906859)) (node (lf 1515697) (lf 8855364999165921312826) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 891810593559330866) (lf 2105553) (lf 2105553))) (node (node (lf 1216014782356914191) (lf 3490145) (lf 9224119719063502241818) (lf 1216014782356914191)) (node (lf 16174686383) (lf 7822257242551085383708) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 1157503178686709768) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 141303753916524) (lf 16309182643) (lf 16309182643))) (node (node (lf 828750302635278472) (lf 6420169578360718196752) (lf 9224137740059081523238) (lf 828750302635278472)) (node (lf 105015642841255) (lf 9150512888952648220702) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 1157522970298957838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727731871803) (lf 82472767504396) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270367) (lf 8043483061248158040088) (lf 115462009143366) (lf 270367)) (node (lf 138001260044443) (lf 9371864819434403758126) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407790235) (lf 1157540563290570778) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 765690009226657806) (lf 3350935) (lf 3350935)))) (node (node (node (lf 891803995751956616) (lf 3359035) (lf 6272631657866327261206) (lf 891803995751956616)) (node (lf 33538124898317) (lf 8043708241229526974488) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430101703) (lf 8043744296414825070664) (lf 14430101703) (lf 14430101703)) (node (lf 15503777959) (lf 14094180434) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 3457393) (lf 1107970178648211482) (lf 26939175854089)) (node (lf 133603213631667) (lf 9372026939125384740892) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 945844441561317384) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 78074452492296) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073885339) (lf 8043492064049366286352) (lf 91266847965222) (lf 120409073885339)) (node (lf 3825655861) (lf 8043618178033072422952) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 141297579147284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 108861046964236) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3557072901) (lf 9371657641756916432920) (lf 137453047332946) (lf 3557072901)) (node (lf 8389107757) (lf 9150666020136072118318) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 1157540563961659428) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 9224263827654508593166) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13490266249) (lf 3342663) (lf 9076563778673043652630) (lf 13490266249)) (node (lf 1433647) (lf 6715326497336932417564) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 9371909873022863589454) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194637) (lf 909835987185123398) (lf 7584194637) (lf 7584194637))) (node (node (lf 29139004497941) (lf 3539321) (lf 9224137738959569895460) (lf 29139004497941)) (node (lf 134702591025331) (lf 7895990176750040891422) (lf 134702591025331) (lf 134702591025331)) (node (lf 133605361377491) (lf 1157509776025010188) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537855774774) (lf 93467615510536) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 85837127663781805736280084) (lf 8043564121643404345360) (lf 891806192090267690) (lf 85837127663781805736280084)) (node (lf 16711622837) (lf 9371765739143089799212) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 141303619682324) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728991) (lf 1098955282677874700) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12282306727) (lf 6420241640352802766872) (lf 9076897071433748742214) (lf 12282306727)) (node (lf 8523341883) (lf 9372080995515052818484) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 1157533967026012198) (lf 6375989279) (lf 6375989279)) (node (lf 3473689) (lf 10334978068) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9887797121271134789636) (lf 3227987) (lf 9076707893861119770646) (lf 9887797121271134789636)) (node (lf 7010555477762724118670) (lf 8043555121041219354652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280989769868) (lf 9298276023513268551766) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648379043718479918) (lf 111058056986657) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47832447049751) (lf 3441023) (lf 7748542328248197529636) (lf 47832447049751)) (node (lf 65424767508519) (lf 7600896314765679738910) (lf 65424767508519) (lf 65424767508519)) (node (lf 120960776315090) (lf 141296640311308) (lf 120960776315090) (lf 120960776315090)) (node (lf 9372058511608756486326) (lf 909801898767892488) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 34636696838159) (lf 7896134284241535614992) (lf 11946278962) (lf 34636696838159)) (node (lf 94905178124558541550665754) (lf 6863008546213539004462) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 141297311399958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056881) (lf 6567779558648170446862) (lf 1056881) (lf 1056881))) (node (node (lf 101716168335525) (lf 9297942723055982067736) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325151) (lf 8855401025763917086774) (lf 17114325151) (lf 17114325151)) (node (lf 1056861) (lf 11409563690) (lf 1056861) (lf 1056861)) (node (lf 3309861) (lf 909820588183601172) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 2483134469) (lf 3506477) (lf 115456103563284) (lf 2483134469)) (node (lf 129204361732267) (lf 7600959361861928157208) (lf 129204361732267) (lf 129204361732267)) (node (lf 2105521) (lf 8043744288718243676218) (lf 2105521) (lf 2105521)) (node (lf 1990887) (lf 97867340283954) (lf 1990887) (lf 1990887))) (node (node (lf 11745239183) (lf 3539301) (lf 97866870046746) (lf 11745239183)) (node (lf 11879653521) (lf 9150422815860589019164) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378728590) (lf 1157507576733286408) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727597867093) (lf 135250735710318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878685320454280) (lf 7895909104260166680592) (lf 111061815083046) (lf 972878685320454280)) (node (lf 135801968418983) (lf 8043744273325080887326) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 1157533965415399438) (lf 135804250415255) (lf 135804250415255)) (node (lf 1702428837122097210) (lf 7453223273088327909388) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319071) (lf 6641539518842936737816) (lf 135253218738246) (lf 1319071)) (node (lf 9224227824150619963546) (lf 8855364992568851546158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 1107974029354909722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 7453286324582622838798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133315338245) (lf 3350935) (lf 7748371183765775745046) (lf 40133315338245)) (node (lf 97318390292645) (lf 7896161310237346398232) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964745) (lf 8855365009061525962828) (lf 48933166964745) (lf 48933166964745)) (node (lf 16174882985) (lf 2105452) (lf 16174882985) (lf 16174882985))) (node (node (lf 82209907429036952849072140) (lf 3342709) (lf 91270471270436) (lf 82209907429036952849072140)) (node (lf 133053390684339) (lf 6641584558137745408030) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948557) (lf 88519813742600) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863572) (lf 1107960283042840584) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 981886983952629915) (lf 9371657637358869921808) (lf 7453286339975785627690) (lf 981886983952629915)) (node (lf 3825639465) (lf 9298059825442386935848) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 91270269943828) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084797) (lf 9396142092) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11544101029) (lf 6715371531134182948888) (lf 16778215532) (lf 11544101029)) (node (lf 12685107357) (lf 9372062977818008420398) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 1107975679092113444) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 78072708431886) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812294652559497) (lf 3195211) (lf 108861718052886) (lf 900812294652559497)) (node (lf 25841409253391) (lf 7822131141761518780444) (lf 25841409253391) (lf 25841409253391)) (node (lf 119860593524939) (lf 9371927887421373104206) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129722466349) (lf 108862456561734) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 3244411) (lf 9076599815166644076580) (lf 46732801155093)) (node (lf 134702591025317) (lf 9297942726354516951070) (lf 134702591025317) (lf 134702591025317)) (node (lf 133055538430163) (lf 1157516373094875148) (lf 133055538430163) (lf 133055538430163)) (node (lf 140204444672183) (lf 7453286321284087955464) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121506572230797) (lf 9371729694952907980816) (lf 9076707904856236048426) (lf 121506572230797)) (node (lf 1531963) (lf 7600977387255553949740) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1157516373765963798) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 9224479999337111142412) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15503581351) (lf 7600833261072361553944) (lf 1098989367538319434) (lf 15503581351)) (node (lf 4228243487) (lf 8855274924974350483510) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 141298385125414) (lf 17114587355) (lf 17114587355)) (node (lf 3244315) (lf 90167335747604) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112711552966797) (lf 3391829) (lf 1125982378402873366) (lf 112711552966797)) (node (lf 855780697969049742) (lf 7895990175650529263644) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523106831) (lf 9372026973210245202010) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577380161132323012656) (lf 1157560357721391178) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1252047979033116695) (lf 5756068777307456864272) (lf 9002956954059747770404) (lf 1252047979033116695)) (node (lf 65424633258007) (lf 8855274911780210950174) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 1125988426924900364) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259286072) (lf 6272532573176966791180) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 86441664369572614550798350) (lf 8043744265628499492880) (lf 7453376416366379712562) (lf 86441664369572614550798350)) (node (lf 138001394393267) (lf 7527109347266800336942) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 1157560354231730198) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 738668411462385678) (lf 2105585) (lf 2105585))) (node (node (lf 11342766217) (lf 7600869289869380583448) (lf 11342766217) (lf 11342766217)) (node (lf 499769) (lf 9150666024534118629430) (lf 499769) (lf 499769)) (node (lf 1827037) (lf 1157536166317735978) (lf 1827037) (lf 1827037)) (node (lf 3260711) (lf 1125993373518610452) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1368201) (lf 3227955) (lf 134148204118036) (lf 1368201)) (node (lf 128654538801323) (lf 8855337958876459368472) (lf 128654538801323) (lf 128654538801323)) (node (lf 47834058006599) (lf 8855419042361449857082) (lf 47834058006599) (lf 47834058006599)) (node (lf 892965) (lf 1107983375673507890) (lf 892965) (lf 892965))) (node (node (lf 11745353871) (lf 3244399) (lf 10335649818) (lf 11745353871)) (node (lf 32439284441139) (lf 7600977378459460927516) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 765700456466169864) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 1157560360539963508) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738724379) (lf 6420178585559972954128) (lf 134151559610406) (lf 50031738724379)) (node (lf 135802505322647) (lf 9371927861033094037534) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164807) (lf 1157540562485264398) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578791643) (lf 93467883945996) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1351717) (lf 7526983234382605828120) (lf 13556891722) (lf 1351717)) (node (lf 4094124085) (lf 9371900848231422787630) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 1157516374705487908) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 108861181181966) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 91269531746326) (lf 40133852274697)) (node (lf 103915460059277) (lf 9298140881439586730008) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399305) (lf 9371927886321861476428) (lf 14027399305) (lf 14027399305)) (node (lf 131956832010408) (lf 16375881844) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 97316511015053) (lf 3309943) (lf 9002758795676143108132) (lf 97316511015053)) (node (lf 29140480991253) (lf 8043537107742221467678) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 1125988426656464904) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982617780) (lf 7305586267904576503816) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 15944730714125) (lf 6420241635954756255760) (lf 11409391658) (lf 15944730714125)) (node (lf 8120639529) (lf 9372026945722454507560) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 1318932) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 7748542315054057996300) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 30239724216359) (lf 7600815246673852039192) (lf 135256305746036) (lf 30239724216359)) (node (lf 16980091061) (lf 8043618184630142189620) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1157518573862993958) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 801723200399654932) (lf 3326229) (lf 3326229)))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 10067230742) (lf 24740957921293)) (node (lf 61026049777679) (lf 9150296715071022415900) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1157559257941311558) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182836931263069331460) (lf 3391869) (lf 115459727441956) (lf 10182836931263069331460)) (node (lf 1098981675520925874) (lf 7896017198347805163550) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51132995624981) (lf 9395511308) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310323415) (lf 9127690248) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 990895282853224588) (lf 9371765723749927010320) (lf 1107978974741250090) (lf 990895282853224588)) (node (lf 67624193450035) (lf 9371873825534146887724) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626341195859) (lf 1157522970835828758) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153061709118619870) (lf 1098956382188765198) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 31338833174565) (lf 6862972505321892069400) (lf 115456103776338) (lf 31338833174565)) (node (lf 12819325103) (lf 9371864823832450269238) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 1107976778603741222) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 801731996492808212) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112161730035853) (lf 3359067) (lf 6125057707475405668378) (lf 112161730035853)) (node (lf 3288702993) (lf 8043591149838238384156) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 9372081032898448162936) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 141301337931858) (lf 16846332147) (lf 16846332147))) (node (node (lf 118209782210711) (lf 6862873421732043227152) (lf 1107975676206366756) (lf 118209782210711)) (node (lf 65424633159703) (lf 7600959365160463040542) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470535) (lf 1157507577135939598) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130777) (lf 9076437672385918910476) (lf 16712130777) (lf 16712130777))) (node (node (lf 105014032031887) (lf 6198808653873847435288) (lf 909824988512075826) (lf 105014032031887)) (node (lf 105015911276699) (lf 8855274920576303972398) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 747686059164614682) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 9224110705267177717774) (lf 3219847) (lf 3219847))) (node (node (lf 12416524453) (lf 7527091320773662916632) (lf 12416524453) (lf 12416524453)) (node (lf 1564857) (lf 9372062982216054931510) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 141298653577258) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 13556596756) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1630351) (lf 3391797) (lf 84672461881366) (lf 1630351)) (node (lf 26941055131661) (lf 7600977376260437671960) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211393167559) (lf 9298239979323086733370) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892551) (lf 13556596769) (lf 1892551) (lf 1892551))) (node (node (lf 927837191354318991) (lf 3342703) (lf 137449289236506) (lf 927837191354318991)) (node (lf 168229171806259) (lf 8855419025868775440412) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965257) (lf 891801246032773128) (lf 7583965257) (lf 7583965257)) (node (lf 7852433461) (lf 630578715964833800) (lf 7852433461) (lf 7852433461))) (node (node (lf 1270064576834273307) (lf 7379409277394614468624) (lf 891803993067012134) (lf 1270064576834273307)) (node (lf 9076626847213796245654) (lf 7379508369780556333096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 1107974028549603342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034555501134042) (lf 97865930522636) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3557105701) (lf 8043492068447412797464) (lf 14093746258) (lf 3557105701)) (node (lf 4094074925) (lf 9371909855430677545006) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 891802896977936420) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 9530359822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143287027277828) (lf 3211591) (lf 6567806584643981230102) (lf 9740205143287027277828)) (node (lf 792728653582860428) (lf 6198817663272125448220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1486237360290627659) (lf 8043744299713359953998) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846250155) (lf 16509837430) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 7305676355290286866468) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 6715398556030482104350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 185823237144659) (lf 76974471151628) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440148023) (lf 9224110701968642834440) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069837) (lf 8043555114444149587984) (lf 137450362978346) (lf 51129237069837)) (node (lf 12416639129) (lf 7895990184446622285868) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 141300800765972) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606779068) (lf 945832894944395276) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 161631833489447) (lf 8855193843688383250456) (lf 9224317901636362715206) (lf 161631833489447)) (node (lf 1564735) (lf 9298086853637220974644) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 11141390374) (lf 6376087583) (lf 6376087583)) (node (lf 3293463) (lf 945838390622994452) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 891795196839772182) (lf 42334217805837)) (node (lf 97318524510351) (lf 7379454319987958022172) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 9298140915524447191126) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 1157562556476244038) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 3506557) (lf 135250937036836) (lf 1237015)) (node (lf 1499191) (lf 9150404802561591132190) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 909815644810723340) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372063017957968363702) (lf 137448081276936) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 52228882915351) (lf 7896107262643771342864) (lf 108863597101106) (lf 52228882915351)) (node (lf 67623924949035) (lf 9372026947921477763116) (lf 67623924949035) (lf 67623924949035)) (node (lf 50033349713947) (lf 1157536164975558678) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 9224047654872394416142) (lf 2105473) (lf 2105473))) (node (node (lf 10920724719606218145828) (lf 7822203197156533583896) (lf 135247849963628) (lf 10920724719606218145828)) (node (lf 12819292319) (lf 9150512902146787754038) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 801734202965245994) (lf 778333) (lf 778333)) (node (lf 3359007) (lf 91266847391764) (lf 3359007) (lf 3359007)))) (node (node (node (lf 43432789811215) (lf 3375457) (lf 738675008666370074) (lf 43432789811215)) (node (lf 7583703057) (lf 8043600157037493141532) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465414) (lf 137449759055994) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880275) (lf 1157562557281550418) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 8043465042451602014224) (lf 93469628776486) (lf 13745439023113)) (node (lf 101717107957911) (lf 9371864810638310735902) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 747686058359308302) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 801717702841499660) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843104918) (lf 7526974227183351070744) (lf 1107983372787744818) (lf 8191210140627843104918)) (node (lf 138001528610971) (lf 7600959373956556062766) (lf 138001528610971) (lf 138001528610971)) (node (lf 122610245001371) (lf 10805788698) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 747675610851360782) (lf 3285391) (lf 3285391))) (node (node (lf 1400875) (lf 8043600154838469885976) (lf 1400875) (lf 1400875)) (node (lf 1548473) (lf 9298077849736501100602) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 11945787425) (lf 1810593) (lf 1810593)) (node (lf 3244331) (lf 16375513108) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1409359877) (lf 3391789) (lf 111058056986644) (lf 1409359877)) (node (lf 163831125213227) (lf 7600896311467144855576) (lf 163831125213227) (lf 163831125213227)) (node (lf 1515681) (lf 9298086856935755857978) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 1157533967831318578) (lf 1712289) (lf 1712289))) (node (node (lf 1216014783430656015) (lf 3514795) (lf 93468823470106) (lf 1216014783430656015)) (node (lf 11879686313) (lf 7896044218846057807900) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728646) (lf 88519813005320) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9224480056519836713138) (lf 137449758998636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972865490711134344) (lf 6715317483540607893520) (lf 97867675353126) (lf 972865490711134344)) (node (lf 105015642841239) (lf 9298086841542593069086) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 10805690382) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 675616917301673996) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270365) (lf 6198817661073102192664) (lf 13288439878) (lf 270365)) (node (lf 7010609527555859234970) (lf 7822347324439237607470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 141297579819034) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 9076563774274997141518) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 3473723) (lf 6567779563046216957974) (lf 1122313)) (node (lf 59926403964941) (lf 9150512885654113337368) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035945575865450695) (lf 9372026963314640552008) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15503794345) (lf 884769) (lf 15503794345) (lf 15503794345))) (node (node (lf 44531361898505) (lf 3482023) (lf 1125984577426128922) (lf 44531361898505)) (node (lf 102266796671155) (lf 9372080982320913285148) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 945830697196208136) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 765686706262409224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073901723) (lf 8855148803294062952464) (lf 1125991174495911974) (lf 120409073901723)) (node (lf 3825655849) (lf 7822320299542938452008) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 90170758299668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372076526007534436538) (lf 111060070252556) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10773132750418941878276) (lf 6346436649659320827928) (lf 901228) (lf 10773132750418941878276)) (node (lf 8389107741) (lf 9298239972726016966702) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 141298250907684) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 909805197302775822) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110511187435657) (lf 3375433) (lf 9224137731262988501014) (lf 110511187435657)) (node (lf 26941189349415) (lf 6862900449926877265948) (lf 26941189349415) (lf 26941189349415)) (node (lf 129206509478091) (lf 8855419053356566134862) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194605) (lf 1157536168196784198) (lf 7584194605) (lf 7584194605))) (node (node (lf 46731190542357) (lf 3187075) (lf 97867541135396) (lf 46731190542357)) (node (lf 103915996995749) (lf 8043564129339985739806) (lf 103915996995749) (lf 103915996995749)) (node (lf 1089990970954121427) (lf 738678858970333196) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672243) (lf 7748398197666958622728) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85837127663781805736280076) (lf 8855220860888101011472) (lf 9002902914162754109482) (lf 85837127663781805736280076)) (node (lf 12416524441) (lf 7527109346167288709164) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 141303753916436) (lf 16711885013) (lf 16711885013)) (node (lf 69827243728959) (lf 1107962482066833420) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 15503532199) (lf 6862963498122637312024) (lf 945866979670638666) (lf 15503532199)) (node (lf 4228309039) (lf 7600896327959819272246) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 1157536166049300518) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 747687700647411732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 95118293082253) (lf 3277139) (lf 9224281846451064619030) (lf 95118293082253)) (node (lf 855780697969082534) (lf 6862972507520915324956) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 120960239378572) (lf 9372062999808240975958) (lf 120960239378572) (lf 120960239378572)) (node (lf 13503584177088541343790) (lf 111061479833674) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1252030385236410391) (lf 3473791) (lf 909817292064899108) (lf 1252030385236410391)) (node (lf 34638307680295) (lf 7822257243650597011486) (lf 34638307680295) (lf 34638307680295)) (node (lf 134154915848402) (lf 1157559254048997388) (lf 134154915848402) (lf 134154915848402)) (node (lf 2039929) (lf 9076707886164538376200) (lf 2039929) (lf 2039929))) (node (node (lf 52228882882575) (lf 8043708236831480463376) (lf 134152364916786) (lf 52228882882575)) (node (lf 94905178124558541550600218) (lf 7600878309163263246382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 1098966829831716886) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105599) (lf 90169483231246) (lf 2105599) (lf 2105599))) (node (node (lf 11342766245) (lf 9371729699350954491928) (lf 11342766245) (lf 11342766245)) (node (lf 9371806279240076607646) (lf 9150548930943806783542) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056857) (lf 17248370730) (lf 1056857) (lf 1056857)) (node (lf 3162407) (lf 93465736462356) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 2483200005) (lf 3359023) (lf 1126015363751493652) (lf 2483200005)) (node (lf 129205167038635) (lf 7822320290746845429784) (lf 129205167038635) (lf 129205167038635)) (node (lf 2105505) (lf 9150548933142830039098) (lf 2105505) (lf 2105505)) (node (lf 1990891) (lf 141299190431794) (lf 1990891) (lf 1990891))) (node (node (lf 13892722831) (lf 3178861) (lf 108861986488346) (lf 13892722831)) (node (lf 16174686377) (lf 9297996768450533867548) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378695822) (lf 725164211529007112) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727597867061) (lf 141303753916526) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 8043483056850111528976) (lf 115459861659686) (lf 1269787)) (node (lf 135801968418967) (lf 8855419026968287068190) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976631495) (lf 909815644944941070) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936633724986) (lf 9224110704167666089996) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1319069) (lf 6715326495137909162008) (lf 137452242026566) (lf 1319069)) (node (lf 9224218816401005428890) (lf 9150512897748741242926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 1157560354500165658) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 801718806245687310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164741) (lf 3375425) (lf 738672809643114518) (lf 22541666164741)) (node (lf 97318390292621) (lf 8043744270026546003992) (lf 97318390292621) (lf 97318390292621)) (node (lf 1477229061658451976) (lf 9298086866831360507980) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16711753897) (lf 1319022) (lf 16711753897) (lf 16711753897))) (node (node (lf 82209907429036952849072136) (lf 3211639) (lf 7305658340891777351716) (lf 82209907429036952849072136)) (node (lf 133053390700723) (lf 6715371534432717832222) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432081) (lf 141296371875848) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863540) (lf 6051207670890045292552) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 119859250954395) (lf 6862945479326081286160) (lf 108863060230186) (lf 119859250954395)) (node (lf 3825639449) (lf 9371864816135868874792) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 93469293232148) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 134149814779916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12080971941) (lf 6862945483724127797272) (lf 16375513198) (lf 12080971941)) (node (lf 16980091067) (lf 9372080992216517935150) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 1157560355171254308) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 1107963581578444814) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1155085) (lf 3244363) (lf 111060741341206) (lf 1155085)) (node (lf 61026049810471) (lf 7895918118056491204636) (lf 61026049810471) (lf 61026049810471)) (node (lf 128656686547147) (lf 9298239990318203011150) (lf 128656686547147) (lf 128656686547147)) (node (lf 8389501005) (lf 141300532609094) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004465157) (lf 3277179) (lf 9224173767756588924964) (lf 29139004465157)) (node (lf 134702859460773) (lf 9371729702649489375262) (lf 134702859460773) (lf 134702859460773)) (node (lf 133055538446547) (lf 765700456734605324) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775308983) (lf 108860778528776) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 846764701413228684) (lf 7527091316375616405520) (lf 9224281857446180896810) (lf 846764701413228684)) (node (lf 33539064487979) (lf 8043699245025388494892) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711884953) (lf 765700457405693974) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 738668406630416398) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1035927981531660455) (lf 7895981166252251250712) (lf 1107996566927278154) (lf 1035927981531660455)) (node (lf 8523341871) (lf 9297996782744185028662) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 91270270533670) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 1107975676205760532) (lf 3277083) (lf 3277083)))) (node (node (node (lf 94568470151309) (lf 3424597) (lf 1098960780236013590) (lf 94568470151309)) (node (lf 855780147877691534) (lf 8855220867485170778140) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806735) (lf 9372063002007264231514) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577380161132188794928) (lf 1126010968322555978) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118209782161559) (lf 5829855753602429288464) (lf 9076743930354720194596) (lf 118209782161559)) (node (lf 34638307581975) (lf 9150422816960100646942) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 1157562552583929868) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710125068344) (lf 6567680478356856487948) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 86441664369572614550765582) (lf 9372026932528314974224) (lf 7748524321546269409330) (lf 86441664369572614550765582)) (node (lf 103916399583387) (lf 7600896323561772761134) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 1125988427595989014) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 738668411596603406) (lf 3162371) (lf 3162371))) (node (node (lf 97318121808009) (lf 7896017195049270280216) (lf 97318121808009) (lf 97318121808009)) (node (lf 1056829) (lf 9298239977124063477814) (lf 1056829) (lf 1056829)) (node (lf 1827033) (lf 945849388893880362) (lf 1827033) (lf 1827033)) (node (lf 3309863) (lf 11945787412) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1630345) (lf 3277107) (lf 135247849963540) (lf 1630345)) (node (lf 128655344107691) (lf 9150485864056349065240) (lf 128655344107691) (lf 128655344107691)) (node (lf 179225630408775) (lf 9150566947541339553850) (lf 179225630408775) (lf 179225630408775)) (node (lf 958501) (lf 1157560356110778418) (lf 958501) (lf 958501))) (node (node (lf 13892837519) (lf 3260783) (lf 10335666202) (lf 13892837519)) (node (lf 1378133375436881971) (lf 9371864809538799108124) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 801729253485199368) (lf 7583965263) (lf 7583965263)) (node (lf 8389566549) (lf 1157562559563251828) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738740763) (lf 6641539514444890226704) (lf 135251071254566) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 9372026940224896368670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 141296774512654) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578791611) (lf 7748398199865981878284) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 24741763391493) (lf 7600770210677578252312) (lf 134153975529546) (lf 24741763391493)) (node (lf 4094124077) (lf 8855401021365870575662) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 1157518573728776228) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 111060204470286) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 7453232285785140805654) (lf 40134926016521)) (node (lf 97318390243469) (lf 9372026936926361485336) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819656) (lf 9372026965513663807564) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136354878521512) (lf 17248977012) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 114908697059469) (lf 3342711) (lf 9076545771971115532324) (lf 114908697059469)) (node (lf 64324987412517) (lf 6862963501421172195358) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 725157614727577612) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 84671522357256) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 6862963493724590800912) (lf 11409408042) (lf 33537051025429)) (node (lf 8120639513) (lf 9372080988917983051816) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 2105364) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792886373586534460) (lf 909804097791148044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1324087980348211239) (lf 7822176175558769311768) (lf 137455329034356) (lf 1324087980348211239)) (node (lf 12684992669) (lf 9150422829054728552500) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 801732003941990438) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 10066509844) (lf 3211543) (lf 3211543)))) (node (node (node (lf 42333143965709) (lf 3375437) (lf 134150485868566) (lf 42333143965709)) (node (lf 61027123585039) (lf 9297870667660967264284) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928551710733) (lf 9372026969911710318676) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314162220) (lf 1107994370789785670) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 10182981046451145187332) (lf 3416479) (lf 11006738468) (lf 10182981046451145187332)) (node (lf 1098979476296319140) (lf 8043591150937750011934) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135158293) (lf 10805673996) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310323383) (lf 9127706632) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 7896044212248988041232) (lf 1125993373519167530) (lf 1302559)) (node (lf 67624193450027) (lf 8855419034664868462636) (lf 67624193450027) (lf 67624193450027)) (node (lf 52232909905947) (lf 10805755926) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099733975230) (lf 6051207674188580175886) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 22542605918217) (lf 7379481339386699038744) (lf 1098993765584846930) (lf 22542605918217)) (node (lf 12819325087) (lf 7896134305132256542774) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 1157560355305472038) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 11140382740) (lf 3440925) (lf 3440925)))) (node (node (node (lf 918828892453732493) (lf 3473755) (lf 90170288537626) (lf 918828892453732493)) (node (lf 7583703085) (lf 6863008536317934354460) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 10805583892) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662547) (lf 1157559258746617938) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 7526956208386795044880) (lf 1125990074984284196) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 7896107270340352737310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641470487) (lf 725164211931660302) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130745) (lf 738667307118788620) (lf 16712130745) (lf 16712130745))) (node (node (lf 122608365592731) (lf 6420169582758764707864) (lf 909824988646293554) (lf 122608365592731)) (node (lf 138001528610995) (lf 9150422825756193669166) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003676356819) (lf 1157516374034399258) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227907) (lf 91268994875406) (lf 3227907) (lf 3227907))) (node (node (lf 11342749833) (lf 7600878297068635340824) (lf 11342749833) (lf 11342749833)) (node (lf 1564849) (lf 9372080996614564446262) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 1157559256062263338) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 14093533204) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1368215) (lf 3424565) (lf 693636813235109910) (lf 1368215)) (node (lf 33538124898341) (lf 9371864807339775852568) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 9372026955618059157562) (lf 13893181639) (lf 13893181639)) (node (lf 1892519) (lf 13557309514) (lf 1892519) (lf 1892519))) (node (node (lf 1187857) (lf 3375473) (lf 891797395863027738) (lf 1187857)) (node (lf 102816619602099) (lf 9150566931048665137180) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436416017) (lf 1157533965012746248) (lf 5436416017) (lf 5436416017)) (node (lf 13724936103172250435636) (lf 76974940848136) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 1270064576834289691) (lf 7526983229984559317008) (lf 909818391576526886) (lf 1270064576834289691)) (node (lf 9076653869361651826838) (lf 7379517376979811090472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1157560353694859278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034555501134010) (lf 7305712370893166362636) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 2751766533) (lf 8855148807692109463576) (lf 14093762642) (lf 2751766533)) (node (lf 4094074909) (lf 8855419035764380090414) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 1157533966891794468) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 134149948997646) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152083120300036) (lf 3227975) (lf 93468555034646) (lf 9740205152083120300036)) (node (lf 846773498580123788) (lf 6346391615862070296604) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 181424653697099) (lf 8855401038958056620110) (lf 181424653697099) (lf 181424653697099)) (node (lf 15772246187) (lf 17248993398) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7453250307880231714852) (lf 7674638256168252850312)) (node (lf 93091568025198314593337364) (lf 6862972508620426952734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 185823505580115) (lf 141296639574028) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826975031351) (lf 91268592222216) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 51129237020685) (lf 7379481334988652527632) (lf 7453376411968333201450) (lf 51129237020685)) (node (lf 16711622839) (lf 8855220876281263800364) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 115459526115348) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204125884) (lf 9224317869750525509644) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 161631833538599) (lf 9150341748868272947224) (lf 108859034009670) (lf 161631833538599)) (node (lf 4228341815) (lf 9371873829932193398836) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 11141128230) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 82470754238484) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9887652997286160605188) (lf 3359055) (lf 891795196973989910) (lf 9887652997286160605188)) (node (lf 105015105904807) (lf 8043537106642709839900) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793849485) (lf 9371927891819419615318) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438094895) (lf 945866983227408458) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650343447) (lf 3539325) (lf 137449960325156) (lf 30238650343447)) (node (lf 31339772796967) (lf 9371765731446508404766) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230484) (lf 945844441829752844) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9372063017957968232630) (lf 7453376393276635529224) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 34636696870927) (lf 7600977371862391160848) (lf 111062620389426) (lf 34636696870927)) (node (lf 67623924949019) (lf 9372080991117006307372) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 1157540563022135318) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056895) (lf 84671925010446) (lf 1056895) (lf 1056895))) (node (node (lf 10920724719606218145800) (lf 7895990173451506008088) (lf 1126034055449444462) (lf 10920724719606218145800)) (node (lf 17114325175) (lf 9298086854736732602422) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 1157522972178006058) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 1098969576328445972) (lf 3490079) (lf 3490079)))) (node (node (node (lf 43433863553039) (lf 3408225) (lf 9076536759274302636058) (lf 43433863553039)) (node (lf 11879702701) (lf 9371765730346996776988) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465358) (lf 725156514947497992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 17247879276) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107210772) (lf 9371630615761105649680) (lf 7305676356389798494246) (lf 84628054252200188107210772)) (node (lf 135802102669491) (lf 7896134291938117009438) (lf 135802102669491) (lf 135802102669491)) (node (lf 65427317907479) (lf 1157516373229092878) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056315) (lf 9395404812) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 7600761203478323494936) (lf 1125997771565662258) (lf 8191210140627843104910)) (node (lf 102816351084699) (lf 7600977388355065577518) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855819) (lf 891801247240732698) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 6567806580245934718990) (lf 3293443) (lf 3293443))) (node (node (lf 32438747504683) (lf 9150404799263056248856) (lf 32438747504683) (lf 32438747504683)) (node (lf 1548465) (lf 9371864826031473524794) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 11946696754) (lf 1777873) (lf 1777873)) (node (lf 3260715) (lf 16509747220) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 2483101701) (lf 3440941) (lf 1098989367538040852) (lf 2483101701)) (node (lf 163831125229611) (lf 7896044216647034552344) (lf 163831125229611) (lf 163831125229611)) (node (lf 2105529) (lf 9371873833230728282170) (lf 2105529) (lf 2105529)) (node (lf 9445732885817342951584) (lf 1157536166854606898) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1216014783430770703) (lf 3539297) (lf 9002776804577094483994) (lf 1216014783430770703)) (node (lf 11879686289) (lf 8043618171436002656284) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 141296371138568) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 141304022384748) (lf 2007157) (lf 2007157))) (node (node (lf 972878685320454294) (lf 6862891436130552741904) (lf 7453286337776762372134) (lf 972878685320454294)) (node (lf 135802505322675) (lf 9371873817837565493278) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804250415315) (lf 17248141326) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104218) (lf 84671790792716) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 270361) (lf 6346391613663047041048) (lf 13288456262) (lf 270361)) (node (lf 9224227824150620029098) (lf 7896134300734210031662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 141297579835418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3449251) (lf 97866064740366) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271621) (lf 3506491) (lf 90170020102166) (lf 13745036271621)) (node (lf 90671650296583557193433100) (lf 9298086838244058185752) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 9372081006510169096264) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 1319020) (lf 16712081609) (lf 16712081609))) (node (node (lf 44531361882121) (lf 3506545) (lf 1098962979259269146) (lf 44531361882121)) (node (lf 1089973376620331187) (lf 6346436652957855711262) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448465) (lf 88519813726216) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 9126969352) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102265185861787) (lf 9150296708473952649232) (lf 97867943788586) (lf 102265185861787)) (node (lf 3825655833) (lf 7896107275837910876200) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 90168610816020) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 115458116829196) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 6420223625954293252120) (lf 16375513196) (lf 99517413531813)) (node (lf 12685107381) (lf 9372026949020989390894) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 141298250924068) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 945833994321805326) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261177481) (lf 3539273) (lf 97866601611286) (lf 110512261177481)) (node (lf 26941189316623) (lf 7526983236581629083676) (lf 26941189316623) (lf 26941189316623)) (node (lf 129207314784459) (lf 9150566958536455831630) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 945864784204152902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29138736029701) (lf 3195259) (lf 7453286336677250744356) (lf 29138736029701)) (node (lf 134702859460787) (lf 8855220868584682405918) (lf 134702859460787) (lf 134702859460787)) (node (lf 119861130461395) (lf 1157515273583230988) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775538391) (lf 765686710825992200) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85837127663781805736230924) (lf 9150368766067990708240) (lf 7748542331546732412970) (lf 85837127663781805736230924)) (node (lf 16711622825) (lf 8043618180232095678508) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1157509776696098838) (lf 14564368537) (lf 14564368537)) (node (lf 69826975227999) (lf 1125976880844750860) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282355879) (lf 7379472332187444281368) (lf 9224317903835385970762) (lf 12282355879)) (node (lf 4228309023) (lf 7896044233139708969014) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 1157540564095877158) (lf 14967070935) (lf 14967070935)) (node (lf 3522841) (lf 801730896981164052) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112710479126669) (lf 3293523) (lf 82470754942998) (lf 112710479126669)) (node (lf 792729753094504590) (lf 7527055294175667142684) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1695823) (lf 9372081014206750490710) (lf 1695823) (lf 1695823)) (node (lf 1648386740299874350) (lf 141300801060938) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252047977422454807) (lf 3506559) (lf 9076707901557701165092) (lf 1252047977422454807)) (node (lf 30239992635415) (lf 7896044219945569435678) (lf 30239992635415) (lf 30239992635415)) (node (lf 134155184283858) (lf 1107974028415385612) (lf 134155184283858) (lf 134155184283858)) (node (lf 13872528070710259515448) (lf 74774173548552) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86441664234464075638292494) (lf 9150512881256066826256) (lf 135251876560946) (lf 86441664234464075638292494)) (node (lf 103916399648939) (lf 7896026214343152943150) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584816600607743361050) (lf 1157559254720086038) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105597) (lf 7453223274187839537166) (lf 2105597) (lf 2105597))) (node (node (lf 11879653543) (lf 6715425574329711493144) (lf 11879653543) (lf 11879653543)) (node (lf 516153) (lf 9298122883533751631926) (lf 516153) (lf 516153)) (node (lf 729121) (lf 891806195512819754) (lf 729121) (lf 729121)) (node (lf 3211559) (lf 93465870680084) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1171593) (lf 3162419) (lf 7382859796) (lf 1171593)) (node (lf 129205167055019) (lf 7896107267041817853976) (lf 129205167055019) (lf 129205167055019)) (node (lf 9445588753034933305504) (lf 9298122885732774887482) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16242262246) (lf 141299190448178) (lf 16242262246) (lf 16242262246))) (node (node (lf 113810124972175) (lf 3342701) (lf 111061009776666) (lf 113810124972175)) (node (lf 16174686353) (lf 9371783744745506291740) (lf 16174686353) (lf 16174686353)) (node (lf 999912930287337614) (lf 738678858701897736) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121131093) (lf 137449758998638) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 6198817656675055681552) (lf 11140956198) (lf 32437673631771)) (node (lf 105015642742935) (lf 9150566932148176764958) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068499) (lf 1157536164438687758) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140459) (lf 91268860657676) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1319065) (lf 6862900447727854010392) (lf 115462277578826) (lf 1319065)) (node (lf 9224227823600260169882) (lf 9298086850338686091310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869909) (lf 1125988427864424474) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 801718806379905038) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134925950981) (lf 3408193) (lf 9076536757075279380502) (lf 40134925950981)) (node (lf 103915460059301) (lf 9150548914451132366872) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399367) (lf 8855419052257054507084) (lf 14027399367) (lf 14027399367)) (node (lf 136355549855944) (lf 2105454) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 82209907429036952849055752) (lf 3252619) (lf 7453232293481722200100) (lf 82209907429036952849055752)) (node (lf 1482805) (lf 6862945487022662680606) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 1157559253780561928) (lf 16174948553) (lf 16174948553)) (node (lf 1117027414004367540) (lf 6567716504954852261896) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 119859250970779) (lf 7822176171160722800656) (lf 111062083518506) (lf 119859250970779)) (node (lf 8120639541) (lf 7896134297435675148328) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 141298653020180) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366077) (lf 135249326424076) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12081004709) (lf 7379454317788934766616) (lf 16509747310) (lf 12081004709)) (node (lf 12685058221) (lf 7896026217641687826484) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1125990077601628196) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 1098956382189502478) (lf 3178773) (lf 3178773)))) (node (node (node (lf 15944059559941) (lf 3260747) (lf 115458787917846) (lf 15944059559941)) (node (lf 61026049810447) (lf 8043492070646436053020) (lf 61026049810447) (lf 61026049810447)) (node (lf 128657491853515) (lf 9372026966613175435342) (lf 128657491853515) (lf 128657491853515)) (node (lf 8389500973) (lf 108862456578118) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801187861) (lf 3309947) (lf 108862657576996) (lf 46732801187861)) (node (lf 846777897163571364) (lf 6715425577628246376478) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1744981) (lf 1157518572118163468) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 111059801817096) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 990895282853224602) (lf 7896026197850478526480) (lf 945849387618811946) (lf 990895282853224602)) (node (lf 34638576115755) (lf 9371864818334892130348) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 1157518572789252118) (lf 1794139) (lf 1794139)) (node (lf 140204578889919) (lf 765690004797292558) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1384489) (lf 6641611576436974796824) (lf 1107996566927294538) (lf 1384489)) (node (lf 8523341855) (lf 9371846809433940754486) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 141298385141798) (lf 14967038159) (lf 14967038159)) (node (lf 3293467) (lf 1125990074983677972) (lf 3293467) (lf 3293467)))) (node (node (node (lf 112160656195725) (lf 3359063) (lf 1125982378402889750) (lf 112160656195725)) (node (lf 3288719377) (lf 9371729701549977747484) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534087) (lf 9372063014101892137072) (lf 52232104534087) (lf 52232104534087)) (node (lf 140753663295664) (lf 1157562556744679498) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 12282224791) (lf 6198790635077291409424) (lf 9224317882944665042980) (lf 12282224791)) (node (lf 65425170161703) (lf 9297996769550045495326) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106587159) (lf 88520215658510) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130805) (lf 78074720927756) (lf 16712130805) (lf 16712130805))) (node (node (lf 87421577519247) (lf 9372080975723843518480) (lf 891810590002561074) (lf 87421577519247)) (node (lf 138001394393259) (lf 7896044228741662457902) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 1157562553255018518) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 9002749776382260445198) (lf 3187075) (lf 3187075))) (node (node (lf 11879653541) (lf 6863008534118911098904) (lf 11879653541) (lf 11879653541)) (node (lf 96718788214909369626001440) (lf 9372026953419035902006) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 1157540564364312618) (lf 1827025) (lf 1827025)) (node (lf 3326247) (lf 909824986230177812) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1237135) (lf 3309875) (lf 1126034055449444372) (lf 1237135)) (node (lf 128655344124075) (lf 9298059816646293913624) (lf 128655344124075) (lf 128655344124075)) (node (lf 179226167279687) (lf 9298140900131284402234) (lf 179226167279687) (lf 179226167279687)) (node (lf 195720855257124) (lf 1157562555134066738) (lf 195720855257124) (lf 195720855257124))) (node (node (lf 13892968591) (lf 3285391) (lf 134150754304026) (lf 13892968591)) (node (lf 168228903354419) (lf 9371873816738053865500) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465169) (lf 10805641224) (lf 5436465169) (lf 5436465169)) (node (lf 8389566517) (lf 1126035157578367094) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270046982769180699) (lf 6715326490739862650896) (lf 137450094542886) (lf 1270046982769180699)) (node (lf 9076653869361651925158) (lf 9372080983420424912926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 88520216395790) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578660539) (lf 765688909715030028) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3020234789) (lf 7822131139562495524888) (lf 135253487173706) (lf 3020234789)) (node (lf 4094124061) (lf 9150548926545760272430) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 11007172644) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 115458251046926) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 747680008897871894) (lf 40134926082057)) (node (lf 103915460010125) (lf 9372062965723380514840) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 9372062994310682837068) (lf 1663051) (lf 1663051)) (node (lf 136355549610152) (lf 16509747233) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 97316510998665) (lf 3375481) (lf 9224119724561060380708) (lf 97316510998665)) (node (lf 64324987412501) (lf 7527046288075924013086) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033618231379) (lf 1157503178955145228) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 6125057697579801018376) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069845) (lf 7600833256674315042832) (lf 134151828045866) (lf 51129237069845)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 108862456250388) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606975676) (lf 909804097925365772) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1324087980348211239) (lf 7895963151853741735960) (lf 137455463252086) (lf 1324087980348211239)) (node (lf 16980091053) (lf 9371783757939645825076) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 1157522971909570598) (lf 6376087631) (lf 6376087631)) (node (lf 3227927) (lf 891795194289242132) (lf 3227927) (lf 3227927)))) (node (node (node (lf 42334217707533) (lf 3391821) (lf 135249997512726) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 9371657643955939688476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249052440094493458444) (lf 9372081013107238862932) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574799) (lf 1157560357452955718) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10182981059645284720644) (lf 3441021) (lf 11006754852) (lf 10182981059645284720644)) (node (lf 1098981675319574692) (lf 7896026205547059920926) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12544200349672429731860) (lf 17248124940) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310192311) (lf 134149546344456) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 17044242358287) (lf 8043618164838932889616) (lf 9224471008630530801706) (lf 17044242358287)) (node (lf 67624193450011) (lf 9298140892434703007788) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909840411) (lf 891801246972297238) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118423230) (lf 6567716508253387145230) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 26940786663433) (lf 7527055291976643887128) (lf 9224471030620763357266) (lf 26940786663433)) (node (lf 17114325179) (lf 8043708257722201391158) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 1125991177113255974) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 909818389160312852) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171471) (lf 3539291) (lf 7453223280784909303834) (lf 1171471)) (node (lf 3288670225) (lf 7527091322972686172188) (lf 3288670225) (lf 3288670225)) (node (lf 61028197523471) (lf 17247862817) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 1108000967859552338) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419859607) (lf 7600743184681767469072) (lf 9224471005331995918372) (lf 963870386419859607)) (node (lf 93696104730989123407757334) (lf 8043681222930297585694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 1157509776159227918) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114393) (lf 747674506507747340) (lf 16712114393) (lf 16712114393))) (node (node (lf 7010483411371519295630) (lf 6862891440528599253016) (lf 945853785531105330) (lf 7010483411371519295630)) (node (lf 105015911211163) (lf 9297996778346138517550) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1157518573057687578) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 7305658328797149446158) (lf 3252619) (lf 3252619))) (node (node (lf 11879653513) (lf 7822239225953552613400) (lf 11879653513) (lf 11879653513)) (node (lf 1564833) (lf 8043681238323460374586) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 1157560355573907498) (lf 1810641) (lf 1810641)) (node (lf 3522857) (lf 884756) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1630359) (lf 3359031) (lf 9002704744784033169430) (lf 1630359)) (node (lf 24741897609229) (lf 7822347312344609701912) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430052551) (lf 9372062984415078187066) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 13557047370) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 3408241) (lf 945840591391571994) (lf 9346855575561)) (node (lf 133602945179827) (lf 9298140883638609985564) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965201) (lf 909815644542287880) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320629) (lf 9076428662987640897544) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 102815008792731) (lf 7600770206279531741200) (lf 9076707902657212792870) (lf 102815008792731)) (node (lf 9076653868811560468630) (lf 7896026211044618059816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1125988427059118094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034555501002938) (lf 801717706734059532) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3557138469) (lf 9150296712871999160344) (lf 134154512400466) (lf 3557138469)) (node (lf 8389107765) (lf 9298140893534214635566) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 909817293339967524) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 135249460641806) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11342585993) (lf 3260743) (lf 7453250300183650320406) (lf 11342585993)) (node (lf 846771849111306380) (lf 6420178592157042720796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 181425459003467) (lf 9150548944137946316878) (lf 181425459003467) (lf 181425459003467)) (node (lf 137454725709994) (lf 16778535034) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 765702103988781092) (lf 7674638256168252833928)) (node (lf 93091568025198314593222676) (lf 7379481342685233922078) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823505596499) (lf 1157507577001721868) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923153974) (lf 747672312316477448) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 85835946946058649289785356) (lf 7527055287578597376016) (lf 7748524317148222898218) (lf 85835946946058649289785356)) (node (lf 12416622761) (lf 9297942734051098345516) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 141301337702420) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 76973196804108) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 9297915701458217795608) (lf 1107994367904038982) (lf 100617059377319)) (node (lf 4228341807) (lf 9298239976024551850036) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 17248337958) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 1098960780235292692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9887797112474236461060) (lf 3162451) (lf 9002902903167637831702) (lf 9887797112474236461060)) (node (lf 96218744414351) (lf 6862963500321660567580) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960239378634) (lf 9150666042126304673878) (lf 120960239378634) (lf 120960239378634)) (node (lf 1648386740367253582) (lf 1157540566511796298) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47830836387863) (lf 3359103) (lf 7453376408669798318116) (lf 47830836387863)) (node (lf 31339772796951) (lf 7379535385880762466334) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771155) (lf 1157540562351046668) (lf 134704738771155) (lf 134704738771155)) (node (lf 9150697582724241866934) (lf 9076689871766028861448) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 52228882915343) (lf 7896125277042280857616) (lf 115460666966066) (lf 52228882915343)) (node (lf 67623924883483) (lf 7600869301964008489006) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072629275) (lf 88520753250326) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056893) (lf 6125057700878335901710) (lf 1056893) (lf 1056893))) (node (node (lf 10920724719606218129416) (lf 8043564126041450856472) (lf 1126035154961088622) (lf 10920724719606218129416)) (node (lf 12819226783) (lf 9371900852629469298742) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 11408850977) (lf 778321) (lf 778321)) (node (lf 3522847) (lf 1125991174495322132) (lf 3522847) (lf 3522847)))) (node (node (node (lf 43433863667727) (lf 3440993) (lf 9224110711864247484442) (lf 43433863667727)) (node (lf 11879702697) (lf 7379535384781250838556) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 1157502079175065608) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 141303619682412) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210760) (lf 5829873768000938803216) (lf 7453250308979743342630) (lf 84628054252200188107210760)) (node (lf 101717107859607) (lf 8043708244528061857822) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 765700456868823054) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 909804095509004300) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843072142) (lf 7822122132363240767512) (lf 1107983372787761202) (lf 8191210140627843072142)) (node (lf 138001260109995) (lf 7896125293534955274286) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 1157533966220705818) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 93468018163726) (lf 3318163) (lf 3318163))) (node (node (lf 1342104577880981547) (lf 9297978751853001097240) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1548449) (lf 7896134307331279798330) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 11946434610) (lf 2105561) (lf 2105561)) (node (lf 3309867) (lf 16778215444) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p39652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c5c1528f8aba49b2946c603081a102c03480ba967f19ec59f5275a4ea1052945c87910811e0e3f784bf0f0621a2944c24b040d1f863f087e4a50f0024942d237000248ec3e548018f0620023bfc7ff0efb00043bf877ca43b110490e8206a5071e0c3f752818fde106493fc783108549f60ab811d010e1f2493dc8c90f35496692c81bca4f30ba49298694a4ef1dac3b4862f0c62109c0e78415037249d642088790fd949c620a883b0ee6212c220526fa3ee1062936c4f724d3106425f91f79076365646488609b0b22bc42642958ece1d946c282950e362126339925f1c691a56174829a852b361414a86950c1e19cc34092708ff71a0430746959092182c34a926923ed1a566c287670eca182c38e926f06fe153c3b486950d564884267921506fe1fec6ca86131be11fee1a591e70ff61ddc43184bca42b369c3098e7c8d2b47f41a5854f0d2a37d48f387fb0eee218c93684be8d2b0d2c2a7861103620fe420582650ed21d9c6f89215049a1fec3bb8863097a1a3c34a8ba8a4df0a549379271a4e23842939c1330012018a938c6111c1949be424860b24d31d9c3b486ab17e317fc2fc84e28f5f23143d742959092153c6c287670eca2fc4305871d0696497c934926b1cea0a5417486191cf148de099811a852b182c3b387690d5a0abc148829510221dcc3f3883b0c3248da5ecc65d0cb22f6291bc1b1080e0fe418b9236a4d7182c3b4876724d612fc25e84cf0d5649b630c8e9309ee186c729526b8c161da43b388670efe205c14d829905d20abc35686191d2549a63b487671ce63a2435586ad099e0abc931526785d213dc73452658d1a1a2c931c2991b1212f2930c87910cd497e3088e2aa497225c43252378ed61da43b2861b1c9206ec0de81cf0c6e109c20a865b0cba2fba5f8c849246e19cc33c8bf123ed483e3b587690eca2fcc5f5865717b52fc671a924b03620a441fc8407062e153c3b5876917e21dec3f5920ea4bb073c0dd5257849a080a5f8c7690ece2054432829717e212f2925c2e9248f3a4c3088e82a46f36143074e69897e0a6c6c4c86710f2205a698c253037921266c2867f1092183a668c8c910212df674684711cad2cfe3b48765080e0fe436c86db0a2e0c52424cd850ece1d9433f871d0afa2cfc1bf8b7d1c1a35e42a78849246e491c3088e109093381c3b4876719a2115421f88490ede1ebc3088e110d561ab426782af1a623396099800901b12df66c2867f0afa1d9c3b2871d167e0dfc5be8e2b24ae361433f857d0ece1d9438e8b3f06fe2df40d88e2b249648dc20383f90c320c5c2fc860308c6100420681510c2236247348ce51a8611540998a7697e31a4c34c8bf0a4b706ec92cc7e70ee6204414d525785b60ba4173921f0cfe1da43b286dd0a2e18446b352558ed61da430185ff0c3610d431b524f8bfe17e42744b7d967e38bc715924b246e1da43b386ab0d5a1304157924f16f9494e0de8d07a3da20425bec34b0c0617c4206840b07f206ac1048b7d002e006c007817b090a02fc04d4b7d8c0617c4245925316fa0ba468352538ed21d9436e82db1a0f0a5440887730fce06f41298d06a49f0abc0e781a7249e084a928c29710221dcc3f381ba96fb17e430184631cd63474674847504a611545be524f8696090c0dc87e70ee6204414c524d85ce35aa91bc6030bf2117c91b524ba48e18443098da8a493186c24247e1918a1f8291bc5f9081a10041189236a48f1da43b3840708020b3c35652458c0617e422f5243856e0a623cbc8c50f2d490644b8814a47f10fc91ec001109a48ee4578774a473010405e4b3f967e38ba91bc14f00e548d630c8e8c967f183c20083f9070a0d2c2a78b3ea4671af45d552078d7631426f2c6111ca52cfe59f92210c36481c6f291e71c421ffc918c471242548863b4876705921ab259fcb3f1bc9484e8fc8440967f38848f387ff0efe21441268401081608e40d883f904ca10fc2208471167e186c7264b3f8ed61d9c9098b3ea43b1ffc8fcc87910a136163b387650c1a18e431d91f90e3e38842a7860d0c121dac3b4921d1b0a37c473e824d2462110442588510ee61dfc3f387ff242a0d647069221055948c623a84711a2a006c726521da43a3792917c6111be948b6238922b888248a620c9227a416212a90ece2103620fe420582651c5e153c304824d243a1dcc3f3920d8ed61da490652258432080a911c1cf0371483690681b8a4430b6c90681b6a43b1fe44258203087e484e3b587670c96194c5d24b3f967e191c59e51f98c760d2c30487690ed6484c8fc91fd241a487290fc6111d2547f68fe8e88a43b09348f3921b8ff248663b987e70371481e9038e52973b1dac3b28b9d1742195c22051f9a3f237d2909c60d069610041fc83850ed21d9c35682c924261ddc3fd92112429485e1108da6a42b37c48f38e7ca4271dd49088da51a82003400052118c263662907c1bb241b073c318520b919220ea904c8af0ff5481e3088e4ca40b1da43b38b5f171a1a345c752039896196462252018db20c3428e51ff8c1a145628a84cca3fb184473e51fb8c96194c63451f98c2237c28fbce750c2239c28fac417084e18ba8f9c24d23ce47c60de91ef8ff247b646487e6a3d711c420c51e99ac609346a751e7849a081a8f2c24d0379478e739824d1b8d478624d82790cd5) (ReplayFast.packedGroup 6 0x26142ff879aa1bf062c0c789849bb737746ed840ea01b184488050099b6236cc2074f4b8c3a183a7a3c0051fe53cf655f8d3f131113c6098809d000a001c2788f3b80da08c47e44f39a1ee1844878477b800a001c7e444f189e2055c01380050ef619f434086832032403427d80e7097e36566ca87b49a771f34697c8970ff91dee69784f1036a04c40ab8027013a001c0368219217242ac01090cf0ef63cf4101477b800a1fe43fe87730ef61ed43e680e701ca047427f82db06964a72697c4f1036a04c40ab8077021a036c015802700520274002802500da08dc11a8d3b05b603943da87730f9204741a582ab066e34d47ea8d331e7134b66968d2f081d13c600284f10d023ffa278c4f1000e3cec79ed0b9049e435a79dc131013a01b410c811302ae043406d802b004e00a403b8005004a34ec16d80e50f6a1dcc3fc82051fc13ce6181840e9a770ab41548f37034e0b0455889851a6634ea6cfc53b0b4e13a269fc18f1a77152c084479b831e0422278c595022606d40988157004e02940c4809d000a001c03682190fca07fc3fc87730f361ed404380e701ca0b6c27585b708ce153c69d84f10ab611cc69f86810d06448401091ba9a7f133415682a91a7e42c401090e09a7f0ea411a82c1201a34f469f8f389a77114431c8ffe89e313c469d867d0d021a0c8e884fb238d34ee1568d3b055113c68578d9f004213c486f4d3b875208d416090091a7634e479cc375081d3cde0c583d502ed3bee3cd88c9109521be310861f004521766ca87e68bc736144314501810e0b86463883c836b055c17081b50052009c002800325623bea27ad1ed109506d60128003000a036c2f18029004e055c28082e11df213d40d8807710ba06d4129807d10de008c7a280030c3e3cdc799c63d0c1d21be22092af10960d2c3b982ad0f6a0b6c07241b58006001428081b510bb19f478041b5836a0b6c156834b255121561d292ba89eb0b84014802702ae14042f180db000a000c2a784f50aba157c77c81b100ee000c012885d08f6119c42a825310dd3c560438eff8fd2231e457879c90ab3d1442a8f3a90bb3ce442a8f3289eb153c1708029004e055c28085e30362036c03b8003004a13d42ad885d0006001401480270a0206c406d8025118e0dfc23c929d04860b6c0da48c79e96215479e485d9e32215478a44f58006055c42e8f471e2613d4446c24308f113d60ab84f5005221ba27ac005000613d242ec029000a000c12981b90fd21ddc3ce808709eb119c77f8f1308f718f422842e18bc60274170825308f513be27a84ef0bd1215633d87b9004511e631d84788fcb00147f047b98a2613323b7c8e11045140617992a488f704c4003806d226a08c486b447986fe085a170c02902ae21bc2f18131013a001c280802905c222343b787e485db1bbc36f42e185c20e941f684790226001c00285e30052009c0ab81b505e60b6c9568131013a0bb423a855f00da44d4118929d06fe43d2176c595000e000c0028189014600a401381b525660bb417982db026206e4233854f004e028c0528189013a001400180070fce1fac3b9877b118e1ee407392ab08f601b403784530caa195c384885504624a741bf820d08a243a242ad12f08a218e489d447b8b6e11ec42e878f10aa227490c866b0ca90b8623c8595000e000c00281890146178c014802702ae06d495982ed05c204c495d81470fa61f5c3c28789105e2164951802902ae21bc3b18029014a0274001800724321f943b7888d0caa14023f2c7e50371486621c845688f300a40ab847910df021c3ce87770fd206e2280c06d226608c486a44798052055c23c8397255111e62f1802902ae4ab49548003000a06240518029004e06d494c878f11be21bc41182e105da4aec179829106c2486423c847703721f9c3f587730ef6218446387b90e0e039c3ae83ef105e1e143e981470bc216642805219836a0bb4179874d0e0e4864463474d8eba17043a652a9a552047295ec75d0e994a663e8882d25314aee3af859d07de051c41792b991aa1f4a95bc7630cd64ad61f788a3114a20ca959c3a1044e201440487850f1220bc3eb9299a5324a8a956c5e302ae009c01492ad25630b9c95252ad8262001c04e92aca55f04743e6877b109e110244fc8d5113d232e4318561915e232a278c4f909e215842f4887311c221ea956c06d224e08c486252ab8b7a11dc27c847309e217a443d878f10e6237c2b0874d0e114aa690c87c8a54f08c403652a581ca1ee43bd87eb03754a8e17082ed07dd4a8633e860ea53f2274470885ca53b0ab433e86812031178e2f180292437092c8ebd21b0405178e014802702ae092c0da82ed05c204c40518189000a000c10c83a10bc6051c3e98785105e0fbc65d8f21813a01b22f1c157004e00a412581b505b60b9c17982e105da4a7407383a1000e000c0c480a3043204c404e85e30b2a0fbc4178785100a08a40dc87e70fd21dcc3bb87c910c21e7408e808706960d7c94f847709f218440368f21055a19dc340868323ad4a7e2ca85e307de20b43c7886f0b3217842ed8501897a140294ec24b00521ee43bd87eb03714a6e40d881d0f0a1e1c41787d507de4a662f18146836b06d407292978fd64a5644b87b8989b1dac3b3876518a619646265293849a094c68052918ed61d9c3b28bad174e)) (q (ReplayFast.packedGroup 6 0x2940c48077000a001c0868157036a05dc1f983fb080a4a8c1f68971130a0cfc19c8347131626344cf876107d6045c3e487730f6a039c0a7858d0b4a16ac4cd899709af16d426b43eb877a0faa34cc2090382098a1f6c40501b6009495942f18ec20afc40d8785105e22e41f782f10dd105de0da8157021a00ac0138029014602940028003000e009487b817712e226144c8818d10b60fc41f6814f0b5616bc2d88997132626847e481a7130e0e8c40592c489b712a42464457831a16bc035815087db216c1f88157004e0094001800503120294051810d036a43dc0bb8971031a262c0a7858d0b4a16ac2d785b11336265c4c989a107da1d7c34c88830e061cc446b88d90f0e1e24436885909b6156c22b44d78a5212dc2f484d710fa21ae46a886a91070eec4c7811707a20f5c3e4898d13461dcc191875d0f6a0fbc07388350a5216fc3c5c78b110617a242bc3d32536263a1f6c59710b60eec0bb80250006062405280270056055c0da90f701b60fb41c9898f022e0f441eb83d30f9226344d18f3d0ee601f43da80e70a5216fc35e85e910f621f43c7878511be215c3a484570abe4aba94dc3bb07b20f844c689a31b331d741f5485b82ae009c0128007000602940518029021a06d487b817712e206344c2885b0762053c2d785b11b32264c4d089870b370e8c2cd480b8b2e192c4054ef7883a008a6ccc3b1050a069c6cc485b804a001c0018005031202940518029004e04340ab81b521ee05dc4c2897113163bdc42d9299876a43a60d78fc890b706340a7840f0b5e16c414289931342261c1cf859b8b36194c405c22908b2202c442885a9fa720b47e3c8e111bd3bde00280070eb61d943b38769134626844cf839f0d1a0cbc15f881b0f0a20bc1f783c30792045c07287c91a5b23243da4d27873e0cbc27ec68d09f905de0128027021a06d487b80db00ee062c0bb817907be0fc42f585d7029e201a556c9d500fa282a555c6b90d7a28ba554d0ef0ab643a21f5c39306460a4c1f783eb05712a9e4f2807d145125f64e8807d13e921564e7807d13d5201e4ba807d12f913f615f83ef07d7206c46a882e838b1d8426e886b0f0a21f445c85e909fa1ba20dac157021a036c01380290146062403b80050006001c0e286fd036a0c841f983fb25460fac4c2833f0672262c4c6839d21c244841c4838b052207ec15c881d25361e1c1e288071312089c104898687d70fec1f9832106820d1419d92a9155e2ab4555838907160e7414881fb0572207494d8787078a201c554822704122a9a0dac1b502ae036c0138029000a000c0038025253243dc4c283eb258d1f2e45787ca87d7009401380db2532055c0158007000600140c48029038a43dc4c88985036a028c69683bb07e20fd477b8fc703f2349c16c82cf0c5a1a1c181899f131a0ca41f58855132e1aa44d04fc782ae036c94c90f71f8e261277bc007000600140c480a3004e00a44c2802b13220fe41f883bb0dfa262c1ce862d133e0cbc42a929b057e268434386930e7216a44cb43eb8a62166426e886b10da1e143c388b90faa1bb41f581469a5b00940139299005204c404e8077000a001c6968ef71f9136666cc8d97081d3bde4c28131034e4a9c77b82c51fa53f461ae91269a5b009c0148985013a00140038fc9254e06bc14282371a593bde37e810d071634b44c781e106be3f42696c6fd021a34b41c5835f131d07160da8157021a036c0158027005201dc0028003000e00940e292c907e64a8c96589851dea078c77b52cb880a036c95952c9838a06d40ab80db004e00a40028003000e009494c92ab130a4b1e77a81e51ded4b16315899ca5870dd418192c18d020ab2081c0db02054aee316899e998f06bc77a4cc5850a0ebc0d38cc7198a103a87bc0db255543861ce90f69f8f07947ea477b831e1e6c2ff840e89e3051c15f87d5117a20720e2c4f1036a04c40ab810d01b600ac01380290146027403b80050006001c012877b00da08c487083f325464aec4c28339131a3f1c7e78fc505d618ec0e28fcd257f19e430752bb880a4ace1a291c6a1c304c404e806d046208cc116806f021a062403b929921c20eec1fb83f9020626144c881f90c5a070c0e2899f131a0ca442a92b31341438687081f90c3a4aac4c8862d038607044cf898d1e7a0ca41e2885513421d9c959c5ad21e21cec958c673254b18ec3075299821a01dc0c58177021a4a6408992a4a55b069c1d782d0a5530e5c1908341068a0cec5558aad21ef0a4c1de8f21a5360ae23bdcf210ef5437e1d78285081d3c8686f81311e413f4e955810d254643dc9548fd2a557063c08150f7a54643dc1ff8103131e0e9c0d752a983ca2612952c3f700ee05e41ef85ed0b9a175c3cd89df00fa288a951c18b02ed4a661fb807702f20f541ef85ed0bae1e6c90cca0500fa274a86fc4f1036a055c08680db0056009c0148077000a009411b90df07e610141c2817722423f4c0f18985238f2ac42a5c54b020944865578345131d437e11a823702ae043406d8027005201dc0129121034e437c8708103130a05e41ea85cd135a044c4dc5121835a06d489051bb88e610527e9cfd306b23f423ecc7d907de1e2c41a512183ca44060028fd4a1ef0e1487b81770206263a87bc18b031e263a878c5ad0e792cae4df8d3f1655438686f8177081e) (q (ReplayFast.packedGroup 6 0x128c20e85c921c2121a403c97d0eba2a9a09fc4d711be05040bb8027013a00140018007027e09fc093885b0faf0ea469a8d33081d04fe04e8129024e216c1d482850faa04fc65e8cb9081d1f566948d25081d04fe03b809d00de0ae41d492a7027d0ae6254841d0b92110c243413f8b4212a40c4880710aa0e7409f87d50f0e207415c8291070e160c22f42b98fae0ae2506c3e107a60f6487b4a03932a01e44ec49d1905e0fba4e0c3e107a60f6496690f6937f038c4fa497d877606244038855073a04fc3e98785105e0fbc3ebc32f2591089e13f83a1027e1f5c3c48809044e07ec13448df82ee1f660028fc28b67092c0dc44db931a01e44e844d781b6009495541e9898e132433f858a8293052403e807b157d0526579807916f505060bb80db004e00a405180a5031201dc0028003000e062c26b814906420fcc951817f0b6617342e985d70bb2050408f81e9138226e44db89ad0eba0f0c38284db067a0cdc4de89a90d6e0e4c2c6c74909df3f4c1f744db93821d744db89ab0d7a0fac4d48343253907a620183f300ee0cfc19c8347146e07a416fc1c104d507a60c4885512fa0fac90c414181b601dc0c583f302fe17642e985cd0bd616cc20383fb031207a44b989c1137226dc3ae859507da05044da87d10fa61e3c3c2887310fa17a4277852d0ac626f437e86ff255226fa0f4c0db00ee062c1f9817f0bb2175c2e692a30642027419f8339068e28dc16f833f08060fcc096885b041207a413142df83122a9c403885512fa0e741e487d91e41052626b802b004e00a403b814907be0b7c4d789a700fa26cc2eb92ca85bf0b7c0a483e307be0f6c1ea83f907e20eec26b818b01b600ac01380a3014a062403b80050006001c2c685d702f204849658a19140627544f890f714221d7438285b909b64b443038527141a285435c832914661d2446f878f105a22dc1f786e9072a1a1c95689c6941b151429f8a0d07da283a968c5b90eba129450986590e964b3e46f878f113a19aa965c4a3155b1074246458d85be05241f8818b0b1a17ac0ba814e8b1b009c26b814907be001c002818901460f5490c83db12fa0f8c553875d07d621540158aad004a0b7c1fc818b01b601dc00181790b1a14f42a48aab253b1b747fe458d954e25f404e80770c5a163494e886f09521ae47e6486f8dba21bc36d867b083e14727e6cfcd1e02208e0d380708b1b181c26dc14b1df90b7e0a483e307be0f6c1ea83f90776135c0c581770056009c01480a30312001400184db135e25cc4e089ad1356269c3ae839700fa04fc4d987d10fa6175c251878f0f0a208c41783ef06520b7c4de83630a921c1438086071372168c4df44db82920f8c1ed83d507f20fc41dd84d702ee00ac01380a3031201dc00280030b1a4b3496585d709b54b2e1f183df07b60f541dd92caa59b25e450c8a0313e21d741cb813f0fa21f4c3c78785104620bc1f7832905be28541b186fd0e0a1c045088a170d4a168c39c44db813a0014001841d09b63bf2965c18912fa2ab45539219100e1d741cb813f0fa61e1441783ef06524b26316929d944a01f44f0458d82920f8c1ef83db07aa135c01580270146062403b80050006001c2c690f70bae4a7287bd0f714314a7606d818b253a05e226dc4db00dd4a76251809d000a000c09690e1083a121a870c44300de3bf22c6c18912fa48644038855064643820a4c4d70316036c01580270052028c03b80050006001c01292a302fe17ac2f885cd0ba6175c2ec858d023e05241d8840f253a27044d9807d134e0a0c4dd86571ff14a761d8840f01b601dc13f8aad253a18b4965829f2592079c18e52c990de1b6294ec27f24322a9c1d8897d0c5a2aac519929c8dbb1b7430586e0a53b07bc1674a33855a4a7433b86810e0a1c0439c8a32829306240a489a9138226cc4d6875d00fa0fac4d389ab038e0c5418e92c78cfa0aaa0a4d2c9029133469638cd0829306240a4827f10aa48641f5897d258e4b2e0e18314a58f0aac33e81c30639052620781491df9163606d8077031605fc2ec85d30b9a17c42f585b309ae05dc0138029014a062400280030b1a4b1c4b989c1137226dc3ae859507da05044da87d10fa61e3c3c2887310fa17a4277852d0ac626f437e87050dfe1a9c4d689bf074e1ce2964c75d146e18b450c52c78006001406d858d00ee062c0bf85f121be027494dc06d1df91f660c48aa7100e25f409f83c905be1f62441c6790db1163606d8077031605fc2ec85d30b9a16cc26b8177004e00a40528189000a000c003929b146e220c4d48973137a26e44db839d0b1928de3ae8761146d4b161ad829a8b1b165409f852d0b194ace3c688869107001c0018005013a01dc06d92a3031605fc2f888830b9a04b294dc0db00ee062c0bf85d90ba617342f885eb0b66062494d89a912e627044dc89b7073a04fc3ae85950fa21f4c1f6878f0f0a26d4439887d09de158c37e87050dfe26b44df83ad25531a8c39c529b80ee062c0bf85cd0be24a8c04e8883025943de3ae8cc699a306fc18a4cc793e227a41f58a029107062c42d82850752103a42dc06d198d135e0c580db00ee009426b83f302fe17b408247b599a21ed2405c6eb0f931e1c45d4773828216362f487d311aa21f226bc18b02050fb62c784d6836b1f6409f417781b600ac01380290146) (ReplayFast.packedGroup 6 0xac0a0813f0206063406d8189013a01dc19183b109de058c0b2807b0a5a149c2ff853d0a92150c27e827f12ea103c1f083d307b21b744c9874d13f228c45038aab134a28b440e8fcc8e9b0f841ec86dd146e038c4bc8a0113fa207435b8fcc89fb01e406d807709fa201a296c07b02ca058c0c480770a5a34d43a6499393ee038c515474d84fe0ec40c680db081e0f841e983d90c5a28dc3a687b7145228144fa8a250d720ca44d08a1f0a62269451185a50b8e181c2548a1b0b2e202e2f4880b10fd1d361d8818d04fe103c1f083d307b218b451b897509460e443a6897913f228bc5188a07145628b42988aab134925e607189f707da27ea3a6c3b1031a16ac097814e8a5b01e406d8077100e06d427ec9dd01c614b426d44ef876206340c4807709de09fc3a6898d09fa17fc29e8549081e26644cf83e10d764a7227ec74d131a25e44ca87b7133218b44cf86bb09fa26344cc899f0d7609fc1d8818d081e0f8494e49798e9a26344bc875b0eca1da43b589a3133e26742e083c90d72195c96792bc92f31d344c6827f0762063420783bb07c20f4c4d1898f0b82264c316899f0d7226844cb853112f226944cd85a5142126963ae858f0e0a215e2f488570e9126861d8818d0b563ff40a7886f0b8e04ba4c9c3b1031a09fc20783e113461d344c689990d7a18b494e49798b821d7425484af132626742cb865711bf17a495e88579f8e21ea277c18900ee201c27785ed259513be277852d883a070c01144ef836a26644c6862d133e1aec27784fd8eca1b746a244ef931a06d44cc862d133e1aec3b084a3031a0e444cd83ed132e16ac30385d525390e460c689a0864700940038005014a028c013802b028204fc081818900ee13bc0b1816500f614b427e85270bfe14f42a4854310ae25d43a6827f031a25e44fc8a2f14560c8c3b0869307d60bc4503839111bd25e607189fd13ee1d84197869307da07144fd8597103a27ca4baca210e9a26fa27ec27f12ea13f4251862d0f6e1d340c6897913f228bc3b083eb140e0eac1e9840f0eca1b7451886b91a8925e607189fd12f226943b28a010dba1adc6a249a5831a103c1f083d3140227bc35b858d13f626862d28a3292f30cbc3b0839107720fbc4ff882f0d1a1e1440d82be89fb09fc0c6874d13ea0c8c4bc862d144a1d841f58a050756103c3b384fd144d25e61f083d314523664502497593d61edc42bc9ed01c6279c3a6c3d90e991ede25185cf08361232296c07901b6062403b8807139e14b4293853d0a92150c4ee89e113b61d84197869307da07144ef85970572275a296c4a300f205940b181890c5a27843b0832f036a277407184db0f6e14b43b389e309fb0e7c27e452d831a14b430347b78b4a16ac4ef83ed13b514b6296832f0ec217242ea89df13ca1adc2c689d3078a0a144e1839b07de202c418477791761baa2c6c32f0ec21632277c025000e001405280a3004e00ac0a0813f0206062403b898b12ea090c13f88570e9a263495d813f031a050401380a3031200140038761065e0fac277898f010e0eac3ce840f0eee1d9c3db89a101ce0e7c346852d05e11d3613f81bf04d513be1978761031a0fac4c783ab081e1d943b3876b134626844ce83c90d720e7c32b84ef0e9925d64c580db031201dc403879b0a4e14f42a485431332267c4cb8761065e1a4c1f681c51336165c15c89928f37128c20e84348ee7115c4c9458d87261c142c643c5831a0eac1e8840e836b128c20d843482070634081417787b2334209fc14102ee00ac0138029014606240028003027e0c840da83c5135e2ac452d83410692058c58d877316510f16190833f068a0d1c4f4899112f21e6c50a41b5827e100c1f98321028205dc01380290146062403b8005000600941e28975130a25cc03c8163134e26ec0da8397074226b44d2820904d126ee3b08763137a189c4dd4975880a152e06d854a878b04fc190814102ee009c05180050006001c19f8339068a0d1c1e28efd013a01dc0368f3b08060fec1f9826303c608e21e2c18909b625d403c83c512e2262c3b9899e92eb26244ba89cf13c21e6e0b18773873a1d840da44d780fa01ec4c4413f828205dc06d802b004e00a40528189000a000c012813f09ae26bc5588a5b0f36059429385470a9a2c9459485990ec21dca26bc13f028205dc06d8027005202740028003004a34fc4c2807900f6269c26b8efc91bf0f4c20744d7800a009406d8d3f130a26cc7e184a300de135c1fb83f907a60f6409589ab0b92168407186070a7a26da3ebc6730c1d135e036827d0fae049a113c27d047904fe0a081770056009c0518189013a01dc0028003000e135c46f813f132225e403c816313aa286465e8cbb1dea32e411383f11381089e13f8227154e103c4e3822f0752098c0df8cc6954f089c66289c6943309fc03681270d330f4c34c413f91be050404e8005000604fc50c8aa71df92bce41d8416954f0fc403681a7059e0dcc0934a338b92181a403c80714051f5614287d4943304fc04e80050006001c50c82852535286694d87d5834e0ebc3ea4a118b8e181a4beccd519ae103a42dc5f10be6103a42ac679063120762d084430946117a3ebc0050fad201e03e807b1e7904fe26b88df028205dc01380a3000a000c09f880707a6049a403c09d00ee04a409383d7100e)))) (q (q (ReplayFast.packedGroup 6 0x14d424d876717ea1d6c2ff840d080e1a1c4a98b4304ea192433688a10f0e22ec37683350b2e28024a9c7690ece1dac3db862f0c161ab430e86370d0e1d942058407080205040d380250482254c34c8a0092a701343b2876b17de1da45f987b7179e14d424d875b066a1bb445d878712ea061c3d38a7d00ca254c13d80ae92eb01343b2876b17de1da45f987b7179e14d43b38bf50eb6201c4ba864712a601a45e949878ece1d945fa876917e62f7c345876b17de1edc30185f9080e10044ca8bd308ca01344cb8e7f0c922d0c034806b12a629f44c38333065e264c59049978ed61da43b386ab0c1618ba4cac6471c55264e5d888c5834e0b623dbc8c5004a17fc30184350eca1dac5f7876717ea1edc5e98647118a00942f8840d0816101c20083f90036007c20f817f0ef635845f48add01be28023dbce2b118a00943b2876b17de1d9c5fa86030bfe17e4324899316861e6c4a98465009a01ac53e898717be1edc4c689748f6f231401287650ed22fcc2ff840d080e14e43db49758ece1d945fa83a50b3a1dac5f7849f04f606243b48bf30eb610344ba49878ece1d945fa83a50b3a1dac5f7849f04f606243b48bf30eb61034345853112eb1bb445c88bb0f0a1e1c3e987a710fe051405585e9021a057c03b810315b923163b2876917e61dac5f7876717ea180c2ff85f9081a101c71586490c8e2d0c5e98993130e1194026806900d6254c53e818904f616741d288c50f4a1e143e98145028e25d429c8a0112f2004408349938eca1da45f985ff081a101c19a89930f6d261e3b2876917e62f7c298876717ea1a2c3b58bef1c56191c5e9864916861d6c20584010dda22ec3c387a7130e1e6c657895304f61acc35588c50c161dcc12049878eca1da45f98bdf0a621d9c5fa868b0eb61bb445d87870f4e1dac5f78e2b0c8e2f4c3248b430c0617e44c38465118b01340348953031223124c9c333066a2c840248a0093231bb44c6c68709d1261e13c827b1642011c4a949798bfe1034203810a92eb04343b2876917e61dac5f7876717ea1d6c30185ff0bf2103420084e9029e1a1c53e86ed100e04cc45d86490c8e1e1c5a18bd30f4e1194034895304f6231624f80ae90c7157c72f481d84f6127c3364807874a1674376873511721f1e46a88d28f6f042c500479b8c0610342058069017d1e463c687c68ee7069c318474d82261c0c6c846998bfe10342038597820e0044085458d8bf2103420081528a9710041fc829507110c8e33f83228a4f1a041c082ac89fb37c473e824d1b95136e72d84711d21135e33b922087db0d6c73443eb897e0e6e0008865112e1de21c8c381024d0d169048862867723143c843238ece1d9438d858105290c863f7927f082d0bc620583f90042006c13142b986b207161739258836b102c1fc801d002e098a0bbc5590979050614281a703f104fe254843482070fe42f8817c804f00ac0138029014602940c48077000a001c0128141027e040c190840702ee06d44c289af00f201ec4d389b313760bc44da84fd0a4e14f42a489b7137a038c1f689ab13720cdc4d48693038a165c15c89b085e3128c203818d01b616ac2a186070b9e20720dac17701b6062403b8339036a0cec0b1816500f60bc44f8874d14150bc61a38339067e0c84191834507221edc4c989f913da28bc298869305e20e6c4e683eb0726082450343eb88060fcc1344391868e0ce419f8403064227ac4fa8a25143e1d84298869307d60bc4502839b0d32272a1a2c4eb01c6264c4fa89e713fa14c434981c50ec2165c4bc82b913e50c8e1a38339067e100c1a283910f6e27e44f68a2f0ec20fac1918a0687230d1c19c833f080627ac4fa8a250ec20fac1918a04868b150c2d5834706720cfc2038403031a038c4fa89e713fa128c1c8860713f6175450086b70b1a0c8c4f7433b868e0ce419f8189131626344cf876107d6448403b833f08060c8e34c90e8836b0ce40bb84d709b6280c191807901c627544ee853d03690c8e0bb84d714060ce426d8347067e101c1fd8321031226444c5899f0ec20fac8908323132e14c434982f10736261c19d853d13320fb40e2899b0b2e048c3b9433b894606d41c8899907da266a191c4d71406150c3cd4177831a036c1a2833b064605dc58e80e3164e15040824323868a063406d91c682ef06342a54103827e050401580270052028c052818900ee0014003802502ee040c4c289af00f2058c03d89a713660c8c69a80db1376201c27e853d103b26dc07189ab038e3bda403c3b1094606342d585430c0e173c4db80e313560f64207827d03563f22191c0db13520c8c3ad87670ed22cac69389bc864726a44d784a313760c8c4da84fd0a4e17b429e8549136e26f41f6832f0d2626e40e285971362110c24547d58cfa0c5227ec9b509460e440da89b907da26da191c9af0a8626bc251818d0b56181c2e789b701c626ac1ec9299081e09f48744177827e06340a080db0056009c051818900ee0014003802502060c8c4c8807902c601ec4ea8a0b04fe05dc1d884fd081e0f644f8874d81c6283c21181c1004514b60c6814e89fb1dac5098767142e0fe43ea89c70c923502277c67d055905de13f818d13d228340bb840f0eb61d9c3b48a171a4e28520bbc3ab0772285c3af8177198d0c8e01280070006001405280a3004e) (q (ReplayFast.packedGroup 6 0x1343b38c710eb617e4206840708020fe44d580dd0d6a165c3758315116e22e43c787850fb61f4c0b5810d029e2a8c2ce810f028e3074061829d178100fe3b4876b0c06103420580bd008200fc31b40438eca1dac20583f912da02a424b8025001e004400a80130086309424e877704d62e9a3bbc7650ed617c41fc840d02fe2c543b48c6f0d3228d419a8539030e01343ad826f00f202bc67987a713561e1c35a8776892f1d943b5896d0d3228d424b89b3184a00cc4da8c83193a1dac3b286030be212346568477189d26d63b58769002e006464589ab0c3218ba4d9c7650ed61a6451a896d092e26a62ff86030869269620583f905bd125e3b587650ed217c420683f9003e006c0bf8b150c3626a43178c61083a037c627807b19e502a63b2876b12da1a6451a8187009a2ccc018827713660e7c4da87870f4e02bc054849700ee313c20e89a4936b09dc01887650ed21dac63783350a72061c3ad87c10fe622ec07f80db136a077437581b10d6a26aa4dac76b0eca17c420683f9083a006c6278c8302fe01ec58a49b38eca1dac4b68b3304ee1a6451a80310ed231bc19a8539030e01343ad800f0022005400989b5015e1e9c3c387c1117626cc07f49b58eca1dac30185f1092e123462749b393561ad437549b1830e040405789af8f8222f43d349ab8ed61d942ff85f1080e0fe4291831d18c203842cb49a98ed61d94301840d0816108c00a841f189e02f4612896d006601ec64149a7883e18ba4d2c7650ed6180c205840d017a25b42ff849d086a30924d1c24f1b9d207e470881e9343103420385ff020d26764608997910a1f124cacdc31bd2093472849758b3a17a20a3c3a5028d234e469862e92c337446b3840707f20c7474982f30b2d234e02186308f531f0445e887e8f131e243d448778f1a21da45fc78f0fb605aa456c8e10fb51a3e3b387651cfe1da4639868f18ad227e46488ac905f12ec6c4829690470bac2cb48098fd6201692082968bb7393473884f71d050d4e3b587670eca0d4c2ed8c709007183435547f19c1a3a0c20383f913391e9605f896c8e6b1da43b3876518e61aec63346b38bd21bb43e4887e8bb7192c5ae44f1975a196c62943538ed61d941a9449b8816101c20083f9002600743bd43a39c2a49346ea439f8ed61da431b43538c8e194c5ad42bb8ed61da430185ff0816101c0fc84350c3a18ba13ac389042d09563b58765186a1d9c61c81b58c8238aa022c0450ed61d9461a8767187210042058241169e059c4b089750b1a2a520b3c40b0c06103405f8121801e02ea023c78d0f59011602381ab0eca01143b38c390ed630d420583f90462267c1328b830c8213f2023c045009a064c3b28769186e1d9c61c876b186a1d6c0238c210a6a126c0908b4f034e2ee4346839f065e1bb445c878510360aec0b389950c5d059e3b487670bfe17e435686b30cea138a090c2750c920e8c114866d0093227c4024047808a01340c987650ece30e43b58c3502ce00940238961031209ec24f80af0f4a1e1440280491772069c5a78649074608a2024c76502ce012450e804712c21da461b876718721a340904167808a1d943b48c370ece30e43b58c350c0617fc206840b080e059c3468bb9034e2d3c3248ca90216350450e80fb00e2358400b80bc82cf011402681930ed21d9461b8767187217fc2068407036a25840b38a9500e616741d281a717720cbc12a80c30fe109560c284f082cf180c205840d017a01dc022804d03261d943b38c390ed630d43ad85ff0bf2101c2008065169e09d432483a318ee32a4114880310121e3c3c487db11b2042c6a0814f0e6a287407d810d0bb635840b3816f15f506d6022809d10461d942ff840d080e2ee43f881218ed21d9461b832f0ece30e41cf876b186a09ec0c4809d008a064c3ad85f9081a100429c825501862a540a78071046220bc3c2881b11a60aec09083ef10621e1c45d86ec82430a443b2876718721d6c0da8afb023e04845fe8c3306a6164c39841b58eca101c1fc83cb078e2e0c2cb81c1036a0c52417c7690eca30dc197875b057f22e437642558ed21d9461b8539065e1d9c61c839f0ed630d424f827b0312011402681930eb617c420683f9057e206c3c287a50f7e20bc05580fd07de01dc06d816302fe2bea022c7650bf210342008045132e054c54a40458eca1da461b876718721a243b587690eca30dc59683330c6e267c0c987650ece30e420085f9081a054c54a83a50b3a06142ff8407008a258412a802500621fc60858a1c84ab1dac3b28c35093e09e43b38c390eb6102c1fc81df0fe21fcc3c2878711a61e9c41888a10e6a02b41f7866b00ee09541359290808b1dac3b28c3504f21da461b875b0c06103420580bf004a01140ef8a1d0fea14e43c488bf0dd9265e3b2899717721d9c61c876b186a180c206840b034e07d45a780bf12ea25824cfc76b0ed218740f28630932f1da43b28c370ece30e43b5840707f20abc34689971cfe135c3568e0d0c1619c43188e8303ca26764c98dca932f1d943b38c390ed6190461a49958522101c1fc861d0c3237447498993862e261e174859691ab1f4c46a87be91471e24451497582620864324805300ea33824a9c19305b11fde3b58769034e18da3dbc78d0fed165e2cb924f130d165e3b2876b17de1da45f987b7179e) (ReplayFast.packedGroup 6 0x23e0478254857b1d9c3b28735057a319a2b3c4cf0d5514c60c383350a7203f44ce86ec873f38547348e7886a719c430742bd81c235aa090c12115422a3c08a8a5682430484578811118310a8630d860e828f051c150835d06be3772150cdf906b2385a137c78d0fbd051e6bb8d9106b635e20a2c33302874ad433641218226043c58940a78eca029c53740a986be0812053c7670eca2eb45d0874d16f101160898d9080871dac3b285f9081a1004021804502a62a8a022c0430eca1dac301840d0816101c20083f9028e036c02280bf0ef625b451a826f04aa015463f80fb1979023e1a98ce0808b023c02186030bf201140c287670eca1dac638859d074a00940538c550152050c0a280430c0610342058055024225b2137c5f9011e010c3018462808b118c02241438eca1dac01280a718aa17fc2fc898d0fa61e1445c87650ed6268451a876918de14e419a89b68153023c0a380db0ed61d942ff85f90be2103420383f9021a05ec58a810f02223074635858b0e32272a053c08f028e036c3b387650ed631c41d2859d0ed231bc3ad85ff0bf217c4206840707f21a2c29880a7021a05ec58a811118d6162c2c386fd096a1cc446b878710da136406289c6814f1d943b4876b18de1d9c638814701b60e942ce85ff081a101c054408f828e036c3b387650ed631c41d2859d0ed231bc2ff840d080e1b4408680a7004a023c62a80a9938e14c40c28335018a040446a8142814f1dac3b280a7011e3152053c7650ed21dac637840b07f21004203814701b61dec51a83350a721d9c638875b0d1602a44de408f8eca1dac368808f18d615fc5f8408f8da2051c06d87670eca1dac63883a502621da4637875b0bfe17c4206840b080e10041fc854f014e17742ef85b70b7616d46278b1518c205fc03b808f0132120c4b68ba70a3a148c137867b0d6a04b426582a105220e7c3bd8a35066a186437586db11720a743c28bc110361a3406182bc873f051c06d81850eca1da43b58c6f0eb617fc2fc840d080e0094056810709d21e9c51a86870f0e0cd445d86e885431dac3b280a70b6a31840a380db0bfe17c42db8c4f07f210342dd8b1502fe120c28e84b50ece31c42ce86d1021a10dc2ef8077011e25b404c8ba704de0a843c788730ace1bf42a78131025a100442a42a1828e036c3b387650ed631c41d2859d030a102c203840107f21e8c3e880ad0286009407d877b1469029e2a786d1026204b42a786d1021a051c06d813100861dac3b285ff0be2103420383f90f4a26ac094817f020e029c51a80c317820a74150859701c231841cf87690eca180c2ff85f90be2182436d8523090626fe232844a935710041fc8855870e18f41cfc39f089d029e0a380db00861dac3b285ff081a101c0838cbd014e28d23dfc40707f20c5431083188f4b153c368814701b61d9c3b2876b0bfe17c4206840707f20e0431c871b0cf219fc18c851f0b2e318407089c68da3051c06d80430ed61d9c3b285f1081a101c1fc817b162a1b4463581110b76330c4d08a3501ba165c05380c317821e946c886390e421c6c14e88548f4b1d9c3b2876b18e210041fc86fd0e06307414e8388814f1d943b4876b18de0cd429c876718e20e942ce818500861d6c301840d0816050c3e987850f7e21f408085e9004a029c3d246d1828e036c3b2876b0bfe103420389c713561d943b583f90be2051c06d840d02f62c543b385ff0bf2037c06e8c610b2e26fc4e78c550982162428f86390da21c724dfc7650ed626ac4e089bf18aa273e0628d2293571d943b583f90be2051c06d840d02f62c540878c1d138226aa4d0c14701b626824e5c9bf138f041c51a49bf8eca1dac1fc85f1028e036c206817b162a17fc06f80dd18c2165c26089bf0a3d270e26084e2938310041fc863d0c720e2a4d5c7650ed60fe42f8814701b610340bd8b15028e055c02189ab196e04cc67849ab81b61dac3b2840b080e10041fc800f003600643bd8a3501be03744d58c610b2e26fe30c86d10c1d26ee04a8102828f051c1cfc0430c0617e42324147828e010c3b587650816100412a824116b60d4c02d8ce0828f010c30185f908ca0e7c0a382551376051c0218011197d26ee3b5876500aa01044b6499186a609521cfc14703ea0e7a0a3c9910f0a1f4c0a389bb0eca1dac20684070bfe042c51a80c31782180c2058043017e25b4612839f1382069c0298b5a828f1d943b586030816103402180bf12da1d9c638859d030a17e40a349bd8eca1dac301840b081a010c05f896d0fa61d9c638859d030a17e44df8147937a051a4dfc76b0eca17fc2068407018a26fa4e0c7650ed6180c205840d008602fc4b685ff080e31fc01989bf821628d24ddc7650ed6180c205840d008602fc4b685ff0bf210d44dd89bd80aa119402249bb803e32fa4c8c7650ed606143b48c6f0eb617fc2fc87bf11721a6451a8539066a03f4062899118a926de3ad86ec936b061c2ce80c3028d26ce3b487650c420c2c3fac67d0db51f6e45287f48eef101c200899f059d125e45e87c0857f20c41f740a98f0a0afa021c7650ed6010c01f801b002e0064045808d174e313c0548d591a96358c8f484711ab618f41098069089902a63b2876b00861a6451a803f01122c540468c4f0b86022c5d383cb0036006400b80770ed231bc19a8539030e))) (q (ReplayFast.packedGroup 6 0x162c30d87690eca180c2ff85f108160fe424284db0c3a18641328e99171a2e445c486b70d7204545c38b65158203cc29140458bf217c42c5840107f20e2c0228df91bd635dc2af8df3014e25bc32e8c0092df180c2f892488cbb029c3b28c4d0e02312a022c40107f20e2c02285f90be2162c7378d811cce0d7c12680a71b8a25bc21c40458bf217c42c5840107f20e2c3018045135626ec32e80a7249210e232ec76b0ece39f44a18b471826192460b44398ece1d946008c070dfe3012022c2430bf217c42c5840107f20e2c10c89ab137608143ff887910a210e40228457134110e621c84411286157c4db44398ed61d9c3b284391832304c60b865d0c8e39f24ddc93f06be26de126861d1ae926ae748824d0c3a37624d0c76704aa2fec37f8bf8933b1d940338ba10e062de24a2c657128a01ec563498d967a195c59c493594be015449a4979999608946e549758eca2d4c30184370bf2118c3b58b4b16a22ce432c895c92df180c2f88623090925b667182251cf9257667184551cf925665a3870116ad011621b85f90be2162c21f843d12860114053c65d0cb6010a022c76b014e195c5b98a6d0e0a01124a1cd870abe3a4249fcd8706be3a4246bc4710c36342a46ad2930c3a33f245cc93f12ba01fc48e48a19cb63a1c239845518522a4c0888af890ef180c2fc84630be2162c3b58767196e343c67b8d211a2a157c22a87f690df21bc491807f128521be03d807d158921b63b58765160e2c0432c8ac090ab1da43b280670d123142423cd771bd61d942fc85f11bf2162c40dc55f0e82312a3fbcc31185e19245a647df84aa1dac3b38c2b0cae2d2c3248c2c8fa705244ac47d182ae1e76043800124761e723e2c40d13751f060c280c506620402350c6a10c1d02ee14380ba8f5b198c21e91f911311eae2e587588f532da49198b96896747bc100428f89660a3c05e43b987721cea3d2c4a90b42181a3d1c7630cd51ce635485a90e711e363b383430d4a1bea0a9c18d02a51a4e07b80110682042a347c67d099916361d2873289e305a42b182df90ee1f7a0b2c1850ebe25d209ec3350a7217a43d480fc80cf0594007813d0ece1d943b48c73081a180c2ff85f90816100403380bf12de062427880db12f228e419a853905be22f43e080fd09d2054c3c644f18eca1d9c301840b081a019c05f896f0bfe101c0848a3909e2309c0198c9889e3180c2ff84350036059216fc7650ece180c205840d00ce02fc4b780430312059403b87a70b1a02aa033c165001e1d9c3b2813d0bfe17e42748c57081a101c0858a3900ce2a940628d3480cf04f43b287670bfe17e42748c570ed231cc3d1869317860b7c0b2804d0c06006c21a8c270fee1a3c5ae896f00ce13c23d1c7650ece103420385ff021628e409e8165195e350c07d80171acd0c8619081ba8f1f186459f478d98ae031455242df827a1d9c3b2840d0bfe17e4203840105b2042c16f84e9178628e46a180cb18ad1e1e33d87868b1b01343b387650c0617e42c68465154a015461c46998666077a347c7650ece103420385ff021628e43b48c73008614e424f827b031200cc057842d0f5a20e442344f18eca1d9c61c813d0086192c34742df827a1d9c3b2876918e617fc2fc840708020b642748bc30d26315a15ec57f0a3505963b387650be20fe40b28013002a180c205803f12de123413582bc82cb1d9c3b28165184e103430185ff0be2102c20383f9017a25bc16f8021003e04240bf8a39162e00cc641807904d62eb216fc7650ece180c205840d017a25bc0b2876b0ed217c41fc8637091a0b7c15ec7670eca314c0218bad0cb61e320b2c4f10eca1d9c15e896f08160fe462981650d320074135878d8ece1d946298bad00fa346234cc7670eca314c0b282bd12de10342f883f902fe2c5c03d8d18893722143d542bd881a180c205923882cb1d9c3b280430ed217fc2f8840b07f2196c5d6826b0936071c00e8013004228e45fa886f057904f63b387650ed231cc021875b0d0e1a6451c8187066a14e437688bb117a1e9c450813d009a059401f896f04f6127c33580af006600c46138b3509e2314c4d2878e89e3180c2f88aac82cb04f402687670eca1da463986870d3228e419a875b0a721bb445d88bd11421e9c0c3804300ee02ac4b7808b011a2eb46298271092a196c33540ab84f6127c055413d8ece1d943b48c730d0e1a6451c83350eb614e437688bb117a1e9c0c38043081a17fc2fc840102a62a940b3896f04f6127c3c6813d00ee006c05580ad00aa00cc61c813f184d04f602187650ece059c4b7827b0eb61da463986870d3228e419a85390dda22ec45e88a1093e19ac30185f108160fe409e8165003e0074246826b09e11e3e32d8bac82cb059404f8cf101f633ca0b2ccbd01f632fa09ec7650ece059c4b7878d0086127c20085f9081a054c552876918e61a1c34c8a39066a1d6c29c86ed118222143e288bb117a21fc0c385f107f2320c63f8c8701fe04f406d85e902fe059458b478d808609ec3ad87670eca1da463986870d3228e419a85390dda22ec45e849f0f4e061c20686030be2102c1fc8025002a004c008800f015a05fc246826b162e314c03f8bac8f0f1da43b286190db10af629182bc8f0b07e4318477b8c7a1d3633887358c32183a368c6030be2122a2efc41d0c5d) (q (ReplayFast.packedGroup 6 0xe8e4f88d4b07460bac6db42bd8eca182c3048767008a1c6c2a7871d0696102c20383f904c633f468e82950646160c1c08d131a1e1b4418b8d031a320ba4734824d11ae1adc9074045808a0af4680801b0c3218746f98df91bee1d046f487650816101c20083f904ca40244c988cb133a0b6c4ef8def09ee196a4efc40107f22754505499d8b2e0bcc00b8d4e919717fc2f8899c857b187415e47439cf213e46b5465b80862e6c361865b1166159e945841888fb1c3446584be857b186c30c840b07f209944f58045080e0af418e80170c121d9430185ff0be2348468c8cfd1a3a1234685824d0e8211442bf8d130a3613dc5cd42bd88160fe413289eb08fa0114305876b0ece1d942ff85f1055a277c15e80170a461d0c2b387a91cae35ac4ea8e7909f22e6c5ca8b990cae1bfc93449d58c1615fc26645678be217fc291860b0ed21d9c3b289d5132a029c12687411a96019c50084ff0832310c632883b08862324266886123c61a246e8856709751d0e2f885ff0a4604343b587670eb631e47288dcf1d1a358c3d484ff05e609242cb8be317ce1d0c37f8be10afe04947398ad7097e05ac43087dd1192221441d87e7114e105c8f081ba857b182430185ff0be2346467e8d1d091a09343d482bd08a1277e2ff85f11a42277c74c87a9133b005c291447d93d60114205840707f211f4311861f04ca0c5c4ce801b13ef0fe420383171a3233f468e8d0313971d044c3499d8c3e188c30485ff0be234844ef8e9909061ea422880170afe147a23ec61d0c3211f246ad26524d511f602289eb08020fe41c3840b04ca272c46a8407062e11f44ce8e1506b627fc4fb499d8bfe17c43a087a9057a267223ec3f9080e0c5c205826508020e1c4f58045086e2754126874119fa36dc500859706b60bac23e8d4b0886285e0b7812e939734844ef86190bfe17c420383f9062e3a643d4851b0afe272a46acd191d22186420383f9062e005c46a4a1589f212fa46ace8d0bfe17c429188d4942713fc50249f5814e1dac3b28c030cb2301a4f5c61d0c320fe44fa8401071627044f54a1191921f9c507c1bd141b0b6c1564a0b8716182c20389bc940f13ac50249fd8c160ab24f5c40b07f209944fa84010716011421b8407062e051c4f5847d13fe27544fe8dcf1b6e1d042cb82eb002e352a502c4191407000441d88c90ee12806021806704aa191c27e49ff87f2101c18b876b0ece1d945bc8b7716e62d8c37f8b7108862dac32389b693fb0fe420383170ed61d9c4ea824d1c1e0ba45e68bcb0c8239f223ec3f9080e0c5c3b289f713aa11f46e78741014e301a4fbc76b0ed21d945b68b7916ea2dcc5b186b90cae3a3223ec3f9080e0c5c3b5875b13aa09341228e0f05d2165c5e58bc50e861254335929f08f927ae6ec89df13d527d620083f907161d942058d211a3209a467b861d0c320d7c67e8d1d25261d045bc49f391922bca4f8c3a305d20bcc6a949eb9d3249e470b4045808a340430e861913d51efe6a7876b0816101c20083f91bb61efc173859717b22d924f5c61b13d5264e6fb840b07f2101c20090091326376a4f5cdf708160fe42038401201237cc6f586030bfe17c46f4848508e2005c6a78523063a0bcc27f8bd4808b0114687861d13d527be7358e450eca17fc2f880171ab6148c27f8b9a93d718647338dc5049a102c1fc82651cd6186c4f4c5ff0be2101c1fc80170a460c743d440458c3201124f1c7670eca2e445c789e18e021bfc90e49df9d2209346ec40458c3a01124edc7410ccd275e26d8e1713a7396c2ff85f10a4635bc27f82eb17a91ea63b487650f5123567288d631c1e13fc1ad82eb178d208e3a08822917f310c32c8c3c808b011446a87690eca180c2ff85f10816101c1fc826513a6186c24280170a460c7445f89d70f531ea44ed86b90d6e2d9a4edc7650ed21ea42cb86bb1735275e20383f9002e0c742f885ff0a461d9c3b28b7d1ad62d945c88b8f170e0e8c37f80e313822e240928ac0917f101c1fc8017063a17c42ff85230eca27544ca89d7138222fc12680a70e82352c27f8c42917f04343b587670eb631e46e78d63048a092417984ff0b2e2f8c5f38bd50e861bfc2348be10cd6049444e88bf15ad275e3b2840107f20e1c4eb824d014e1d046db835b180d275e6e78e0f1ac60ba41ad84ff178d2246464889093ab3a341268dd493a71da43b286030be23a446ec8e99049a186c2428e5b09b62e345c886b90d6e273e94081bc91ab102c1fc8d210da2346468e82690e82235446bc76511ae2e424e5c60b0bfe17c4266812f02de148a4e3cc5b0e0231724e0c60b080e0fe44dec2ad002e0c724ddc4eb083126de6e58e8305d238324b7c7050e06019a022c5f90be2102c20083f90716162c022865d1bf237ac6bb855f1be626dc311861f04ca25bc6fb49b79be637ac3b387650c0617c46f4848508e2268621c8c4b0e02312232ec5f90be2162c20083f9071619747378e6708160fe430e861904ca25bc735465d8c3619742fc85f10b1610041fc838b0eca180c2058485134210e430e861904ca2df45b88b790e82250a4d5ce7d08e239324d0c40107f20e2c205893f06be187430c82651b1a25be3a0899c8cbb3a1c20083f90716197410387ff10f2214430d876b0ece180c2f8848509b630146018647087919766c885f90be2) (ReplayFast.packedGroup 6 0x1e6c2138637143300440fc48638be2180c03b848d1d223944733884d08e6264a3cdc5f10bf21624301804500ee123423d860b0ece1da4356879b1b863914729825308ea48123cdc5f10bf216242ff851b008a11dc511879b04a62642426ce5109ee39ca28fc5f10bf211e4304821706fa16242ff851b008a1ea428f82531b861e6c6ec451f8be217e423c8609042e0df42c4804500ee180c2468e911ca211ec0b3849588e6399a022c61d0c3601120a8c15110c6360a0a8c55d0ab236020a2ce731d1a373c2ff85f1080e0fe418e851f028a358a084c5f10bfe147c3b28dd91aea373c6ea8d4b02a2371a022c0450c1618243b3876502121c741c1829519fa18643b2860b0c121d9c38e837f07060a546db8dc30e36153c1a58dd5092a15f46e384f7143a39a224acdcf1b6e370c6e28471088221344578813143a0a6a084c045092a28bc30c8108938f106433187431079270632c8657139d264e3b387651882310c37f8c3a932349d40de48cb8ece1d944e3896f18221bfc6074893943210623e2ca0110791d0e45788928d77156c61d41518e82157427d8c5c828b0bcc27d8be0821304241be89c0821317fc2f888cb0a361d942fc85890212394472d8e571c9235fc3a0855d18ba13ec00b8d58821317c42fc88cb0b1204240a2809708f505164658109144617c42fc85890bfe146c2068603080212140a289c10412023c045814f00d9023e3b2840d0c0617e4200815108c628d44c8874108e22d4c54b808f00b609520a2ce8d1cd639e423885591876005c3a141098bfe17c4465851b0c1618243b487670eca17e410b837d0b1204247288e5b1cae39246bf87410aba019c62e8c6d0d76165c14e86ad0d12394a084c8cb0c12085c1be85f10bf2162410985ff0a36288c0a2847b08ce04243cd81670e82182c3b2840707f2005c007831d0e860aa43d48597028206cc598479b8eca264c6e741679ce64a3c6c3410988f610342ff840707f2363473c855d002e003c3e2831d0e8635ac0848b0b17c2037451641458bfe17c428d860b081a180c20383f9090a28c400b800f063a05ec3a182a90f52026c0a0816700ca1e6c0a28a8f1b9e029c45f4a8f83660bcc59780a71ac528c63b587651d1a39ac73c84710ab228c2511c5f10bf2162430587690ece3a6473d84f714ae11ec23384191076232443084bb099e288a52bca5709b639ba53ec55914df48f42204a579d3239ec6c88e6f1473156c93648cb8c1617e42f888cb0992133451c89c106fa295c2c54a6d9ca2396c72b8e4d0e82297e0338a5b8c82010a52bc6090ed61da42ff85f90816101c0078097089a04fc31b81f909ae13a251cc60b0c12084c20383f9002e003c18e82a90282495251bc7410e1926467358e610e82264251ac5f90be2162c3b587671cfa399c4a1895d0fed288e3558a229467157c2204a2f8c3228ba518d2031711271e3b38765138e302a517cd211a3a34643a080670086190468a44958c321252513c6111ce9287e6e78e0f05ce358a4f8c35d038912564f880450ed61d9c2ff85f1080e0fe418b8a1b092a146c4eb801707461d0c2cb8be717c6287c3a086570cb2273c6ec4a1f87f2101c18b8597143617fc2f8851b13ae3a646ea8e151cf2287c2cb86090ed61da43b382430cb2085c5f68beb0696235637f88d493af0fe420383170ece3a446e78e8d1c1e39cc17484f70b2e2f9c38086ff1cd1264e6e38d750e8213dc2ae8c5c892b286c1fc8407062e180c2ff85f1092a090c4c980170a460e8c4ea8597090a27ac512874113ae39ba512c3f9080e0c5c1d185970ece3a446e78e0f079a2f9c50fc70124b127ae1fc8407062e0e8c2cb87671d323a346ea8e151cd611c44f5870117b9264e24a824307f2101c18b8993143e287430587690ece165c3a08dd91c2e06f43f388c910220a5c15786ad14473a543088e86943f235c50ec0170745286e1fc8407062e394472d8e571b86272c7024a19907a282e3a08a01915e224c33349ff837a27de3be87ec91af3a646ea8e1511ae36324c9ce911b9e3a347078d8705d2235e1ae9258892b0fe420383170c16182430185ff0be2102c2008213042e0e2400b8523074627542668485024a048c04d8167001e08c403481f9028a12541e68e50892b180c2f884850b2e1dac9078bd90d6e235a1e6ce8d09fe358a0a2c5970ed61da43b3875b17ce2f545b38be517c62b5c53c8bd1163e12541e6827103060e94323814490cb1d0c4c98e568e8721943a149f18c321efa4f5c76b13d522fe3b58765117e2e1a4f5d25917b2165a3dfc9f71a410af61219258808b011415e8d010c3a186c3b2860b0c121d9c38d840b07f2101c2009009052a160c6f5871d0702180c2f88de904ca37cc2428471002e1efa15ec6190c3a0af24f4cbd513bf1ae461f499d8ed61da462f86b917c5264e72484fb1ab1219627b84ff1ab92146000820724121dd232dc4f914090af602282bd0c3618243b2860b0ece1c7438d854f0cb60d2c4c98381052a37546e188511b8a15f46e384f7097e219444b87fd040e029c936485188e2487422084fd10a221e43ff8611040a374411084d71b25264e20583f904ca1dac30185f1080e100418b83850b06121400b83a30b2e2f644f488d796ca2df4735465b8696373c746829506460e047398e0f05d239a427b801b1ca1))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3c5b689e90e0237644e78e5a8cbb011413c89a30212182c30487670eca125432e871d0e360c8c373c34b0a9e36cc90e8dc48cbb011424a8279134617c43018077091a197430c8df3108e37da13cc61d04f118de3ba800084f3011403b840b07f209ac13c43c99602273a199cadb00f6254213cc61b04f221b439582790c12085c084804500ee1dac3b487670eca180c2f883230666152c24682ef092a2e445c786190c6e395c74c8e6b084e1bfc93843338c1201143958279042e01dc3b587690ece1d943ad840d0c0617c4148837d0206123430c8637246a395c6c6842708ee2e445c68b8f16322b044c883c90666055c17a882110721a2446186e68e5709e4395886d8c323752395c279008a094c91a42798c3609e2345c6ad09d109e643686b5008a01dc3b286030be2101c1fc8279091a373c5508b9105c61d0418b8a971bb109e643686b50c12085c084804500ee180c2f8840707f209e418b854b091a0b8c24a82ef8afe114213cc1090c120c8c022886d0426085c03b860b0ed61da43b386030bf217c41be8637091a109c13c82db053a06f435687ed100e21e42c58841089a0bbc2758afb082e367430a8e5285df042430585ff0bf213a426442798be2180c0228077091a042430483230c161da43b387650f5209e4171849508ee114472d84c10e821aac0338bab17261a2c72942e3936e2d9213cc7a909d617c4301804500ee123408486090646182c3b487670eca31e47288e91082e20ec42088c910f2212c3f68943037a06e422882ef05c613043558e89136e11ac13c86b900ce1a2c5c942798ed61da43b38ba3175209e439549b78ed21d945c886b9171921b635a8609042e011403b876b0ed2180c2f8840707f2186c31b848d084e21b418b89d51b86373c5508c4d082a20ec464884b16260e0c6ec87410086165c32089b69627182c30487670eca10041fc83890e362ab42a784411b89275635a83f9080e0c5c3b4876b0c6e109c30d834b02120114304832304a6152c50d8e0f05d22754275841710762324408869493ab165c08485f10c06011403b848d0ed2275424a8bd516031adc5ed486d8c3617c4301804500ee123430482170eca10342058a9706fa040c5808dcf154237646ba886d0e8201e40ab89691a96004405e4b01808a094c717472b8e564ada4a1c4951cce250c2204afb8c0617e41188464955b042430586090ece1d942be871a954b1064360883f1163225c45848cd912e2332084c61b021127a63b4876517221adc5c648e38b060a52084c61d0211235657e807912c522ee4f48c42909b213474644f380fa01fc49044b98be217e42c485ff0a361dac3b4876504860ca45178151188e311462586b70cb23a32194c8bf09723a42084c6190212011403b87690eca1d6c30185ff0be2102c20383f90a360c5c246826b11aa268c3d48e571baa385473c8e8d08ee2e1c5b28b91171a13b427982dd05ca0ca437586fd11761d2445e88e291ab011403b83f9081609ac2f88603091a042420383170bfe146c30487690ece1d9410b834b154a286c55589d7154e28bc23b82530f522e445c68b8f1c2a235473c4aa58c12011403b83f9081609ac10b810907062a942a58aa0955701dc1fc840b04d617c4301848d0bfe146c50d89d708ee22fa517ce5b145e3a62553caab1ba92a96084860b0c121d9c3b2871b0706153c2a58dc3154a3752084c61902112a866e184771b9d201e2f88603008a01dc24686090ece1d94228849517222e3c5c492050dfe3a522edc40107f20a541c54495954212547284109808a01dc30586090ece1d9430185ff0be2102c1fc851b0212395c6ea8e790bb6098c2468e8d08ee22fc27683290e3a0e0414a43298ece01146fb824b171e1da45c6876517221dac5c5875b08020fe474c87010dfe2db49448b890716048c3fc8a6911921f9c69886890652190440345db8212395c02280770c12180c2fc85f108160fe454b8e99091a09ac10b837d0b1211ec51844b98ece1d942fc85f1188631044c987010b120df45ff41098bfe17c428d804500ee180c20583f90212098c24689a30f520b6c25c884d154e2aac69887e711921fe410185db155a135c57984771bc92bce3b58767171619245c744b98f520b6c2f88603008a01dc246860b0c121dac3b487670eca2e1c5ca8b9b17322e5c32b8dcf1ca239cc0de84730fda399c43c845110ce153c25c84cf0d162bc63558e889347268c12582531be5268e4d18db29563092c9124aad954e176c10182211b4613dc6ce4aab9b8613dc6e34aa79bde13dc6f44aa5a4da371a511c4190d27482c3fc451f8816100411c41098bfe17c428d804500ee182430185f908160fe428f84d7152e1234135821706fa162423d886302121a4c14e8aa1117e176c5118dc31ca6094c9024a23808a17fc2f8851b0bf216243018077091a11ec4318a231c6a2a8e3a0872900cd2a8623a84771c8904262f885f90b1201dc1fc840b04d6101c18e810904a61ea2349c04500ee182c20685ff05520ab41be81030d252a5e30586090ece1d9454ac37f0e392a4e1798d5d251e351a547c94f00f22b5a28fc04500ee102c1fc826b0a3d28be27b8e7a8f3737641798d6e8a3f17fc2f8851b008a01dc304876b0ed2180c2fc840b080e0fe410b847906fa162428f82db063a0a74246847b10c6) (ReplayFast.packedGroup 6 0x396c72487650bf217c47228585092a15646254251808a1da43b285ff0be209424a8c63b12891aee30185f1090a39bc26d85f10bf2161c2ff851b1cde39ec51786bb1b21251e30185f1090a01142ff840707f2373c6ea8dc51bb211c431d8147062e22ec28d89458cfe183a45dc65d0ed21d9445d451f808a147a4a1c49508e2343a49fc7670eca31045ff87011885130e261860e88fb17fc2f8851b0c060d2c00c848d08a2153c23e87411cf2347423b926888fb1d94621847708fa344a495c6030be212144c98495014e11c46878e6b04be1d044f749298bf217c437e85850bfe146c5538dc508e2264a3bcc7790001249e2ff85f10a36180c24281511197007443241518bf217c437e85850eca264c465847106fa39ac0a8874118b9249637e87690ece1d942fc85f118c6319438086ff181a316448bc37d0b110f262cb8e910ed61da430185f1090a39bc5ec84db0791245614a8a569227005c68c4439887225bc3b387651341235670782e91d1921b62fc82950be2162c30184851b1a3474735849504a6157c5c44847880e0fe41be82ad025e03bc18e4821812604ba3f7c5970cb22f8a3d0c09f01091e7e205840714311dd690588108dc301143b487650bfe17c420383f9062a1474370472b8c223742373c34b24b11a2e3b387650706238c3904625808a49da2edc011135117062ae84bc8a9701143b487650db61b6429ac2db09d6273a298c0450c1d147e341860e88d720ac3d044579e2a06f2191c8790f3d09e627f841884a319f490086da848f00440b2c4350c5d051e3b387650d022a52084c9cf15261e6a081c55d097d011630d861d008903b690b8df2808b03b4022872b028d01160768109008a01dc30486030be2102c1fc848d04d6085c081849515420bbc2a541038c12011403b83f9081609ac10b85f10c06123407681090c16103430c810305de0e0c50d824702ca05fc09280f10999091e30c804500ee0fe4205826b04f2073c3b38765100e37547358e9917222e3c0dc86ff0fde1104415885282cb0fe407684070c320c5c32e8419108221e43f683f901da101c30c8317008a01dc205826b05c609e40e7876b0ed21d940b2884710421ae45ec81bb1b9d05960228077007d040e1fc80ed080e186418b8609008a01dc205826b042e17c4301848d0a96370c6ea8b130cba48a2076c61d0c36042402280770c12180c2f8848d01da040c24a8aa1155a0bbc2ed89fd05b61dd2081c04501da17c43018077091a0424304810305de14c430586090ece1d941c0871c8207011407689a30be2180c03b848d0ece0fe4205826b171e1d945c8840102060e2c5b681650e022ce45798e8682cb182c20080ed07f201144d1810307160aac13c81a70a3d040e084860b0c121d9c3b2871d0e360c8c55686e681db17c4301804500ee12341fc840b04d6182420684010426085c1be8103048e03b424a844d251a115c0b28619246a11dc72b41658ed2011403b83f9081609ac12882790c1217c4301848d092a1144084860b0ed61d9c3b2862502ca01ec4a58949128a1adc4a084c10d122bc20b2c76904a21dac3b387650eb6244c5668ac715962afc51f849f04f617044a2853502ca19ac451888084a32b2403d894681db03b430c8e3c81db091c54b804500ee0fe4205826b01d9091e206804500ee18241fc840b04d6085c1be8103042617c4301848d0ed61da43b3876508021a2c24a8aa100fa01fc053844d04a2091c63c8e51251a115c235892911fe24944958927074a48d435c8917053a4adc19789148d1701143458619100f37541298e8c8d17103402280770c120fe4205826b042e0df40818213152e17c4301848d0ed21d942fc84070d6a1a2c2c5844d251a201c18e8821108e1adc07a88d4908f2c1c03c896890432c0c03c8966900f011403b83f9081609ac30482130be2180c2468a970bf2085c1be86b50d16162c226928d081a040c13c860b0bfe101c1548141100e004429148078cba1da43b28a8f13be310a345c609008a01dc1fc840b04d6085c084860b0ed21d9c2ff85f90be213342658523100e0a743454807808a01dc30483f9081609ac10982790c16101c1548011028119763b487650cba481c2cb465d8d6e1af45ed42798c3a09e432e872b0c36051a395c1090c1618243b3876508020fe438e871b0b020e120a3c045134617c43018077091a102c1fc8263021218243b38765080e10041c3814705de12545c88b8f16da1c0430c8e99062e0b8a0a3c40107f20e1c02289a30be2180c03b848d0816098c3b587690eca051c5b68b7316ea2de43ba86570d7248d232ec61b04f2042402280770c1618243b387650c0617c4246865d05de14c42c0871a8a6317c4301804500ee123420583f904c6268c24a861901da39ac74c89e31bed03b62f88603008a01dc2468769171a042430587670eb6101c1fc86b505c626dc4f4831d0e562e1c06d829d01da1ab4403920516be2764260853101962e1232ec04504f2268c2f8860300ee123420583f904c6182c3b3876508021974556838b0c320ab416d877517222e3c5b6872b0e023a623bac04513462a840de87e711921fe43ba8e5b08ee3a423bac82108020fe41c58775127e0d7c23b8d7e904337a423b8df28eeb268c20583f900ee098c3b5876516e62de432b82071be51cae3b387651722)) (q (ReplayFast.packedGroup 6 0x153c0a3826b0f7e125415d8415108221e43f6820d11760b8c3a084c104a621543558dd0841b375440381b8828f17c40478603090a07ec2ff8146829f083c0a8408f808a1da43b581510c6218342fc85f10816101c1fc825704d6023c2c5837d05560ab4108831d034e1e7a047c15104ae042402287690ed618c40e7862f084e183430185f1090a1d94266884709d6023c16d83211baa37646e78dc51aea33f4550881a811f054412b85f107f21034084860d108e05f42ff84cd0a46102c13580450ed21dac3178603090a17e420082ad041a004409f814f00e621dc51a8329011e21b46ea43299cde36444508cec84af18342fc85f1080e0fe4107858b06fa26f2107c0450ed21dac317860d0212180c2ff85f1099a249429141518c0617c42428109008a102c1fc815104d605143df849503d6083c26186030be212141fc840702a2051418b87bf092a095a15dce8d1cce1974915420f87f2101c18b87670eca083c128825709d6106441d88c910960aec735880717222e7437f8b8e85770114171874104a621546e882718cea183a12bc04511763754403927684a323546e7420f8ece165c5ee86ff17ad07ae1fc8407062e0f220a8c6030be212140fd85ff028a051e00b8523028e399c7468e9107f2101c18b8dcf11aa165c3a280770eb6005c45d8a25079a11a44ce82710cd6095c44e88e11019051e1fc8407062e005c4f583a31176165c23887411cdd051628f8109821218ec0a286790a61051612385ff0be2146c084863b028e180c20383f9062e05147288e051cae370c17482950b2e1a2c24288bb241e195c35b899c828b042431d814707f2101c18b85ff0be2146c301814502a2123422888e31b9e375467e84771175054600b8145021218ec0a383f9080e0c5c2ff85f10a361dac3b4876710ca0e8c2cb8be517ce2f8c0a8854f11c6373c6ea8dc70cae49b20a8c63b0ece1d94390871b070619cc14a86891ba10516084863b028e0fe437e80450ed61da42058947122a0e0c10b826b0c5e18c400b8427039e21941d1832082131dac3b386030be2101c20081091ca2396c0a282511c0a05444cf8d9d03d6083c246863d0e9a394c1688e4d056a1ca40338bbf0cae2eea107c10903d6342c724814504a2381472d8e510ed61da43b386030bf217c42428e450b0a156424a8967087231146238c49069619649328b891ca6083c3a641eb803205460a282510bb61b820a2ca6d021301143b487650bfe17c4084860d028a1b642ed851c828b0514084863d0f360514084863d0652250c2ff85f10a3617e42c28603090a011420583f904d622fc5538a2f24ee28c412984f71a25051630185f1021201143b4876b0c5e18343b285ff028a1b64492851c828b01143b4876b0c6205144cf81ea828b17fc2f8851b00ee17e4084863d0b0a180c242840707f2136c2ff85f10a3617e4084863d0b0a180c242860d108e051435d81511252244c23884b882130424123c99f008a1dac3b4863103d707ac15d41098c06042412886e1008a1dac3b485ff048d059e022876b0ed2373c7078e731cce15640b384eb097e2184464883b23e9059e022876b0ed21d9436c86dd0ce20b6c3188e89039e06ec3f687e710f223244338811097a1a6c14b41098c0617c420383f9021212340b3839f0f36176c18c847d1d22385c74c8d2108ee274a2edc0450ed61da42ed447d933e17c4301848d242a17fc28d840707f20c64432847d127e11dc6818d1d104633ca3cdc5f10c0612342ff851b0652250c3cd8e99145e22ec0e388be8f370ca42fc85f10b0a17fc28d88cb12550e7e0b3899f0be2180c084848d081a17e4205840107f20e7c22684510b120df410a824100d6049c00e817e873f17c4301848d0bfe146c20685f907f21614194892712863a6435d88bb06fa0c240bf812e865317e42f885850bfe146c74688631a31059e2f881090bfe146c0b389d70f7e2aac23b8aa704a618920b3c10907f2102c13585f10c0612342fc816708a2245c10b416782120fe4205826b0be2180c24685ff0a36059c7488a2f128622fa0b3c5f90be2161408483f9081609ac301848d0bfe146c4b48a3110c60512084c0190bfe17c428d876b080e0fe408489d7062e059c6ec8e171d3228bc174859713822f8a0b3c1090bfe17c428d89d7002e0fe420383170bfe17c428d8767074621942cb8be70e821c0437f839e82130ca42f880450ed61da42fc840708020fe408484510b120df400b8215063a18c430782a50cee2312084c5ff0be2146c022876b0ed2119c0b38991104228bc2ed8dd91d321dac20383f9063a1e6c3f7810893230df44b0c097042d20860b380450ed61da441085db8bb618ba492c011086920862f885ff0a36219449280450c1e19dc4108741248d2086033868912c1059e0228dcf1d223a340b3837d042e090c93b4329803217e42f885850c0612142ff851b080e0fe419484db93ae0c5c26d83c99bb2385c74c82e90791136e1fc8407062e24a426d84711cd6272c70344db8bfe17c428d8993002e2192194c5f90be21614301848500ee17fc28d814512d228bc73786bb09b60df4410832892d317e42f885850c0612142ff851b12520544489847108720df425c49139cd613dc72f44b98c0617c42428045097249da0a2c5f90be216147488e731cce1564489814492cf) (q (ReplayFast.packedGroup 6 0x1212578c4fb10692b6e23a8acb849e1912564c731158f1f1c4e84ac183fa0a6255fc7431b0a482423a824f0c96080a556c34b15571dfc1024aa1801204cc03187450c6d295e8b18a5723592a5e112800914392a562758a938b02245a536c2eb053520ee10c883a94af0b241554a358ef21d5408c4a31875e09f42074a2f85d206da4b0c7250e3a168c4b04a2599be3374207420f800a19aa0dbc20f039e06da3e6c2e9052d06de0db87e90fd6482492082030f9a0a5a50ec77f0405286e3088f2c9433115478d4a0d88aa3c3a414c681058a20a2107c1ad03560abc10c8297041e080a4e0c4ff138127f61a08547020d27ce14484b893df0abc0d649eb91621faa4f4c2c90359277e397859304d9276610c81aa93af13dc20b49d58c22467a4e9c6112225272e27d89c185e620d24dec2c90551244e0f982cb035902ee25680ba8ca313ec32847dd8ffe205c3ee4061844a0182452c9130c2626dc4528644936f093412790ab00323d924d4d23d14062682390c72110a5192e21e864b0cc5194617588348c8b191432186510cc6080c400889a934311c48f58929088126762388278932b0b6c1544993a4821de24c8ceb9000a3f224b4c7230e3a0f7432e49678e4a1c6c1d6848e92c30ecc2474947867a11f249fc205063f083c14c431b863e0fcc18d492b86b21a520c3c5bb030d24a62a784eb122d249e2b585750c0d24960068fd4922f19fc2664915816601b2489c61321ad238e002877891c311c421e884b241647aa46bc4ab0971235625284b8919718447b748c9a12e13547e148c5825206340a58606917f135425d45e38ab6178a45ec3230ffd22be1cd84ba914b11d47b284711143006c86747ad803e409a322c43d0f5a214c32287219002080a38fc7210c1a1c7a44ec24f0405225e003877c9117006c444c01f1ea9221e00d801f1eb1221617981bc91030ba4123487f8f320fba43ec54f088121ee45884f0904f1e644134879849606f243bd1f1040521ce0ec826c868f18cc317834710e314fc23e486d8696285a433c613215521960038ebc90c70ad414b48598696283242ac34b054d211e004877c9083092c101483b839e06aa41cc77d04861ffc1014837a3ee12ea41ac0fb000a20ce07492950ef120c63be8817052d20b63378853087920ae002866e90530dac15548238596078c0d64821852e032c25d481d895a02f240dc3db02fd2066002877c902b027c03045e38882178c3dd480d89aa0adc41748078486080a3f9c09f000618dc3a2806086131a0418482ac8fdf0c2429347e786b209d23eec3590f9f0a6410287cd855e08640d747c18696081a3dfc68107020aaa3dac9f30cd5032606880c9052e1ed407447bd88aa10f23ddc55b097d1ece239841889e31b0c25f873f0a9e1c920c3c18309e104f60c3813c8dc31e3c37047b18a661f022c6c75f0b191eae04789948f3f0cfc86f46ed8ec21bb2375c7610dd51d263ae87488e971d743a546e98ec21ba2057c189015d19b63b1866c8203061c08040fd830e03f207fc18701fd1cc63af87308e671d7c399479b907220a23ccc8850fb919be415866e8f2b20ac40c479390561ef23c3c82b0f651e0643c87ce8ee321e43dd476d90f21e523adc8a510b11cee45e873a8eb322f4438475791c221ca3aac8970f991d4e44b87b08e8b22bc3cc473d91921e4a30bc88b0c2d1cee44486168bd3221c2f44739910217a239bc87f0bd11bee43e85e88d7721ec2f443ef906a0fba345c83307dd00063b680008cdf1e04000466b8ee200020b4c18302d105ae0c1816a815b0624056416d830605b232ec7650f55176e3b3873887731d9c1dc40bb832202ea055c189015514c63b1881c827f150c09f4141867e050228fc76721e1136e19f92ac8987029c62640bf832202fa05ec191017905360c6814c82ff062c0bf417b831605ea25cc76b0cdd042e0c7810a820b063c0824107831e041a247c7670e7912263b2875888fb1da437d4179831605e20bec18b02f910e63b28756881b1d943aa43c98eca1d4a1d1c7670e750e7e3b38736851f06441474329811e37a2171c1dd07de20c415dc8bd0fe509d614d820f040909b61f785e9256620da133c82d07dd095e1f78839106d091e14d8207041f34bc40a420d8882178c25f41eb89ee1564934414f891e17bc244410984ce0fd4136408f848e07ac047804502122cfc7268611029e394a0f5c2470ed2023c0228765021219ec36d82db0f0e13ac3b58b3f0c5e18c421381cf0642372c3088dd1029f135c908408f821201144a8808e828b17c4301848d1d1a346424a88ba811f091c08480450eca180c2f8840b07f2023c7288e5b1cae370c50d87410d06183c31e8257090a342c135849504a62e42047c1090c0617c4205840107f2023c31e8145029e123413582ef04e9053e047863d021201140f58451098604240478145029e07ac31e82ef08020fe41c48217048628741fc8407062e165c90788d70d6e22ec32b899c83d70fe40a2808f0c7a042420081eb0afe0e244b041eb811e18f422780450ed61da42ff862f001e04fa0a8c243042d053e6e7814504a201143b587690c5e18c421381cf0642005c1e64145811e18f40a241479176029c3d4408f821201143b587690ece180c2f8840b080e0fe424281510c1a18bc3188427039e023c18b81eb029e) (ReplayFast.packedGroup 6 0x51e223860e828b01143b287690db200fc205840707f21d04021806704aa19240a2831704ca051c36ec4450c1d051601f80450eca102c200860f088e05145ac43ed87da2cf452f43ed89d6390402287690eca1b6c16d86dd1bea38441f68e750f1e184c5a146dd8ed21d9c35586dd0f1e2fc236ec7690ece1ddc35640ed807e0114307863d0802102c11c87690ece0a5436e80ed13ea0a743568b871b5103b601f863d01d91b763b48767131a39cc74486ab0d5a130414e8b46852b00fc222844905291b4624184508d6f089410146538b8a0f3c42b462591c64a540724603949a03744c045ff8cf24a922cbcfc70e9513f62c08128892b2d14530810f156d107e51e8ab902262ad220ec63b070608521e6c99f1b4909565c18254852b1dac3b38295169a2d5c3238b54852b08643b5876723f61fda0b3c6111c6905962b09209040a194c385413f86be081a01fce21008a1dac3b4840b080e10041fc813f02ca059c04783291be2402400c8631133e1b4401f8d01038208e423987df248a01c20b3c0450ed61da4010801f02ce269c3ea4167808a1dac3b489a702ca00846ea840707f2007c18e801b19fa388436888bb08ea373a0b2ce21008a1dac3b481b10c6218bc0b3801f0036107420f803f134a1f5471e840707f206c43ea831d0be205fc45d87a9028e358c68c82f302ca2a3a0b3c76b008a1da431784270c62073c0d8813f011e0ca40b380171a9e0a546fb86e10faa1fd4199c4eb05b60c8214ac4ff05e60c820b3c13f0652023c0d88b2b1a0105962cb876908ea0ccc35b8e8c827f05940b3801b052a059409f8dbe83870b9c14b413f827e086410187f923da0114906416782ca07ec20583f904ca070c00b8165027e08640b342f18d5a1caa0b3c4951c420bc4022876b0ed21d9c3b286030be212140b387ab0c6218bc0e78427079a105441e92091b0a0814220834b0a9e25bc38f8dd8879b07ec8f4824d0799059e3b5876702ce2e3a24ace21008a1dac3b486310c5e073c21384951b861eac8eb449588e225d2178ce4d1356372c0fd84fd0c49070e0b2813f043238840fd80450ed61da430185f108160fe41318487052a080c3fc920b23da18c431781cf084e257459f8b2702ce105472641678e42191c5c5416583f61004205813f028b267c11c413f827e267c09f8021003a268c17880450ed61da43b285ff0be218c40e181c1028a148c28e867b0db5051630185f1090e1da43b286dd170a051c0a2413f808a1dac3b4878502ca13ac0fd89a308160fe413182f10c0617e4203813f003e00543ea80bd063a117c03882950f522dd209fc1ab03f6268c20583f904c60bc430185f1090e0a540fa813f1c9a342c24a8af2827f07ec4d1840b07f2098c30185f1090e05942758e21008a1da43b2813f0db219e40b3894313c504fe3b580450ed218bc4d181fb08160fe4131829502ca13ac7108407143e0c5c09f8aa7109a250c312416582ca01143b587690f0b234c3c2429583f62ca45b5416583f6268c20583f904c60bc471080450ed61da430185f902ca005405e862f083e117c0388b9312da25e41268b7e82cb06ac0fa8164827f180c20589a3017a07ec17880450d06183c26484cd0c7e04fc2c08071052a25e20b2c60302c91e16022876b0ed2102c203878496eb3a0c1128ce8943f1ea46ea8e5716fa18924d1c01b0c06003c0b2c5ff0ed601143b4816485e301143b587690c0617fc178801b001e05924bacdcf1ac60f361e6832105b6287c17987f51d190f3627587d5079925760dc8dce85e307ec71086030bf2102c4ba802105e2005405e86d108be26340388d191346257459b497583f6180c2f884871c42102c1fc8b8d04d2346473e8495007e25d45ba8070967318ec59c47d5808a1da43b2840707f21b743ea86d88a331da43b28518972f305c0878a9e972b0d6c12347f78ed61d9c3fb4b938816101c20083f91c5611544be4b8d8c0617c420583f9091609a44c64b879cfe08846fa4b859d0608846d64b3f80ce1dac3b38b3f171d2e0e021864700cd2dee2bf844e965f22f404349f593ea2cba5bac4531be6346439089a3133e184c6d347df8c0617e42058401047a118c4ba8af30fbe338c1278cce8fbf115411287df1be52dce27584168feb01143b487650fe92db611881aa96d7268c68c4b698e823a225b3c26f0bd12d9617489ce96bf000c3bf4b5d839e27ba390c72108792cce5998df296b7055c0434b53933e09925a8c25303712d3e3e386fa9697484c3ff4b43933e36a259fc6571749261e3388677167e261c71e4b3f8ce619c459ece410e8238f24c3cdbf080e0fe418b89871c012ce61c18216965f2db43b58765165e2de259ace790e8239ea599cdf90e8237da598c37d042d2cbe32b8b728a33146436e41678cf219f433d81671d212cb64fb81ba9657023c24a8b2a964f11d42388d0a93c7023c205840708020fe459389e31a024024595c9a30c49278e59489e30c4a3762594c24f049a33f2593c3290f56278c72d498d8ed61d944c64b2580061df2590c29d035d239645188e4931b2c844c68b409643029c3b5876516a219645a94b1f8b3e162a58ec3b504792c6e14184b89633150c29d8424962f19fc2c084ca9407280c20a4b15884e18ca589c47108792c0612688808c8b0934238864491030d644404afb8baa)))) (q (q (ReplayFast.packedGroup 6 0x23e211dc23b07fa08fa4d7c4731409149613d849f0f4503fe19a853901fe26bc05645218a4a17b42904a2180f20f2c0b646e9866a1ba20bec683144e0ab479b83d502fa14445104a278d060f6c3b5817d144317342664237846a08dc0334a1f87ba174436b84888bb70ecc2ed49f58c424afa4f1c4f9097526ce25880bc9357113c25385c90919269e1188214934b0e7c24785eb0b461224392498d931a269423a847722d526968ba847322e1268e1f185d902f9267e2d183a2930308ac4c04999842a085c117822b04ba019a4c6cf8f1f1211c47c5498783ca0d0c0d64981845e18740f28209039a0f440d6833700cd22ee11888ba92f318642ff48bb842608541c688ba871f16b41c749758bd611924b7c63d07c20f5c10b496d8c7a0f641e8821692bb1c7c3928673091d0e3e1c783a3075a085245dc23116da1fd445d81ae92872d3c39848c5842a084c0d581af10920e9c46248bb874e22ea493c3830259234e31e872b042623161e988bb84fe019a42bc5af02a521362d58152909306bc19f81aa83e307c40d547f783e206b23fac23116da0cfc0d747f18a76148a3efc1ab075e06b23eac1e503551ede2ac84be8f5708bc95383b1035d1ea62ea84388f4b1754244420d8ab208323cfc57d122d1e3e10b83a904251e1e23a84408f0b22c444a41238756048c296477786721c823b9c2170e42084a3b5c3db01e61da62e9817e8ecf11d43b2c4411df6021a395c63d04291c8614283a900cd1a5e0f2861d0c691a1625e878710d1181e0c5818d06fa049a2fcc4f924d117c61c381268bcf06440c5818f144223e403d89988bbf1a0c264454b8ba605e228cc0eb0832130e3c98842888b14ec207c5cf011d102e2be844e880f1a04155440185ce2cb21fcc639089d0fb63668946879b17842f285e70e020f0c56443c58a2e19ec26441db8f6e095c17281da865f0cbc34686e8871f0edc1d1438d84260f4c10a43298b42169c26542d780e601bc14380bc807f00fc51842d5807e2312168c03f124d094601f87a4836b00fc3cf4167807e0f12047c03f0c0d019e01f840e808b0e341f8838e80870b5c1fd82d4807f010c0228849007d011692f8043008a4a943398e34807f019c01f80430c721d9c3b2840107f21c6c38e85830709019e01f80430c7201143fd4043811e019c0da8042814f153c2338450811f390404780a70ed61d9c205840107f20b44338867d070e0ca40b38df11c1a39fc1ad8251183619645bb8615079a0992128c08f02ce37c472080a705a219f4706835b04a219c473f840107f20e1c3b484070dfe499434b82d31769059e053816705a10ca605382d10ce247f2168cb3d1c5d09460538e4105a20ca433a867b07da094473e87411d050fb65b48e9284a30b4404780a7065219ec5998e410d060fb41ad872904a10fb61f68e0e84a310041fc808f014e0ca434183870cf60b443b587670816101c60d8445133e099418b8b77179a1964128444588020fe404780a706521a0c1c382d10cf62ccc7208767081608e45a48221170a1d046d3432985a2029c738854b06510b460538e4100ce0b44338867b1cea1ca473842d180ce010c16886411ce10b46033808f014e39043b48765080e10041fc86750d060e1c52f8df11c1a39fc3f8835b133e307c168868d176d023e053860d007e01143b587690bf217c420583f9011e130c22286830a3209ac59885890bbe11ea28cc01b011d111671584c30a3212d405384450d0a261c71746e18a9e11ea28cc0a71c8214647078e090cea19ec7088aa31c291466047801b0a31152e3388a268a33130c047803f014e1834022876b0ed2102c20083f904d6085c1c485190bbe0bba28cc0a70c1a102c1fc84c3011e09ac10b834b1b8e39cc689825324b20b6c17482e71cf214646ae44d785ce094c92c44c38042023a222c0a702cf19c40b343ed8e823852194cb351ce50bc65cb8b10852b044454640a7807e011479980a6840320ec100425593260a6a0a2cb7716f21bfc5b840a7814e38aa076c7730471029e71780450c1e390405380ed0dfe296a076ce41014e25bc022876b0ed21d9c3b2840107f2019c0768b330db6051432c8c1b070e0a74356922e828b019c0768b33008a1dac3b4840b07f2051413284c308ce18bc02287650ed21b64205840708020fe413290090986152c20d832881db00fc3b5876708160fe4076814504ca130c5d284450c862e020a2c14500ce3904053896f007e1dac3b3840107f226cc1c38c1b0cae3014222864317f5051672080670e82267c37040ed9c82019c3a080a712de1dac3b3840107f2093432c824f18360e1c07689b300323472076c0450ed21d9c3b28dd50db60a7417840a7807e01143b587690ece1d9420583f9028a183c1f680a704aa1b6c4d982db04ca03b426b8295098611245cf865918d1130e2618b3e852b390439487011ba209340de87e92412193c10040ed88160fe40a28255136609943b480450eca1b6c16d86d909d6390430780a707da100411c8295131a08846c9824d037a2cfc39487010f0603b212ace41028a011430780a70e820954370c6131b59095672080a70e82135c90f40a7807e1d94205840107f2010c03382550c9211142238c4b16b2029c11c8b5317410fb60a286112422135c6fa41458c22390402287690eca0fb436c81451c79) (q (ReplayFast.packedGroup 6 0x2bc06187a715aa1f2415d86ed0d321a1c4a94101866209dc018818b031a0ffc204804d00a604cc20f810104821f0c0c987db0d310b8e198827700620fbc405849b078109ce12f83310322062c087892304ee00c41cb81810c0a10243ae83c310160fbc099849b015e127c24b4265831603b408781911246097c0568181031a0ffc2fd827304ca0f9c1938335065a2b645878ad50c522c3424f836102420efc35a86cd161616fc3a488e70f160b8c292c6a5091d0efe0c5818d021e0d8409081911246127c1cb860103021e344a382e316221c7c3438e970e62236446d88a30f161d1c29243618be60fdc365848884cb03b4087818b031a0d841df83bd07862b1456c8121037f06fc40f826490ff190474242658be610241fb8264903f0ffc2fd83a30edf1b5c2474265891210e413286790d1b18ec391436181da043c0c8818b12461814204836104f6125e25c8b0c86c303b408782730322062c491839704be060415f83ef092e126c3b08af706c218b458744db8e622c421b0c0ed021e062c12f8191124606041398397057e125c1f7849b0ec22bdc3158b0d04ce1dbc12b88dd11860ffc2fd8361091e1a1c376436181da0e5c08780ad031606341ff840905c62c442c687310d1a19243438ad5083e136c0d38291047207ec1b047618066127408083c1826602ba139c18b0ec61d845868629161d03b612f8191031606040c683ff0bf6293c48683c104e62a7c24780ed0d4a1a8c5398a9907260cb4065853318ea202c52e8629153609ec15f8497020200cc3168a90901700c413b872d94be0402076c18d04e62a7c12f8a9d066a14e40c68a9d0ec217ec1ff83a3091e19cc343818b149e0f040c8890d0302181420486ed0972230c54d827b04ae0e541c98a6314e61b5c39286090c7603b236bc5f307ee1c3c17ac74d091109ce0c5818d149e0f040c8890d04be18141cc82f5153a0cd429c86d704e61c9c38f8539066a1d7c2f9818107ee095c46186eb0d6a122236bc18d031602b42f983f71d0a1b5c20681210316063452785c50ebe064448681810eb22a6c13d849f04ae09b4461872d0dd91d66302840909711b5e3af818d032224340c086050d6a1bac461825704e709cc13d8a6313e62a6a347c67d055a1b5c34742f58e4e097c17a871f015a06340c8890d0316293c3628cb3006600c4548862d14b91b1600780111a3e055c6b642f58be60fdc24483990ebe1c9c0c5818d149e0f040c8890d04be02b40c086050812063c35a86c50d961b2453d80f701ba0c9c6b68723097218ec54d8d4d04f60d64133881f05e902b62f983f70dfa10e405645038e6e1d6428146ff8322062c48c827b15d51a2e0c5818d15da044454542958316063414a4689831606340c789770222263a17bc18102890bc6055813301f90b8e087859d1621097e0c5818d031e266c0878982828b1d8419a8539101502b62fd83ff0dfa0e8c0c8818b031a181409082f10dfe255c056814504e609ec4ac89f3182505160c68a870bf60ffc37e83a3182e16741d2818b15d217141e7818f141206444ab875d0302051412b88c304be304c1718c150c4e2fdc24e853704d90b8e2fd83ff0dfa0e8c60b818f141214e434486ec84bf060412b88a9032214944ab414583162ba42e2818f141206444ab875d03020cc419a8b23182a18a4609849f0c5a1e8c5fb88a70a6e1e2a056c5fb07fe1bf41d1818b031a048417886ff150e305c1d28ae90b8a0f3c0c889570eba181420484b91826196413d849f028a097c0c78a090322255c0c58ae9030210241fb826504d201dc43f8bc9037e2c8c0188331015a1e24345425f8bf60ffc37e83a305e21bfc30284090972304c32b819112ae09ec32c874103162ba40c68a87182e0e942e283cf031e28243ae818107ee097c13581b105c62c8c0df8bc901ba0c9c133881f05ed0b8e13d803106620b8a12fc19112ae181420484b9182609ec0c68a87074a063c504818b15d2060403b801b04be21fc5e486411c963a046e49259139e382c06f830d1abd21fe06e832710fe05b2178c18b031a1c1438082f08dff062c0c686ff052b0a545774b85866e0c725c1c4f7117d2e062a7845096ff0f84135862109112df613e824096ef16942964b75a1b213547e44b7186d20aaa1a0c18503120172085c3410a8e042a5b5c24f0cc52da631e844c850f01ac42b40bf850e02fa3b2c47504a61d92072c15701c92cbe597820696b3113c250845096af16842314b558ef21d4c9208b5381b2044c14c4b4f88ea29ba5a6c37d0e5517662ec840c96930bbc2bf860d09992d16130825b00cd2d0e15583370559259e31c89668eef0f440d7877703591116250867f065219fc48b844509952cfe1ba8307055925be31e83f106f225bc4ae482787820d94413816a967b07943194b358c0a17ec22f8b33832206340374b2b8322062c20483f7013600641324b2981ee007c28d480d89f20b9c4064b2789f20b9c7344af3884e073c31a4ac9a516105255ccd970c26389a553cca70c26323a551c40507fe10241fb8a250afe3302547c67b0c1d29860c8818b031a026c221806e94bf125c15f4a5b874a1cc2518c6ef0c69289e33b82a8938701e467c49218c0217ec4e1473d8e7a19aa0b7c16f142e23e609385a502a51a7e31886330a920d0c34f847d0cfa0b4a11fc92101ba) (ReplayFast.packedGroup 6 0x25c0c680c3008e04540c8818b022623fc3ac8a51093e1d8c0c78971030202ac35286a914a6292c19a85390b1e1aca055c5fb07fe0e8c04b818d0186011c08a81910316044c47f875914a209ec3b1818f12e202b40c0860508120fdc5208393065a03b4090895d078618e431d83ef04ae126c474874b0cb228fc134807701560134231823d148e015c20f40ed8bf60ffc1d186730e1e183a04bc0c3008e04540c6818b022617cc1fb85b50b72155c2aa85b7149a048407e8a48808f06440c58605081203b448c8047093e12e457540478c0a102425c80c30d12011c34585390302062c0c680ed148a165407f8097024216e43c588a711820cd40c8891915d61bb43088530812f030c34480470d16062c0c680ed148a16542f9818107ee025c24486b5028903f624484390da61b3c07e86390c1d03f62f98605090a144c72e409781da062c06185b715c61d6437f85b515ce1a24023868b0a720cd40c88919031a29142f983ff0c0a17ec1fb848908721ad436786eb1182097c56f841b15f618e43a6848f0e45011e07f818b01da030c0c680fd012e011c2da85b915ce099409040ff831603b4056818d07fe17ec3ae875f18f604843b78aee812f062c076818d01861a24297853715ce2b7c132812101fe189c37f818b15d603f40c8891908120fdc3168aaf00620cc405787a709360aec45381dd0f4606c432c8657157a2b8c04b826a81ff062c0c88919031a291430285fb009a01542328ae081fb062c0c88919093e1274575862715bd011e061818b031a03b452285950322246434481810f161bec2f488db257221ac023879101fa2bac3148627155e2b7c13b83310ec103f6061818b031a03b452285950322246434480ad07fe18142fd827b01fa1a1c24782950b1a191c3248ae1083e03fc56889b50203013423240ff8316064448c840507fe03fc02680af00620b640d38aae81ff18142fd846481fb062c0c68a4507fe17ec52d8aef091e1a8c57280c509b903b606186890322062c0c0818d07fe17ec08885bb120e03f4090875d0eb22a2424f80ed0746123c4ae86870c7203fc34586a30d4a2a0c538858f0a66032c37d8d3910d6156c26c40ff831a030c08887590b76062c07e81210eba17ec1ff80ed091e1a1c1d1895d0c721a2419a8539032206344838a89093e060430285fb0dda23043c5859108be2a02076c191031a030c08889070eb22a2424f827b031603f4090875d01da16ec34480ad03020a5438f85931d0a03fc34583350a7209b43c5872f11821bb207fc191031a241c3628cb3006600c453f862d14b103f60c680c30222181420480fd09722a2207ec0c30222063409c8a6501da064448385bb0d1217cc1ff85fb07ee122421c80ff0d6a1a2c29c81010b262a34247870f0d0e03f437486d30daa22dc5428a75115a038c510413981da030c2dd81110d1217cc0c683ff0bf610241fb848908721ad407f868b0a7204042c98a8d091e1c3c34380fd0dd21b4c5bf86d5116e2a1403b8a75115a038c0b6410181861a240c8818d0222241c24f85bb05ed03fe2f983f7091206440c68111120e127c13d87630b761a240c5818107fe17ec0c7836104ca29d407b8a8501ba0c9c6af852f0dde123c6b289df052903f60c683ff0bf6164c2c78a8d15061a8424740ed832206340618111120e1a240c583e9079e05740ac83cb078e04845328a750eb20d84544868b093e03fc01881bf14b1030e0618605081204040c780c3141203b460a8539066a077c0c68a870322255c0c58ae903020ffc2fd840904f6127c09e8b970746123c339813b01fa0e741d0813502722ecc5a389b1004a00c459181a7028208e430e92a48277062c574818d079e1b5c09040fd82b6127c13d826d07de04dc09d849b132e02ac0ab80fc82b709ec0ad413d84f614e419a83a5027a056e0b0815f02b60fbc24d899705e104f61d2859d093e09ec29c833504da17a40ae8159008e02ac099813c81db077c061818f14120634543819112ae062c57480ad0c0210140c083ff0bf60b8c0768331064e0cb45918bc9176618a41b08c130242127c2e28273091e11f43168b970d6a2fdc2ce85370ca509ce0c78a09031a2a1c0c58ae903021a1c35386a518122e5c2cc85331285077e061860508121d8c080c4b9182503b6061839705c603b40c78a09031a2a1c0c8895703162ba4056818107fe17ec20483ef13a20afc24d899704be1f1c15d8bf704e62c8c01887b1181204042478b970c4e16742c681df1826064c24f8649015e2d1c026824084e7030c1cb82e301da09ca1cbc18b15d206341e783c702420d845e442e3831a030c543818b15d20ffc2fd839d074a2ecc2928b9684e7063c504818d150e06444ab818107de097c3168bf684bf265c24d85370ec1040634386a3172e167439840ed8322255c13b827b164618a460940c3815a06440c58181031a097c076810f072e248c06185dd0bca1784299852f0a6e14e45848b0b15ee2c3c0808265024209cc171825704ee09ec559862b16190b8e0c583310c5a2aca139c601080a062c47488dd0e921ad423e86870d46136a132c5f307ee1b242444101831606341de83c315b20d8409040c3831603b4087819112460e5c12f8405030206341ff8265156600c413b833104e604843ac8b0d0ec6127c17183bd15b20d8458781011362))) (q (ReplayFast.packedGroup 6 0x92c5ca495d88ce2da24acc81912af1ffc40b87ce84cb1bbc0d786af04ca1ab24a9c42f097125160338b4512870ddc10847fb8c721fea49dc6812549248e17981ba92330f5c24445ad8b5a119245dc8bb04621792393c22f059a06ba2b7c6390add1ac639386b0921b18e44a246b1855e1ac2483c35905ce47ca473c2e713fd23763bf91e691b7187c2ff48d988a60bda461c77f251123061a5829a916f0b9c41848ad84a6021a15ec231057a269a454c2b7052d229e0ab8359165d228e11082028fa3093c3e842d1811e0b4427084c48e971d2c14d48078432201a36ec583089d199639f86648af31df436e456f8c4e15e42b7862890ff093c50e486b8eaa047215ec21306960af242dd261116520de1ac91e68c4f1144313844e903f0b9c69843cd8fda205c1e6481d849a49623d4c6df07ba1ea240ac2eb01d9203e26a84bc901711cc53747db80161f260068efc8f8f11cc91547c389d61eca3dcc1571ec91ec623987d08f4f03ac08a829a86cb0d6c103412182420d923d2c85316251e6e3cd8f088f47089410246ff82ae1bfa3cdc00b00123f223c8c6c90dc51ba63d7880e876b1df41ac86e8829b05341d583b504291e360048fe08f173c0c0048fb48f133ca40048ff68edf3cc40048ffe8ec313544f14759a4f6020a3a5c11d0f02205a39cc4ff05d61462398c00d1fd91cbe23b82530fa11bfe27f80ea8df711dc12786ed82ae2cba375c58308a11ba63ff82048dc3137c26246dd8ffe210236bc24f08ee271a36ac8c7010d1b4e89d909b06b245a2367c24316711b2639f86668d8f153c93146c586b20812053ca05014e0faa359c84310d21112352c2b701ad1a8e3ca88d08d4319bc5aa886909791a7e1bf82148a3f147c3914699800e0034753468b89f21062344c24d1439196627c926f13c5195e4d289688ca713e420b464989ee1062323c06d00e216bc296462d845a0852315c06710b6180428e46298772023c23f844c8c4f12041dc45e980da207403945e5831a064403645e1874e0afa2eec53b09d1176618581cc8b7f0ebc1d3872a8b7312b422f45b789d61b7a2d8c30d0a4d167e1ec803e8b3b17f4291459987c21b6a2cac3d100cd0ee622d83b8881f11445ac840e8b1b17ac2f684e88aaf17dc2fe84e88a732ebc56780df13cd14de2e6817881c3038456980dd13d9038607180e11315139e26484e7099914ce1ef817e8a4b0a0405e44e78b3e13a2272c3e10871137624385c90b9e0cd226dcd9501d1136618582a889370d7c8f3449786960aea231c59f0b4e113a0e1c2b50385111620c80a7097d107e1bf82ba881715f4197844508a10fb62a7833487d3156c91f43e786fa0aaa1f1c4e70bea13921e6c29b078306f40a8c34b02a10efe23386e08773117404743a58b12011a1d0c57d065e11744b3432589f222ba0edc39b0979062619281da828706240a1439d8c161a7a1cbc003102902be30c80ae815b186405643618b3a296a19ac68309990cc633d8b3e865f18e4205432786fa04ba17bc63d089d056e1eb815a850f0ed414342f587c61762178c53f07d90b8e31e8216857f1a0c15642bb8d060aaa14ac5b1077109de2a784eb099909ce33b89bc84cb0edc12fc5a9074508e61d382d883bf11dc12989ce83bb0d9c5a241bf89fe105a0b6c2531a62199c0b0c7430fd1057e33e830d0551057633b86ae82b71c5c0acc5cb0871050e13d849f02850516310860e827b1c8c38f86790f4904ee91181aa827306440c6893b00aa298a090c79b11b9044e0c8818b15fe259403c8b8881ff19ec3dc40fd914619b2076c7410d85030e0fa81aa808f062c0c6812b008e35ea057c6ef0c5d02b63778630815720dc20c409789ee2d92023c5f307ee02ac30480af05ea02bc34380ab0c12025c0c680c3008e04540c8818b022623fc3ac8a51093e09ec3b1818f12e202b40c083ff0bf604844ae83c3074629542c983990e62236c46e861d0c361e2c12b8dd71cb214bc29b8331064e0c82057c0ab012e06340618047022a06440c5811311fe1d64528849f04f61d8c0c78971015a180420283ff0bf6123c0578a550242164c1cc83c301da14e430c847d14a502ae04b818d0186011c08a81910316044c47f875914a2127c13d8763031e25c40568601080a0ffc30285fb0156123c52a8593073202bc090871f07863a1474786470cae291c52480ed0a5e14e45268a5308fa1b1c36e845e81db062c0c7818d12e218040c086bb04da3f1c19383350e92290c52986b5128d02be0c680c3008e04540c5811301da29042fd83ff091e29541cc8593012e064447f875914a2127c13d8763031e25c405685f30302181420483f7091210e407e86790e461bec39c86390c761f1c3c487330c8e1924523841f08c608e402681a7015e00c451d40ed808e062c0618115022606342fd83ff091e29541cc8593012e064447f875914a2127c13d8763031e25c42f9818107ee0cb407684890d6a03f439b826d0f920ef41978a4306c2294a07ec18d0316063c4b8852f0a7229341328a5281db030c02381150316063408985fb07fe123c52a875914a202b438f887e8157025c0c680c3008e04540c8818b022623fc3ac8a51093e09ec3b1818f12e202b40c08687015629542c983990e62236c3c585330a5e14e45258a4d14a61a9c1328a4102420cb41e640ab8d0e) (q (ReplayFast.packedGroup 6 0x28f249bc93700aa292249bc191031a24dc02d890892fb10141ff840907ee25f2608c475049e276a607c4f909fe39da478c1e50c3a073239ec0050e7900b617382f31c2500a60c8818f005a00a44784995839e069c4ca81ba981b11cc23b8e6490832104534d1ef10f129060c5818f241647b420c81bd09d62902524c18b031a29a403c8a48980f17cc1ff85fb07ee301a532c5f307fe17ec1fb8a6498170ffc204823c9813062c0c683ff07ee13f42f84c078716162c0234b3587fe102459a823c90df153c3c341138322062c437811296972d2c1014c058be6062c0c685fb0252049c1c1858494cb0e145324c0388ee1062600c4f907d52ffe30285fb08bd24f62f986050c3612320a4c1910316052216ac0470c0217cc0c583ff0c0a0fdc16a491b8efe02a23e9c6010be6062c1ff860507ee111c31c804705ab0b541c5414982921f4c49e807f12351f4e0c8818b0fa52ff62a7834b008d2fee33e82a897f30f5c1c54bf783c60b040d64bf3859205725f8c68307aa2efa083c541020d178618585e117312fbe2e583348bb318842ec45a9866a2c6c29d85cf0a450e7e1cf848f0ad616a458d499f8a46139a362c39f133e1b141d1465d891219742e883348a8315042a384c897db0734304821697d73de47bd84711eed2fa629d85a9011d2f9e1ec83d307e60fc416c82cf0cee0ab2203c36b080d2f9677f808097c718243194be18462084258ec22b03db07b40d54285850a2c725efc54f0999054e1d8815297bb0ec442646c589c20a0a1e5c3cb02d5165619b8594863f0d6418f86c497b709340dc468589aa1a14672459f866e1a7c2cf847897b30d643ff88170d8a2f5e0cf8298912b1d0444a4799800615e21f7c5c307de1e640b44bd58cee0aaa29cc683106a238c16d875305520abc06b40e181c214e25e9c63b0e492f465e88bd30ab615748cc4bd3a346157c8c74bd1a13642442ac908e95532aa483f90790ab241da554caa90abe15748714baf8c7a0dc412e82168bbb177458dc6830995118e2318bae894b129458d4bcf8b42110c2c54bcd8c7a084a17ec2c105fa2ee25e5c2c903510f161e28517061a057c5e4c0110217042c07b48958e1a233444a4bc78cfa0c2c31086e2970b0afc5c282ba978b212c5e1c89113b52f060938bbf87b60ab25ddc22f058a06ba195c1e10655099e1c9826697731a0c154452d8b5614b2195c22b0355099e1958266976f0df41084bb586e20dfc2064bb38cee0b24154877705550a0e33a84ca838f1bbc33886210032071c0e086db015a0f841418268811b01bc253808d05ad035e07d800501ad2ec63058609089e132c26685a7175f14ec20747078ab21c1a5d6c337067a1ab25d5d13504a643ea5d4c4eb0dc52e9e1218b30972b09f45ca4ba593e618ca3d0c8c70f412e8e00a899086a7187c1a94ba189061baa5cfcb59173b16bc2324b9b88022d7445b4a3b8fda205c4dec9bd03791d8e30c8a3a85a319fc16841438ec6050a205c63908150e8633f83a0973319ec26c469f8c761a7a330c7630eba19825cbc34b025d2e5609783df04d518a612988e68c4f18a42bd8626972702540974251886209425c6c0870a9e2e2e1a58b8982aa04ba5c3c54f025d2dfe12588e68c53189c2b88628951706bc54581aa96ab18e44fa4b47849607124dac9f705ce09544da81bc967f12bc4f94b23895e14f421a4aef85ce13e43bc83eb15de0952539c61d14e52c560a88a6c962307d40d6487383ae21ca543ca8715192c3e1748878961b18ec45d42cb85961fda585c0f901ed2c269418afb8f9a29d434a4a8da41647b420a8a8d03711b7631c86dc8dd718e43754af785e621e2577d295022a03aa576c6210bfd2bae30c92be8d831b0421386e50c692ba6126820094eb0abc1498a74840312cc15782991022204c8f69209040206e2259c1ad035e073c10c84b303712b9629d86de95c706b40d781e3046d0a36255828c95c31d743af870895bf156423885f8934b0b9c4d24ad98c6a0a3614684b8877f0efc25f4ad58ce23cca4ecc1f513b11ac626786b095a719c437786aa8d63490446682990d621c2a0a2c67102892b4617584fb14852b3e33e8ac58c323cca55ec7ed16a12ace3a08706953713ec54d4aaf89f60faa54fc55b08812a762e883c895370bcc42d4a998cee183a351c6a30e192a464c9892a951b073c58a4a8b855e073c9284a8986961a52543c6690cc52a0e4fb8d309503055c1298aba94ff0ba46984a7b93ee21e253ad25d035929ce31c87d690b71564076885b097d29c607d80e894431df43f68817144129962c3804692b30d6c4ac4a6383ca06b252fc2e7049a27fa52ec15702390956173825494b7093c103481d85ce0d6c40e4a598ab629ba529c24d2439230e1ad88c294a316ac2714a4f86b621421d2c3f70bf60ffc1c483a4949b15645a74a4b849a228a522c5d10871290e0ab8a0994121de23f3c2210fcd290616d80f690d7055c43587788f531ea436c4a3b8dde02bc31a828d11a928860dd8b5d0f99282694a80ea91b3153c46c49ed916203b24f3c63908a1277e1278850938f19c44e3426f84de23a24cbc24d0efa1fb43ff899693a318e495f49c78dde1aba4dec29b136b090c4d8c34b05c526960dd8b5d052d266e1268997840620ec0dc498f846206ba4c5c6ef0db1260e31d821692ef) (ReplayFast.packedGroup 6 0x35c2230c191031a040c3378003000e33ac9538dae888f0c5c0c5830d031e2dcc07b443b89d61ed21c5c9f7037107f623a8a9e828f06440c5818d1212247c088896482270b6c1a5892080f70074089838b166a01ec023834b003e179466c8cc919b6333421d80171969044e00b811307162cd420483f7003a098c0088d05032237846dd8c971b2e092c0a34113803a00441c58b3500f617cc0c5818d0c0a17ec20483f70252044c20880170bca098c243846112fa07f4223411382260e2c59a81ae82270ffc03d804707ee0e141c58c070d0218042f986050bf61024164801f09d2005c2438e431a1235f426582630226156c72345e79a6e04cc66c444799f633fc6408cef1a2e110e0028996887711cc125928914821fe21c5c07b008e062c0c683ff07ee005c18b812907161a0431c8451081b24f4307407b802e10ec18b801d03160ffc1fb807b078a1a0c2bf857d07160ab4221801101ea1032221c443062e01ec00e843b0afa1a0c2bf83f707fe0e2c156840904c633ec6d88d731bae0d7c07a84468b0b1dfc09f44478322062c5b78ae700f22552221c317003a10ec03d818b078a13ac0088dbb081b15fc1fb83ff0afa0e2c15d85df0bb617cc206840904c63784341857f07ee0ffc2be838b055a0b6c682857f0afa092c43c87ed0fd248242219289088e16145928cb28b0b06441af8c8d013e2524380894a888f15f425a8aa3027e33aa03dc18f03160c5c03d84eb003e03dc18684471c45112668d84f71a11111e71c84f71c31110e91285e4828f027c10f893280f70c5c00e843b031e18042f9818b00f60b6c594801108120fdc13181471a090b5e001866e80f70c5c00e843b00f60c3433e8011055a0d2c16b8cfb19fe47cc68b42d788120fdc131814785ae19f40a3893d0892183a0a3c3ff081225f430c8147047a07f216bc18d0c0a0b5c2238619254101ee20483f7003a098c21d86010be606440c5818d0c0a063c594807b00de0044221801f01ea37846dd8d05192e10d42f3824b029200cc4a0407b981601ea26eca6519a901ee0c786010be6062c594840907ee0074131843b0322063403d8cfb19921374221801101ea324404f890b1272016c4af44dd803a06440c5801101ea324426e809f09e6258a03dc18f0c0217cc0c5807b165107f60c8818b031a24dc45c81fd166e014c53341fd80f201f457c407b88120fdc18b801d04c610ec0c8818b031a007c00880f500f633fc6668c9309ba027c279890b1272258c02d844312bd01ee0c8807b1a1232d464084dd0b0a24e40fe821f12aa2c8467c4585831e16144e6803300620c822c2c18d03fa087c0298cf916422a1226ec191031a29ac4a08053167501ee0c8818b031a092c5358ac312822cec03d8053139e336221dc3170be6062c0c685fb0876161c1c885848877005c18b8b35003e10ec30284dd08120fdc00e82631a1a181400885e5193e336c5ab8a488877007c59a8317003a153c202819103160ffc302840907ee063c5348de72012005c26e826319fe11cc610843b0be2212c275920b23da03dc20a82db002206ec6498035006e23da610c191031a114c49b8075199929a600b801f062e2cd400e854f0c0a10241fb84dd04c634145348dc1002217946488cc90006202a534c01f0a9e06440c6824b14d2308421f8453126e01d466c4c219096214c8f6880110f24a2460bc2db06960afa534c54f08e61104520884a924329a494443179bfa004418b43a587fe0fdc2be804718120e1218bc01d002e007c18b8dc1074a326c69b80050efa1fb449043a5862e0e940c5818f05b60ba460b80f692430c5c00f8d091b8234c472746c785d222a218bc01103160634302818f002e0c5c07b84eb184e005c1d28c21124200740c7818b062e03dc28b829107fe0fdc2bf83890d8e38e46dd8d7b1a0a3784606c24b11010c5e00e8921074a180414885f3080a0fdc07a83170cf6186427386ef08721b62490c011074a30842be8c25074a17ec61085810be615f400f86050c0210d449081e909d6005c606492198420a443008405031618142fd840907ee063c49084e901ee007418b84b9015d30960c68605002e3092613cc0d184b2ffc16b4c21874a0a440c8818d07fe0fdc0238719070a0e2433f891709d6005c00892a5127a11ec5ff806f181b25f45328a05181a3412532c003192d1c660c5818d02511b1e2f9818b031a17ec20483f7024e17fc2c5826b05c517fe20483f704d6260a2f8c4730f66489c21d43a59c4617c438c83a51a660adc36343a5852218641d285ff13a22992460c3eb0efa153c40b88c1008d307e31c8aea8be317c47194719983a1044148801d184117c614886010be6062c0c78c1f184a062c0c68127025217c438c874c8be3062c0c68c2502520a442f985fb0be21dec2c24c25852218042f9818b031e309460fcc1f165130961488619074a27449588a64984318042f9840503160fdc0c7851b062e03da60fc40507ee007418b4c1d803e3862363c18b031a1354093812906961b1a60dc54f03b5264e4c9829898331c643eb45f1874a062c0c683ff07ee17c21d2c5f30749305e00f85171ca9305665885171945304e28984e6949306440c58937013e22e249bc191031624dc524890300b6244403f8932920706440c5818d120601fc47f4a498316063402b807b00aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c9524079806a35ec682886b1aa900b630f92a48053003c00d897900f200a400c80350c0217cc291807b0fda205c45980f5021e04d40168db505d6374a09ac019080a0fdc01a831d0221043e07a8019080a0fdc01a831d0c761bf40878479018a090c60781bd106a34aa087c18b003210141fb8035063a01dc0fd818d026a0d2c10b8243037a36d46e98dcd09fe1b0c14b8ad714f21d1c1c9810f104d04d620283f7006a0c7409a829b1c2504d60c8818f09fe29b44a789f91b6a00c40dd40f5803218ec01a8d691a9203d40de824308f2085c5448d5081eb00d400c840507ee0c7408880f480f701ec03c41118d020dfc15640f5806a35a46a482e91aa103161bf82be80f70c843be402980f200a403d87ec805300d46ab80191b82031470182e7080a0fdc18a863b12f2395407a81bb102e00a43be40f5962a2212062c0351aae00646e08479048601ec3f6888512f2395203dc8191a6d01e600c8c9100f603141bf8479008e01e42a7857d193e006c07a8c9a818b00d4644818b00f6064400c8c910be6181464a82e7018a153c2be8c9f0036326c07a8485013503d600c8c91048606f465592310fd9031601a8c890032324464a82e700f6011c1a5829b1022482c8f680c50036326a062c191031606f4121809b08ce26ec48b407b806a322400c8c910c7610141fb818f194601ec023834b06fe0e0c18a8c95191a0b9c14d8795018a327c00d8c9b09f21aca062c29b102e49842ad87bb0e96037c4fd407b8a9e328c00c8c91006a322431d801b193601ec1a5837f164e325203dc0351912006c64d84f9003232442a78217048601e43c181bc80f300d464482db05e60b9c65884ef192900d601a8011192d00d600e843b1b76112400f80f500f60c5c30385f30322062c0c685fb031e111c03c803503b200dc0eb88eb11da044408788fb11e60dfc2c483c5176a23f42e283cf018a366c95385e6818b1d7407a8181085610a46998137026a09b203cc025003a01ec2028191031a102406281f9254e051c03c8017054604cc66a407981ea051c019801700f10a8e65c809f19dd01e60c7818d031625c41c580791a09051e70c8409062e00742028025018a07e403d86070be617ec00b84c1080a009400e8409018a07e40a383170d06062c1e2807b01ea109c30084050c0a10241c5877d04861fb40dd899505b62ee4164821308fa182425c862e828f0c5c03d804706fe06440c68409003a101401281f9254e181c00b80f50be61814151848708c2051c209866f10d2040c68f84731cd90a8e023831700f618042f9818b031e18f4567847b16520a8c20644c1898216241bf85fe898327dc18b868300f6181c2f985fb132a06ec0dc82db04860afc1bf82130c7a162a062c44709d21df43f685f30bf601ec18b86070322062c487818d1202043c496837f022224c42c4818f11de06ec16d80f7098224bc0628d3289d303d403d8191031606340c7803312e6261427492a70716005c03c8cb5026633ba274c38b002e270a223c0f503aa102418b801d080a00940c981f900f6181c2f98191031606342fd84e900662404487877d021e04444968447126113a603d83170c0e17cc0c5818d0bf6063c4b989850efa043c08889ad1372111e1bf858b0c7a111a230c5f30bf634442c38e5d19ba11cc04f8146888f0c5c03d86010be6062c0c787e30fda06ec0dc82db0486084c10c81a5055e057c5dc8b2881eb03d460e420f85b62cb207ac07b0322063400880f5041e111c64792a708c1111e0068c8481eb062c0c780f505b603dc2758417108619bc21dc07b0643000c00380050322063465c92a71a49083e0c5818f01ea0b6c21d80f681eb007407a8dba8293119c50340f589d2111c18b807b0c0e17cc0c585fb031e03d427580f7002e0524688833519de001433591ed037a06ec12181cf03aa11e467c858b035a0a74171414989d2111c07a84eb0642210c20a8467004a10443008605086a052412181bd23da083c69944f1899e177a190c3170c024a0c41581bb039e075469e86831a4a27a427340f589d2009420886010c0a105c4219283037a03d419084350322062c4ad807915e90c8600b882b19dd03d620b8843064203d427480290cdd13a62748011002e3202274c011190a0074648844909d231f4423800902661fb450181bd00fa090c48144e980f606440c692a7154d118663e80091909112618b807b0c0e35ea223c44708220c5c00e807b0c0e18042f981910316063c25a851b16520b6c00b8011089235cc6468cf509d2362c27b89d710864a0c0de84f3140511262088447002e01ec2f8846109ee11242788a0308ee3a2a278c191031a000c0038ce7254e36aa230c5f1031e062c18b86010be6111c25a8b2905b6007403d8417107e210c92588b125061184340863b06fe11e42788243037a374a2f8c18f03160c5c30085f3088e12d40088b2905b6007403d8c91196213dc4eb883f1086492c9418103037a22346594447862e01ec303818b031e1ad4186867d01ee004415684eb06fe111c41f924b0be2323460a8103196517c60c58317078a01ec2238843080a06440c683ff08120fdc2f8866f0006001c51292a71b4117c60c58317031e0c3407b84eb00f619f4156837f088e20fc925920b1086118433584e980f60c5c3038191031a000c0038cc1254e) (ReplayFast.packedGroup 6 0xa457142d180522512151c02905a1098e014856e846f00a4205420980520ee20eec02903b907160148236836b00a44cc419180522d120c7c0290eed06360148980831700a43b941818052234a0a4c0290e4104d601488c4807f00a401f4101805206d2047c029011d019e014806681a30c3427740bf80d202fa060c473140502be31092a080f3153c91f405b8efa205c53640578a262a4a02ac4730879014e33f84c480a311c451940478ab210fa01ac475087900ce07d88e30ea6034a014c05117fe00cc0c8818d0052016c01a8032805300cc014803585463352014cde1006600a42a78047069601440c0818b031a0b543e9845108ce00d46fe83911af634cc0028c970026003c6dd8d0504961bb201ac0290a9e011c1a58de10066179410c82050ffa4904300818d07fe17ec1fb818f05220e146048d3309c60a6406680c701a225fa019c5fb0c0a014423286372412179471380290a9e011c1a58191031a08641028de1254e014a014c05117fe015c68280790066388c00d8e19018200d431c8029074a11440a48334806b030402380571a0a006c02a8cd51c4e00cc7118135006a18041ff860508120fdc16a838908f612e42d4800f0c2210d40578e328183015c68280331c4604d46bd805519aa01e40c8818d0afa2984335877d001e38fc12191ed0ffe006464b813f1b7637840dc92a703aa365a02bc0790066388c03b80c1026a015c02a840519a9030603c805108a648fc70e40798066388c02882091a0a01e46bd813517fd01e602a8cd50302055c69980770322062c0c6840907ee063c002800d192e365c95380131bc2098c6dd824b147e03044c4405780f20d2c0e2857d008d00ce01980558bf618140808050806718142fd805108be33540c5818d00aa011c1a580331a0a04a402b80788067015425a8181006a18042f981910c0a063c00d8e190a3a13e44b58a2d001e325c21a80331845015602a80571a0a08260078c97000a34ca0e4c1cf2435015e0c8818d00ae016e9538d97001a34ca02bc0770bca086425a8181006a18042f9818b08120fdc0c78de11a66001464b8013002a36ec1318e190a3a092c27c8841158603744ee40558322063455c92a71bc2179410c80551a0a21fc716405590722982029c6131b2d01460c8818d00a201bc66a405180ae341402880530dba01546bd405780a601440c0801b04120fe41978e1908ce153c2fc8e2280a7015c2a78191031a01440298d0500522cd403a8cd505460c5c70e40578322063402880531a0a00a459a807519aa0a8c6f0804706960e1a029c0531af62ccc66a80558546072402a405380a2014c0c5818d0721014e0288053166a015c0288053166a00a46828b3319aa06040c5818d1af6055c02d8a47039304cc699405b9c3a2ccc0e48cd480ab06043bc875500b5014e5998cd51bfa06440c5818d07fe0fdc02a84471bc20c840298d7b070a0d6449a849480a738745998cd500aa111c6fe81810546389c22a805301ba037c4608c091c450c8602a844706423782223c051030200a420e8d0502ae35ea054c8dd049a19ac1a58a10806300c404040578316063427e8c0480ab015c02a4053831a063c4bd8191031e272402988f480b7055c08b8bfd0151015e0c8818b031a015c52380531239015e0c8818b031a016c02b88fe8877156491f44298abe48fa14dc55f10d508265b48b2a8273186437140598a9e21aa028c29b00b201446f0860708523354151813905ee153c3038d7b05464a1469941399af638fc2f98191031617ec70e858b0abe011c03c866f0c6e214c3e58441087e046c233805b0136082409c442985363784202c191031a4a9c55c429b880a0a6a02ac1910316063455b8a3d00aa2442202c05905460e1e31b9209040a0c861128e26862f48f421f81c988aa389a0e2cd7b1c7e0d7c6f040598be617ec1a58047031606340288059024e162c15f82db1af638fc699835f1bc20b8c0e282431b7606f43f688470535071617182bf0d06072479940a982ae28d202cc0470be6062c0c685fb024e1622028c1c5030200d42028191031a0fdc6fe80a9062a36ec1738321069609540378cd500a225340278a7680a306440c6805900a22412054c021015108fe2338a6e8153064400c8d05015238740e2818d1c3211cc38c854f0882214c337806f00261372054cdfd030202a40e28035080a06440c5818d07fe10241fb818f05ee2da42bf854f08ce388c1c38d05062e090c171834b085236ec010862b1c3213e41f58e690c0608fc037804f19a910a61298e2c862f06040548dfd05ee153c5b48467038a15fc711838708120fdc18b8dbb04d60b9c37382e2881b1e8431b431781522da40e282f70afe153c01081811c46119c18b43878302006c18b41c5815206042f983ff0bf60fdc1c480470a9e162c5b482e308ce090c6fe8d7b1c7e0d7493e8d05003207146dd43218316063409343178bf23862054c3ff07ee0e1c0c5818d024e02a2151c0091a6502a6054829b96663352054c3ff07ee0e1c6fe8de1015235ea136c77d119d02a613680470a9e38fc14d821901521ffc6998781246d0a6e0c0818b031e389c1128275156a03744e2426d86b20d6c6c741d78cea3cca0c0c0351aa904d60c5818d0269051e23382ee826f0adc4c941358afe04a2087c6790dbd03d630d893a80f7)) (q (ReplayFast.packedGroup 6 0x15cc38149dd803e413a369c6d313ba0d7c1ad908a93bb3f4484249d786b62d1a4e6c01f20a10946275825093930bcc44289eb0d8527161798a429387184430990d8937f404409990a284a3094421249bba24e3e1c12591049373169c23249b3849a47c492b49ad87b20f441fa83f10482084216ac1e103c60b544ccc2cd00cd26561b88066931706ac0d68219055e1e824c2c2e91475260627b87b2807f096c130803f0b12085212cc25906ce019a4bfc5450bbd13c627584f092fb13ac3cf497b8cf61334203c61902b10ece34082ad143e1c7a1cfc39f0766101a42cd28910b221e24bbcb1b05762f74096497388ee288c52d48af800a13dc26a88ae92e311cc0f5496b85d225da1e2c4f70d65061612983c5103d060e2c1812e8233060c0c2811892cb153c943416b8b8605aa05dc23304dd01a603480ba876f0edc5be433f86720cfc5dc451d8a7a14724b1c24b0715257e23a824f2439256e171847b0696153c52e407f941219bc421841900fe27fa4aac47704f1254e1ae9286898b137c28384c488132054459889f0ee203a620480e891c7055c07d88e3252a039a041c4670105253e17382eb21691a8600286a0917b228c45e8b5a914f093c453494d80121de2075c4fb05d603aa4a5d04b15e2462a4a4c45500120fa24a2c0071d6125062ad880e8f230b6c3c8492d85ce24b249ec8e30ea6035a146c635051a18ba484cad90c5d1cce39989091ee91cce5d5824b049e4442381c569011d0566377862b0dbe0f740ac41218e060484399428184fa0a04323493981d24a5c0de49378dde18640568635126b12bc21a49338b46123a085c10b1771024e2c080928e8f000c3a3451b8bde146a498c3731781171630e8b3c879f17141e7462b8ce218aa2e4c5c9179d136633e84d8895b150c25641cd8dde19c435583b3138d071e30c81c70399174636f85d10db5042e00880170bbe05f4085486790ce443a497d1610c264312496c2eb2229247e905891f082d249e7b289258c263e62490c6131fed247e8f68d2d01d200dc0dd491d804e020221dc45508750e360848281071a09aa488c6131f05200e1ac88508a3717f440183130a3524264848f9a921f0ba4175903692173fe41268fe0921309347bf44338866023a251c4a30c6524163be8bd8920700347fe49018ba2246247fc3d3007d23f630f8513084923ee18680d10a2e171e0ad81398d0604e22c5c5c70a4617d42c548f7818a0e1420f45f186fa2cc42f8821491eb156c5a747bf85860b1c033468f8b022c5c3df83810a4e1aa438f83dd0d1e1972351c6a314d9174e30f863d151d11fe240847f011e15142e948f394b6093c5e187f891df19ec26648ed8c7a22ea1bcc37900cd23ae49290aa854b0df41524033800a00ca46fc31900ce237614480ac91a715fc5bd844b0c1a120423f84cb099a0f5429d85ab011d231617481ba8ed313fc17981de8a93152421a409387062ce4097809307be1da245ccfb711723f02460d055209e13547da48b989ee3eea3aec75d11bd1d261ed8066889311240d44487890e44da2cbcf3504423c2a133c75d0786165c13343cf879e1d22401c5ef0bfa1472388c711100522362b985ef0bd626fa430c5730bde17ac19a85cf137d20e636f86db07ae2912066c35d0abe110442788530eaa490408d8299019a19ba41ac30b0a4d209e0068ea49043175c04c8532894f186c54c4091894e02423fec7df0479044e154811305551f4e16d88f08f7711cc56547a186b624fa3c1c7ab0c8d10f6179843c8eef019c0e281ef03551dd617481de8ee71dcc75380031df91dce00480051d391d8e76880051fe91d6623b87d08e970b0401f4747813e1d6433546078d02181a390c2db10611c6633d8c1286430e9c19046ed8a9211f2374c61b0c6a254c318441b8dde19c430c87a908361d8a373c54515c918ae30c898a8c4f03dc0aa81188c1f0a5c37480d68c0f0dfc14fc2ab053e0ab2302c2790eea29b22e9c67b099613242b48507011d14962e985d716910eae09781290756215a048c0910a490a7e19b82e30e5625b401f429d853a0a7c4b4460386020c440e243d582520f54096460181e204ba2ffc583124d16e619485b88bf70cd41c88b1a8be709e427f883f116220522f8c2ab168600fa258c6810a4e0e141f340bd850226ca020c4b1008202f22f3c0ef1035122e2e4848a8bcb184c84e45a983aa0ba4274459f85d220c21d4c3a900ce0de411e454da31a0d6c89643d587aa05fa256c5a70952023a05fc4ad017d0d262a6834908f9165633d850f099916261d383d300cd161e31e86eb0b060e0c09e43478c120d1a2b7c47114a513f617984ff01d109be1fe83f104d608420b4c34f0b8a0d641ad816904de1d22279c61322f513be1ae899289d30acc92844dd83aa001c1c544c1843e002c50e449596ea434a243d13109aa3f82231d19b234e13547fb4461a1420884843444987fa100c16943c582ae3c52092c3c50a2e03440928334888f17342e98334887b06f494b80ea887318ec21c440f86fa0ab2205c22d04b20842204c81110c22082202c475178a11021ffc61321250fe6309907487ef17f42f7801b002e14721dcd281037100a60148bb2874b00a45f443918052118a1c4c029081d0e1e0148bb0870b00a42cf432180521652128c02904a10c5e014862685ab) (q (ReplayFast.packedGroup 6 0x18e433783c5183e3cba607c3c51817307c89c4c09981208dc898821f1fea211c3ff9257233930263fd8639001619bc1e2877d0ffe2bac89c821f24ae46ba603c0f900ba02740254c0595d63ff25ffc3c5250623124bec6131f591f9e0d887e710f625f478d8b7d8f9218e41d08b7c92fb002c0d887e710f61fec4be8a7907422ffc11b91a097ff18e43a68237178318548cf4a79846e457a4bec00b0cde18e41e288558c262bac8d447e78c7221544be8bc115d629e47768ef305d21f9c7784a798c7221544be8bc100162bac53c4bfd8c263e325e0cf7d1dd6002c575877d1f0a205c174829705663d3a4bec63915d625f442a8bc1179e30345f4c6131e812f3e3098f1e97832d144be4b7d95d63cba4bec7fb16662df4898913508ee25f45024b7d8cde18e45be8b7395d644e242ac8551efe3bbc005821f0efa1ffc92b8f9a9497184c899485590aa1f6c0cb485590aa1fec59991310afa0cd42758b73140921563408a4b1782001c0ea877d0fc61fb43ff81bb05b62f3c4888eef043e0694157885504092f3e00381d512c62d5a5e2c00703aa258c44b866f16fa454a5e0cbc517823a8a5e2c00b001a3a6a5e0c1971d85292e3fd8a4b1782002c5e1c6131de12f063be87ff14963dfc777821f24ae2ed63098faa949718e43098aeb1496002c0ce81a11e7e0ee490d84f71e31292e31c8aeb032e292a5d9c615226d292e3be87ff0cde292c5bec8430c922dce23b913494f31df43ff8a7915222bd47c74a799f2220dc7d84a4b94f21cbc00890691496410a53cd1531e8a29e48ed47fb8a3e006c5a38b730a3e18e430d87d70ff61a645be438d871a084a5d8c6131da52eae30f89d096fb007c5be8f87136a3d625bec01f16fa1df440b91ad22c6070c8294b7d803e225c75889b51d912dce28f8b73000e18e430d87d7002a185476b4b7396e6147c0d8801b0e661df43ff88a315ea46925bdc6151f392dce28f801b168e2d5e7619135112e3dfa5a3c0150a3d2d160058a34967b092c4514b3ba2de44a411091290af23e2259bc619237d28d610f85789233087c92b487b86fe1a7c23c86e184fa09ac1f88a34832f15e40cb89628bdb13ec43d451f8c264612244c6131f4d0f5e4fb888487431df44c242638afa18e413183a1089e17b41eb42a38c1615f4244863908a22d6421084810545122628286e088cb18e45ac860b0c3216b423287230e3617ac48c43d789120fc41eb851e957b18548c4489783aa225c55e4b358c2645da520c1d51481218e68388629667002c789487b85e622143f5860b0c12492c43d4b2b88ea2b5e12989da8f832b5c4ed82db11360afc40087c09653210c8f5494788fa251c1a182a8942713dc1f547b789f61eda2f0c4711425079e18585e1057e2be41b886f500ce09640f385d8925328144948a6e964f0c2c0884ac396422b0a591c0071d692c8633a82a0853b0bac41840c58c760e7c20f829d0189056633d8158963f093426e47118cf613143788710962b2b2c3d94af98cfa20e41564af58cd61a248f6819717b52a6639f870687370e6c0bb4a0f8696283a3d2c66f0f492a1e068830d10710566289815901fd23ee12684710e1d224628b88fa870b0e1408844e185b61382389c51715321332387c891150d0c5657586ef0cf2007c289862b0dbe1c4c3a7870f175a0cd418a462f8cd218ba579c613214907ae23881ea95e3184c8514ae783aa2ad2572c613213d2b8e58d85df0a9e13ac9164ad9833620c251ec74114792b5e12681bd08e2282e50587e89597153c55c4497855e125a1c2c68106fe0e141554ac38c2a425a55cc4eb06692ade27d8a4490bf217c3d780d693db27b441f4a45948a03b255ac9f717b52a9e27c82e7105d2a8e3778aa2877311dc12983b895471bd416c4a2185d228822e3c3350b8e0afa54cc97b0e9a1c4c31548fb91f60cd249bc01303ca24da4e3c61d03ca18c45918696859f073416789c6951f2fdc47fc8f111fe1f52270d20b23da105c57981ba8867138421944fd81f613f238ac9e9057e1b6c1eb871508722fe2544c58d163d2a165dc818f05751f168f584710f8929e612586b694ef0df406845ad889e2d642d64a718c264542535c2f300fd29a6159899294cf0d6c4b94a6591f204ba530c0fb1fbd169e17385a694bb17541e445a7a50206ea2d0c1a110810eb6185867d106a007475a8eb11daa008400c82ad1d9a3a8c1a5837f0df63b0a082c5410209097e1d6825e8a071264281454586ba0a620c0c57f16f6112c8ff81808a7b150c29e85de8a7f16842d384c683d3023c29f854503d105ee04d801717e205ea529c34b05c61b4a524c683053d291e1d7823c8f53133426386750b1911fe30f867b08fe1ea2307c2e70c1d234e129927882931a0c0a4433f82de42320a4c149053d04fe5ed824d23de04fa0c0c48311a5052619f836706e205240c04a4591661dc45384a418442486a346c63b0d1a240438d4a3f868621c251ec24d139128d611d8b7d130528b630d87d6944b0d7c09f8d3b14b9288e8b4874122c5287e4eb912e917f29c46ca88be943b13e43e34a11a506200442c43878afe0e1a2b8c57108a1281e5039050941346ac30990dc87f30fe48494a078c26409a501cf51000a3a8a4ffd0970c22424a4fdc34b055a1b4a128c25107d527ae232844c93d30ab41d382a88e07) (ReplayFast.packedGroup 6 0x196429985190b76163c12583cb05be1592349d047137645843458693114506667bf903d224e13e417385a70d66066403f47fb836218b40088a4b0fb72ec40ea800712c624923cdcf871d9229048b045ff83a61bac2ff84830a3d17fe0e983b70bfe1e6c28f80150d321f24492857916fe088482847c99f0e3b2444b91628f3706c407781d3149618b636e845d0b0618e41c18b3912de18b413545ff803e147a1e3c6dd0bfe01ac20e41d38fb6029c1ff4143849a15e43ce866f12c619ac541821d078e226c0e9927b16d6050c042442d844a495a1d5c017204d03be077879b085a0eac3758467140a13dc07787c8885b10b407783ab0dd61a2624190ce885b06c434481fb021203bc1d586eb0b060edc36e90c508ce10b425a879b00862dd41f187fb1ede3db47a682b7049a2d82422c24b10a22e2c3ce47db814e41d2344c0ef075607fc85c43ab814e03bc83a425b8c264502077c0ef04b61bac2c183ab0db917961268532875702541d5458789f21462232c5830dd60e045c9442d8c7211943eb425b814e3c1c053825b043e002c31b920924ae425212dc42d014e096c31c908b210a1f9c2b3caeb2131096e14880a704b510b607780a7003617920b8c4770ace12da077c17101de10b437581ff076e119c6098bcf0c722bac5e1824b012e2fa2299c2e709f2273a216c0a71e0e03be07786eb03fe05c4233800b140a13dc216800b146a18e4575897c885b002c2338a0509ee302a077c0ef02e2029c34485330c721f9c5758af0876f160c3758639108903be3ed81ff02e2029c077842c83ff160c1c18b39083a0edc2c383e10e3d03be37584670b06002c31c821f140a13e4077885503fe3d5a077c21f00161bac233858301de07fc5fe442d801610b2422c0ef10a910b637584670b0618e450284f9085a215481d47db814e06c4344853310f6422a344cb451eb914ce053908482e318e40d881710a661a24422873310b21f6c46588e71eb1232e5bf877d1e06414c3ff891890b32ccc81e91350c523dfa422c3830c4d1a262998171014e3d74783901b00160b9c54190948a6705c431c88450dd6160c29988551e36002c10f868922c514ce2c186eb0c722164240853291430bcc541453390aa14cc8934859a2b612c489648558d020e0442a85d50e4907fe3be824b0f3a1ffc0aa8b9703fd21562938381103604ba299c383167214cc0974845814e06c48458f5d1e0e21ec0059085212a1c5e10f887e82e3029c38b8171108a007c79148458dba160c3758467108a18e40058855168a18545168f9c90ab3e4c3fdc7fb0f3921160d88b331efe18dc39988c7010e1fee0aa83aa8f3b092c3ce4717803e4232216c25b01de449c0b8c58307062ce420e812f076e05c42c340ef8b06149c1c080ef025d096e84586072109029e05384b504b610b40078990885b12d412d842d014e1c5c00d90cf15de409a38bc4b5002e096a370c8cb1ed5189e4c186e10429096e313842d014e18e43fd825b0e2d1fee05386390ff6029c3e447fba1721f9e22289848f9318e438bcaeb21b5189e21680a71eca433c86b82530c4e007c8138157103e1fb400a8323123a3ae2313c25311ce1eb2285c77d06b21ffc94444f3803e40b2276c01f205d137600f9022885b029c86280a721a610b426e80a709da1a0431c8017204e435c27c8a0f2516498420c846717022852276c60721711116930928b09ee111226ec42d014e228224ec681015110b60538f65093a029c37e90d3218a1a0430390b9085a435a24ec0a7218a1a0405386390542433a216c24b08ee283c94583230efa192420c8415010a021c276802b093a10b44228fc7079e199c508889a896f1fb43ff8858814f08dc05384798c26466a1b5c24b141e11dc1918b5a854f184c82840a7814e1fec31c82a706d6003460283c517fe0ba40ccc79503310dae31c83a110a90a9e05386070483184c8b040a78ff6029c120863904b624140068c0484b70f143ca892a84831fec05382410c72003c5b983c517fe0ba43ca81d5052e0acc752419983320a5a120c0a70ff618e41208905001a3d446068c04848318e47f082a716e5029e12d87fb0c72090427c836b001a029a1b5c639180a0f14337830d801e1a62120c2410ff618e41b5800d08f20c343be8aeb22ce1a0450791ae861b18e489c903d224e18643a6830c88f3003431c844f8cde0f121b5c25b001e3a9c48584dc84b718e43fd836b04b6003427c80a684b71fec31c825b18090dae3fd863915d611e2186c6790c72057c068830d06d60b641a185d10db61b7c38b850b0412113a23cc63904b63e7c82b8bc500223b6212dc3c525060a9c12d82f31ea221e47f042a7878a0034337425b8cde1a640088fb4848309043e48b7d04822f3c30387c88483002c3f387c90482096c53c83a1046e18e457591a084b7002c340823706fe11e4121825b04c21df43f681bd05b60a9c3df8bc08483002c3e487e70ff61df43f6824100161de43a986370f9618e433783c50efa043457584f315de28ec35982db09d6184c80889bf20d20acc67280d3096e03e4313469f82aa03da279c63915d613ca120c68106fe1a7c23c824304b606f412082db0b7e0a9a60ec6132351305657591b29827184c78b4c098566167a3e4cc090f9208dc7934a0f8ffe1fb41268a0f23cd1f2660487fb0f92)))) (q (q (ReplayFast.packedGroup 6 0x168600388268a6b050c252c00d124106564fb8b0e828724940cb806b032a0fe40a182df1496107410c863b0efa18543f187ed102e0f0460e89210cf20acc0d286130542073c8c291a70796109c060445782aa2e1a049c3830b02024c54942339fe2007c7da414382861cc40a1823310f5099e239868a846706541fc8143046606541fc800d0c2612c47f242338a4e0b6c2d0414388ae099c035819507f206c41198411131a050c298854f14dd050e5fe91270c26050c8bc423388ae099c035819507f206c429a863b07062ce420e86270a6209f4119854f04d60fcc1f084a5131a29ba252c61b002a28b449981f90e3a19e437486ed10e218cc25284248a6b115c5fe826708ae14d489380150f3514d68b7917115b644a2298c38316722e5420e445788ae14c457a8f9a8a6306541fc84b11221115e0ca83f90a4e0b6c2588a7b1495099e035819507f2099c1d9915c8127180404943b3952616043478381073e0eca133c06b0b7601ac133915c879f186429a426784ce01ac0ca83f90962149c16d83cf228e21e43f49209167a47121e7c06b032a0fe429384b107020f3a03fc4f900fd0f3e37e82db079e29ec8a443cf88ee094c69881df0fda1fa427c84f7064648243a1872f167a2dac04284570cce14c447283ce8e5f40fc068914a84cf01ac2dd806b0aca01ac0ca83f90e5e45ac00a82668e5f149c38cc2db15050c56309900e80f7417403d9040854711c454f4195832a24920e8c2e910c623120cac1950d3207441518919062917965a883b90fda13ac8fc886f09990c560ca831484cf099c765431580d63b3c44b9192854706540e8806b0bca1c64151867f003e186c0d883150cd647b43979057030a46ba397ca7f118a184c0ea8ee6854719bc39788530cfe24743e484eb0a2e0a8c759889720b91f26266854f0f0e461a397c66b23da29fc49447198e32186c33f81b10e5e0c5618a848a8e5f1f2477288970e5d1f2633591ed0d6a29fc39747199dba225c8dc45e58bca07440ca877d0cfe1c6403d8b568e3312dc3e4448b8a2603fc38c84c90bfa122c58c491d9dbe225c8df45e583a2179448e81d092cf185482a492ba5061e541e042b98cd647b41748ad91189070e12582b8832b070c0068669032a00447da8ff9030b11d40c241c38cd206540e181d08c5b153c07f41c3923218b431d801115d61de4920867f1256259c82b81c3002a2cdc3eb91c292cf19fc1508928925719ac8f68a7f103e0a84830492985d220c415990008c5b246431b92090cd647b400880152096207c31647c395d6465a397d1cf18124012334c06b05bd06560e8806b0cd2065439889191fde0034008872e832b074447b866903a201ac0ca87c28e5f412439791748f871cc448c912b0c6e482459e91728cb30d2c02c41958cd207440358659001a19fc7f98fe1032a12dc2a7928b0f86133232cc1d10cd201ac32c891988e624a2334c0150cd2074448c88cb123b23dc8ad4919802a179659d877d0cfe1792465c61b12a115560d081a3063d07462aa81d110f700347a8485d90ba248a42cc1570e7114d6377862b0a6a1b6a2aac47903a201ac2aa419588e6092c0ca4519800e146242acb5b05c21a2a401c1a1033a486a2d9d2091139155600682df0aaa3fe20cacb4b0882065442591ed0b651a4e90984b68d1300547644669801a3fc2332d187002a3b522aac1fd109647b40ce8b5083a3074423c4489849629bc3ce811510a10f2e30c8a3083a30f2c0e8806b0b7619bc4298a9f08e22ed20e8c06b079617fc24486890ce60744332856489c31b6c27584e083a31bf42aa91cf22ea398c0e846658c321df444c866b08ee094c5418a05151a0b6c27586690cca1b8a2aac66f108611dc39788970c92418c0088ee483a31df445988170fda13dc509855503a112261c284888bff156c405450b88ee094c38744898d021df425b866f10a644bc2398a9e8797142c1e584888a170f2c349850b230618ec5168bc08a17142c2ff824b10062cd2285d13f0a1645b2349c38523061a043be84b70bff453c44b80151d890f2e492866f10a601ac2ff869303fa0f2c31d8a2d0ff7184c30a91d887970f2c30991330496200c8b043cb8c261a04337885303fa1df425b83ca8d2701ac32c863b145a1a263098615239519663be87ff225e2cf48c8462da37a2cf48a145ff8cde214c8c081fd230d0f0617483c10d29179625b825a8b77184c7d245658c26472228cc6131dc5116e3098f2887970f2c210c615234d0f2e516863b22690b7e309919084cf225c8ba41d185d229fc46286950f9a1b0c0e8826685470b9c52142638b9e1084246406b846e01aa0e9c477140903be4ba848c80d701ac869823701dd0666486867f17560a8c13140ef80d611e2053c61b121901ae07781d30dd61b742c18467014e066416f8465002e01ac85c90c521ae179481342df8332104405380ef03a61b7422d845d0dd6119c2c1863903620edc31690b91eca4314125809721b619e43a6848d0baa259a0ccc0a703a61bac34480a703a60edc0cc90cf1eca431481382e721ae2e8c5414199814e007c86740a781de074c36e86eb08ce160c05385ff0332119400b806b1496090430990510bca4692035c3831672107404c806b0255066637584670c7210dc37e81b1076e18b43fd81990d260a9c27c82e70bf2) (q (ReplayFast.packedGroup 6 0x40f24e1c809004240ca4dfc80900f63c0c0018eb090130054404807b135b3b240028fec931b3b240018f1a9013005403d880912fb3b6c0028ffe92df3b6c0018f3090132024344807b13ae25bc4ba82e70f223b0a4bac00505ce1e447f0496f8ee601ea4b3ced312af184476b48c5918a3a7c0048eaa918b000c0028f009013005440480211d79202603d800500423f52344c07b0d122024812800d1f6520264ab9027001a3f040cec2e9033a068c40488c492af232c0109020919700347da468980f6232c4ab868921924334865847504a6282c44246898d12255e25290dd094a436c25282e721ae11d43a0816c926f008400a88649253157c5124689800e1a22465c02111d601ea11fc2e9151501ee00f807b047e3d62321c4a9080f1a0c13982c905760f4449b423f880e08fc014864291131fb43ff899a8f2308c4545464380f612a67cc86111f3908fe11f840717363e1c03dc8cb00f6187c289867f047e24a421b840700f6122c3c8895080f7190c03d8889003e415a03dc8cb047e12a400f867f08221df43f6904714fe2c3c03d44a9880e08fc1798a210951232e20384371196122c4658643880e00a43214937863a0fec3628bac8c8708fc00f883b0efa19bc49b88990e32214c179847504a6190a49bca830e31232e49b81591195254600f90528c87198c01a8643235124de00f8791047e1df444c905320ae2cac82c4933803e411a47ccff70c223fea465c791003e20ee82a861120a11e4641d823f111219ec289861f0efa22648b1847504a61e445414889847e20ec33788530efa226446582f322fe45ec23a82531111232e254823e911300d443cc6430cc520ee11f8b9b080d1c668d68611234913ce2bc883b12c50a160d68285035d13768b2861122c112265109138880f08fc20381a5091213747b18f6d0cfe02a44658f6089bb08fc20381a50912222411f8407034a12247b68a5f1ec2232c2034489847e101c47c84f311f221e420383b3047e0fe40d284750912137438c811089e7069427948f9847e101c43c83b307f2055c31b88c7115a1df40d2867f096e232c85f4879847e101c0d2867f10f2187c289801f11f240b4494c66f08ea094c541889b0f2123e602b83f9034a055c31b88c721ae22b623a88ac90f308fc20381a5218a436c11f82e9080e069443c47cfa19618a487944078f9e23e407f86830842144c20348f991f23d9449288f9847e23e448ecc1d21b523e600f88f921ae228481348f98c26469445090508f9f1f3c0ac84208f9f24bc49387cf047e007c81382e710f32a0c86b47cf803e08fc15c90570c5246ba3c2c47504a6282c53f46e192ce409a29fcb7b0dc112a6541916282a309540a888e6884b14fc22f84a909421092210c9c3084243523b3c37d064e2eec47c464b849e1d9a03ec68306fa103c4d68b8480c31ef422a86b700fa018214ec2b3053908fe010823e87db1e1412784eb07da101211fd10f047e21e401489d2847f08fc882448b8cf6186c014848a847f008430d823f12a23dd488790fb0e6644443be866f10fe11d444c88530c9508fe11f829b803e40ca11fc879047e1de431b92412412445c1ad87ce847f08fc14d43978c1a22ea11fc0db047e443c43c90fb1eea005431b87451d7a24b441882af035e08641188a0d072e3c3a14dd1171eea0a6c840491986b624463be89568b27004c4e341218b260482132c67104c915b62f5856c82b318640ac49018cfa2a1a0f3c61d03cd1c4e010893685030ff414043a58bd60e92388c4df0e21169633d871284b3097412c44c58c7a17ea232c67b09890ede23283b68247169409141a583260692479d1130c2a42aa11fc51311de153c2bb88f3047e23f2479c42f0862023a472c6152369237630991aa85370d7414d43afa26e184489942d985b20ebc13745f1881e17c41ec8b3090f30084855886f8042209e309910e8f0b11d43c28c1711e515b62b688271635168e21b863f05410e962d183a516351e1607687851821218e86b88f321b520be01090aa811f023c2b684c7104f16ac1ea47e38efa22623f0c5eb029615b41ea44db85b64b02064c4fb018f032441784bb018e136a074c83f24164a54074479b81f600e22d3c4f905ce11c48f585a7107e066c402468f8a9e156c1fc8381142d14d630c88fa861b13fc17980fb12710696347879b061a14d420e82191672090c490800d0566184c76981d503721f840d247c9802e41423e1c3cb167e02b23cdc30d0a6a12c4120472383aa001c2004535894a1a3c29a87228e63005c81e45358a6a075439882b314961df43f187ed102e069456081b88e633f843be87ed17b63fe229ac5351d4e0acc45b872f802e3ac2391c68f061a2ec40ea8723224e1df43f68bdb22c51c8e0ea820f0a4d189e238824d139d0c3618686268d1f003c29a462780d61a3c31387230e5e0e148ae863b1fe60acc2cf87c28e47189c347806b0a6a1c8c397c9a90b751c8e897877d0fda003c76781d517b6464a38ec471141e4a2c8fc91eb0dd309dc220468f8a6a006c34746278c4e11e2347cb470d1e18ec1c28ecd22b6075430a877d23121fb43a688c523151a3e766912d15ce461a334c71b12021c8a313c4a507f219a4313866f10a60a8c2dd46278a6a184c00d91848c0313dc27c9056861b0c3429a45bb8c2646920fbc1f711b9) (ReplayFast.packedGroup 6 0x1ec08e405780ae002c010807b01b6028424584070441028605081d70016008400a807b22ba0b9c3c887730331028603d80a1023b007c82640a180f6015c0eb8015225e04747678683096e20647f9405780f6007c82681d70016186c33f92a500f60284245805703a2423a050c00b00f602840148221a32218448ca40a180f6465c0eb800b00f602848ae41d7804201ec88541d1a2ba464c483912e823b457450f919881cb1df43f68817078102868c98a7f0fd649043f6877104a60ba470d8e1f036229b41a5829707261f9489780930c76269c8478f250332055c1a8800912ea000c072843d014214bc196872c812313ac471405b801a0a7202cc63d0541002e0058f65124a002e048800b0476002c04881d103ae088402d811d00b213b4048847f0015016602c828d20f6051c85f40599492174c262834b00b241f2146c68308fe02a4860411d80b6088404881d700d60744005868321ea43e42e980a92185016e048800b0476002c048817f03a2075c110805b0f5a01ac35a83c901be41ec4e2815709d61df43bc83350fda1d542a7888515ee047412189b1217d016e0e8809103ae01ac87a82211142016a110c09103a2002c0bf822108fe436a0bfc68302fa2fc4292857f0a2a05fa110c00b0122075c03586b50792074486e90d70dda037e17980db03621a0c12987411a6227243f484eb0ac20cd42ef854f0e1a0d2c1558a4913fa04244f280df1599075e41781d18122002c341861b1e66002c048847f044207440d8801f0d061ccc15383d7227202a48d741d183a2075a11dc47f0c36007c341857f0302008458d83350a0a14341ea84ad04120a345ee8977128e1be41548373063908860058091126e11fc053842f001602441e4857f0302008419a81090e66444488b90fb222a141428687410412443c11d8221168111fe053861b0a2603fc2ef80438ad211fc47e8b19008510be0108733222e42042c290fa87932a745f783c8884715fc2fd42b58d0618f452485f10ba613141a580592131075e00a89c283a3200c49b414784961612070c24f0b09023e33a84208017002c862800b0481010e217870280170084048800b0086435c0708f5f1ee6222c40e808f1ec1038686e90ab0f5a094c40f89d705ce1fa485c92590e8618f42e9835d21b641d40a389da80b7007c81840438042024400580431f3646c4888805b212a15fc1c380ff002a46bc76a896b03aa44d40e88f330cea46b202dc9510822016c003866480870084048800b00863e8400f8f751eb220747bf808f8a7e18f459040438b2e008404886230afe0e1c07f801f008640cc82b861512d613bc0eb90548087165c04886230afe03fc38b8021003e0c6c1c381810286292c31e847b1e662d6421184810cea023c26383d50a8e010c1438bcd1042038415a82b31ff51c5e00a8007126e067476c46238b2e00840488623003e005438b9033112e3ac238bc1430e2e18f402d8ac28c5b2c8484b405b86ba095402d886b0c5a445238bc73311ce43ea311c6230ddb007c00a86888c47005449b8b2304a627c22cbc0210016445c2cb801f20b1165e1738a83002a282a2b2c6ed0c6113be00f903c89830acc27741c386b2277a0ccd1930c52442a0a1c35b13bd024603d90d100f60b7a005c0a700f6024400581990286070c03d800b11b622b43be87ed151a431c857881f21c9050e03d81430387007c0e141438286439486390af14be42f20a1c8ad02864474788871721fd066603d81990cfe188c952809100f643442b2912f049e002c897887f0982165a005cf2500164342546c1a5223e441c14e8fd6915b3de40d28f668b4740a40d29034838740a40a19034833324947b3409180f60664010910b034a434203dc07b038601ec00a8991012210dc245807b002a2a040488991003e1094501868300422854456897d0b4608c447b87d907ce103c5db82c107b20c7247bc1570abe1d922d1c8ad01221a0c2d148ad8042005404888f700f6285405e873300f6024400f842514061a0c1d987d902ae12dc19188ad0102009c76a4a898c22443a543c3351512177a0e1c0150ee5024603d8015135a005403d80910386007c02b842514061f640108a15030a2a067fc80051da929ee15b90b294f33f1415a8fdc838700540e14a439e5629060048ff8946b3cbc0048ffc94633f540048f0e9197232c81349039206436a507d1672116458c88282f3150122067cf8f5d1efe1ccc4408f748fcb0ba43f24945925a055c55d45378a9614dc48b48a788ea229a0e1c09100f6280c4d6801f004210944968a150ee626444a287d9161a070c05e4945884a1dcc4c880931289274e7648027220a25d4129916292eb2f9444249458fca25d476147e593a62102344c945204d024600a807b1406283c344807b12fa02444d647d98fb23ad2048c07b003e10940488021017a275c50a44259d6200147da40bd8fca3b0a048c0ff00f61dcc289861f086e08c4212807300e2048c10880bd012223f250ad1011d79283e03d89918d322642505d0dd000e3b6a13ac27513a70864545487b90f63d924e7c24b06b608024e3cebd00063c3a344c01f0d11270e7618007217126fe86280071d91202643290aa8d1300543448a0300f51a2603d88090d12005475780051f651a2600a88090d1226fc4e1905705d21e4454582191082))) (q (ReplayFast.packedGroup 6 0x49ec0e8402b803a42ac06889910055034685590d301d216c406890dd069615642b740e9a1a611c429f850d0d1e48b2015c24d21a611c486280970cd614d486d402781d200ac86890d3204e41d427c8027215601ac1db828d21b9009e8698019004d00ae07490d1002e00aa24dc67d015100ae75c8f6520ea00ac8628525080f01ac0e1c01d215500ae127847703860d6452d87f9241649ec01543b780d6126c86e40e9a1a2101c07490d3004f3ae47b2902708ee009a074c0e921a50b8657c89e9154503a607483b7204e13e400c90ab00f6093486d90d5204e3ae47e4861901f6184449c90d905b60b82074d0d3218a409c27c856900d618e437590ab08ce1a2c4fa90db05d603a47e44569a04e431486e881d0a8f00648554525a1ba3d9423b824f0a26007406890ab0696186452d850b0ff1101e29283b7002e3ae486e8f6508ee093c289867d003a42ac20380a88a7f42ac86e824d0a25149600b801d0a4a14be03590aa8a4b264428ad0c521ba050c7b245138a1a224c86d450da1a613dc86d45058a9e135a27ac55b143913b61258392812313fc04844d78a2e23ba263c4710882212c8f6856f182e4792089c11313c2176c5c744b7959629ba256c67b091729bc13b8a0488ff48246c281d0887b05c47b9442f8ab2257a013c0270cb5103623b824f10a90b863778af8804f11dc12780270d160b84042440788ee093450884b710860c8c015c02b08290f5e23b824f11250e4e001840c871f0e3c75d402b805602121c7c0051f9d0e265af87a286d70d6c3d1435188ee196a1a2c6f712110cb627b80ec85eb1cfc50042bd8d62170211cc6ef1071057e30c890102be034437a86ef04710ae627f8a3c856b11dc1298892855711dc56b42a988ee192214ec7bf00ce0bec513428d868a040a143c55d250d0a162ae8a1284771a0c83a90271eca0dac23b825321722924262834b0a9e49f20ebc2eb156d067660e886f033a0ae20e8c78708ea093c5c68a5a830329fc27a803482ff21dc420824d1f5105e6516853e820b0d6c082415985ce06da08ec1911305045e5968b5d10610416173827481ff002c070c47921a5037e3ca8b0881630d6c921400b8036002a053c0091fd902461798a4481071a0c054407ba1ae437451e902680b308c4058878280af286c794404f94f20acc53d404582e604ba021ca4b2171002e00f800b0086013c0229094809f010c005807b2129010e005804f008a406c7ae80570042013c02180a700b2002c02280150fb20f240bf80832102037c15a404f801601ec7ae802100f6002c80d80a700860164005805702fe00543ec808307921a0c0279080810742a4450908280f7010c02b857f020a0cd2027c0df01524222005c01f00860164027800b014e0084321404f8016010c02c8021009e015c041863d1492131400a834b0246153c540807b10d63c149438fbc8107029c02c8021009e00545408083206e41bc0a390408107002c053804300b20084027801515021df43f687ff0106101c1d7835f10d64a242a78fdb1d7e024419a4083a3be449457b915480b3015c23f8042809f002c05380430042190c02180570d060164027407b84620e34953404f8016029c021802100ae05fc3418109002a01ec203804f084a0ebc0708082809f1a0c0ab804f075e093c1af8a25165e153c2338b1b066a367c2254083815240e2027c15712fa013c12780a913122984760404fa20622848ac4043803e010c02b804f17560564254404f809e010c7ae80450239013e0218f870042010c02b804f0c7a2c84254404f821a2202021c01f0085011602b863d001615fc0c082ef16b222ec2408b9d07a9010e01080570086174c31e800b008a44448b191af121e005415e89851daa2c9479540458042015c02185d30c7a002c0229057222a459c00a82e7117623145414045808a015c021863d009e406c1c382711075013e027874100ae010c2e980210636011431e8083220a422c129888505de1fa42338a0081071d0402b85d3125a020c3a0863d04a629fc49589c90fd6226c45a84eb2482276c35f829708ce1a445a4862c8107015c2e980a70c7a42048878181070e0bbc1c7827114ba2fd43949112809f008402b80430ba6029c31e800b222e46dc82c91b1002a0bcc45d896f1505011602b80430ba6007c0108043014e015c31e800b008a46c4888905322c646bc17983a1130a0af40ab835d24b20c8c3c08f2b0486045c4ad804f01050116010831b0086029c02b863d0016011407f9167208e44140ab88a1002a274a07fc35d01fe445426b905681ff0d743a080ff11a640ca07fc35d021a055c49686a30a9e11ec2408a5d02f22b72022d117236e41648b482f311420af43b740438086011400f811d2035011608680210086029c00587330da6007c819903d0402411a021c0a700ae011433d85130c3e03fc02184c88333268c95183db0dc501160538021008a44e488a916713ae46da022c00b014e008406d8045023b015c005857f030204145a484cd090219d41ea8287109206bc1d882d2820b015c0c0857f00161414286820907aa16bc1c4860d09962f7414240458e66036c18d8109008a041436982f50a962de45b186bd16dd029e0538056820b042439986b5141e251484087e5210901ee341810480af01ec02b8f94814318448c8405780ae) (q (ReplayFast.packedGroup 6 0x2ac017802705de434486281870a4a3d9433d84710842264400985a52156409c173825305e9061e2388187002e070c7b242ef8c7a14947b281c305de43520e1c47721ba431486d818700f6070a055c02f015608dc4d490d0815700bc05583b708e212b21e7c4e5042d0ede0558471005e061c00b808f811e0eda1d5c3ab135d0ede2388437076e0eae13b8a6e8157434401780ab004e19ec56242ef8c221d3486c40ab875643440178027082218f417790c521ba436c86a90751eca1d041ae877d08ee226446780aa85df15fc1778b59091a173c3d443ab804e151c86890c50c7a039486d432d88060bec0e840ef85ee11ec5ac80ee85eb06f41e782f50fd102be4f691ea805f435c017802721a6431405790d1065a3d941d58adf09ea4374258907487570cb47b290d108e2409c1c2841521b90cb6868838521ba2b7c1d540af805e431486980270c7a181c86e850d204e0cb400c8f6508ee17e42ae80af20ea2e9c289432d804e18f486290ab065a2b3c86d432d85e61114459832c8a1b009c01790c50c0e437400b8f6508ee00748558253159e144a20ec4ff05e627b413c44098c32142a203c6770be10f1e27c83c681d70bac20440ab8e12190432f402f81d600bc20390d31eca13e423b841910864a0c40f90ab0156434408989ae81573d9423b84f90832210c941881f2156188441f9241252a49a42a78027082218f423d8b59091a173c2eb85d50156437433c81ff0dc641d416d87a68157153c23b855d20ea051409790d9069602aa203c02f004e434c27c840721a211c456f85e321ba41d459c8019048614cc855440789f218f4359801925061e5485582e713790f8630c8632805f03ac20390d3204e434423880171eca143486e83e107f207f40178a5887c3009c20e8b3904fa19e430c801d0a6209ac2a783e106262ea4934450d88e2434c20ac5590f0e29bc017c84b241647b420a801d21562d4401780111d711416285866a896f000c5374407804e03ac31e83fd8e9a10821f6c63d07e20ff4135878e840f3aec7b98f0d040e42da055c6b301561e5434d8298840f094c1c940eb804e081c07583ed096e436c8688471080d12de87690e305d613fc238899d154a181441e883f0696361492088b1052e1b0c348873f21d619cc43e8bd2880f17e439c8605022a0d2c1fc85f908ae1ce21f6c40709f20fb417590dd10b64342203d0ef21da438c23885f287db43e456f90e681d7081c013863d07da01ac0ff840709f21acc3c990db215641d407580190f71101e87690b120f200647b4847710b10fb6013863d040e434c28690db21ba0f1e40a84451165081e013820721a6143486d9027080e43442388a3920ea2ce41218b6503850f0e2388a58876f074c50284711ecd07fe1e381fe840f009c86990db204e43740f590d102c2070a0b8c47114f9058631e87e68227004c4c840e394221a4c4218b14804f009c86b407b94fe058415540278086009c03d82070226038c0b8847107660fe433f871d204e42ac7b2824f0df62d6c1a588c7057e20f4185895521b505c6071820700f6009c0b890c5076e245c27587b3107a2afc86a417190f626a2071c207022601ec01380e307863d948558683098e2b2c0b843c39eca093c57184cf08e2409c86e853921b6004c5cc8eb9055e24f47e440e3840e044c03d84711eca093c81390c521ba0d6c0714187a04e431486e85f321b5044e03d8027022619fc0c3871d003a23ac25b4187804e01ec10380db02261bf423884b5218a3d9412783b7122e13ac4b9922d11c247ac3e283c306b2164441e81870da90ede2a7858112be0d641fc4113882201ec21b8207029e11c4013801d02121414341889115c60f241db853b049e0fb45c8811321690ede34190b7076e2b2c263453b9ee214ec7af450588e2431486e8f6506b6218c282895e840f01ec0138017001e081a25bc471096e2812103c53f0d06081c38e89a900322022103c53f00324374855824d098e14ec2a790db0c320cd447d84eb0ff21f1438282068a7f006429f89a9204e26fc40482e7120e189c54a83f88a7f409c86290dd103a42aa29dc471049a1f0229cc4ff112514060ab8477049e140420c4525801e264221ecb1b0fe20cd21c8c57f0996133429d85230b9e2232146c0111321091e5c4808684770e4426640e9849a49e2041c61d121901ee01390d100f6409c0748683010626440078f65002642ac11d81710afe2ae2041d0d1204e03a412380130105091e868902701d23ae41238f650032020e04190aa848f11dc3e890750afe2c6c19a84cf09d614e47e440e9a18a08dc86e881d06b642ac00c8f65136e11dc071c973165e038c12340d18b2a082203dc0111322009c03d86830152070a03dd0c5003a0342013d0d721a603a4013828d00f6010a1dbc43d216d01ee81384f900f6434456f922d23d643742ad884320ea4a0c29382db23ca004c855407ba04e13e400990ab00d601ec86d867d02e2003c7b2428d808603a41469027218a42ac27c82e7103a189c86e806b21a10a36009802683a31efc51340e98022009a068d0ab00d6093452790dc804f009c86b402b85d20cb2013c043004e00ac23890d3204e264432d402b804e11c48698eb900560fe41518a591096482c8f68415005e2f6c0e1402b804e00ac4c88f650efa19bc33587ff10a6) (ReplayFast.packedGroup 6 0x118689789a914e10c568a684c11fc5067e18a848108c21df40cf835b14e62bca230c481062a016c30a86372412429c230889c89030c5402d9084862b2414163805b062a29cc7f084c122750c5630a861d1fd224342609156858f0aa457282a9082a016c842821721290aa602d877d17b2010a10bc66b24f619bc44d884308ee093c4ef82a90cb6199c0b48086839711cc2f140cfa326467427a905280b71a6449280cf082a085c1fc892109820b1c02d81ca858f18ec8d8405b828a016a10bc0cf082a425430a8217062a08dc31e84c10556239210bc9210cde13048d6863d14e612b20e5c4c1003a185416391dc80b71304159877d102e007414c834b042e090c0e5805b256241ba163c2b30efa205c14c8aed0696085c121805b20d9033e4928415019e0fe433781d310a613ac163860d0c7612048cc850d17be202a240c05105bd0b1e16382ab0c2a13c424042c7803a0b1a067c41507fe18f400e8615019e08dc15584818c2a3fec26091b4819f1de43a9877d102e19bc43488430c7a10dc23b80cf028a29cc256835d0982120424d8ffc858f11dc23c865b054d033e8cf865b019e23041638fbe8a1b46641e191a289e326a48ca44e59f2e0f147cf44ada36a468c0a283c5236d128e2398a32893b157c91b44858cde210c3d984848937402c4aa8fba80b719ac93d87b100b62d6c23b91ce892b11cc256448583a6473a240c4b5082219bc3be881705320acc2408fb911721aca240c4f915a2074c80a4439826204aa0cfc7ff102e0a640cf820488631df4555881717ad08ee33a823b05051076229895d0725105601090cf07df008428f43b78c72160c36e8b9f02590e3e04f83930406020410d83ee848f18dc4638b4f08ea153c123402f805e3f2a1a2c4d50d410c5e8f5913485eb002c28f42c785662d4a146d15522b23fac1469044855719d47a540b38166191a146c00d0bc109f66508ca50d7509b6539842084b700bc86b42519446459a114c00d14d1081e8fc805083f303ec31241d784b642ea0dfc0fb13f105e628f80aa82cf13fc36081be8227159431940ff8ae227aa07ac4b90c65033e25e85f91181013e0978167025101262968b1a805f00bc0eb90d3009202ac06780f5009e044c0bc80ff07f22aa40fc82071eca1d9447a81570022232a103c99114b211d47b241f9a1a203fe05580151322033c31e804f0156012483a84a70cde21a45ba85c11e71033e05580152172033c0bc8991093a0122027c0cf015601240bc81b10226013c86890dd0ab203fc5a78f64809f0df45a6804f05c5028e1be867d258e103c5a183070145077e304860b0be105e641780aa819f434c021810121ba42ac05580cf01ff00544c840cf8092033c052849b21b5033e0558049015219dc00f86e0814b13ec51e40a3858e1efc0c8822d176d013e13e826b12da2f9c1524049838602ac00a90c5022602ac0678049009e00844c8863b02f203fc47a8b4f07f2153c298404f809202ac06780210c7628b4868849501fe01ac75b8fc5009e1a840ff90728093077c089804313223d9475c824f08ea1df41c988510cd61ffc44c834d24f6227404280a5014611d456d8b6b0452012433641df819e040429790d083b7135435240cf811e033c0ebc00b219d070e00580aa819f02ac00a90c5019e434a02fc0050266027c91b88d900bd033e86e81c313223f241ae855d0cde1df43bc8869102e1d5406785c08387070c83a40cf8236033c2a241c38386005405541c3932202ac0e180ff21ba15645a781131ec9070e4c880ab21a243140e1863d03ae0c5c2fe84210c3610c41a241d78042006c00f81db03ae3da485886292055076e75b8ea10c523ab20ebc1c30042006c00f83ed03be119c240820703ae07e42a78251092a076a128c61f15a907e617b885707a9077e0e180210036007c5b4847b0a9e15ec86e81d70c3e09420ebc1d7216a3dc43e7902e83af077c0fc81d7129e2a0c7e241f9874240820efcf4d03ae3d520e1c08f0386264400a90ce8387044c28a80428227006c0554101804202ae867808f805e435a03ec0fb106613c449e402f8156009c1c28101011e01f401780ab004e044c0fc81c307f24374475887b11ee232a0e1c11315c611c486e8683081e0b6c2f8860907ce23ac43d88cb038610740ef86a7120613ac36c8307066a172c21c41f9851a01f2080c0ab004e0e1403e811302024344047802f01561a0c013863d098a29242f8854f069607e4567802f004e02ac524834b098a153c04782aa83f33dcc81890b720fe11dc129927c8203009c01780ab00fa0404448808f02260bd4868410180220e3a047c52500fb02ac013838504da01f4047802e80fb09b400b90dd076e10dc03e84210156009c0178683081e0c1c1be8b4302020f9a03ec027015600bc34180190be218241be8b4308222e1403e83f107ea2fc41308931001e07e4168832700ca15dc04d848511aa128a1dbc3f9065b48f402842f5898a153c524834b0557436c7b290ab112a0aaa136c26d21a104061638191176e04043e142ef87e60cb2136c02701562b3c48e802f004e02ac524834b098a153c86e826d146d0b6630e8f3283870df41f38b4305b102ae05590d6830f1f8c155418589fe2052055c027005e02ac0c390c5046e434404990750a4a3d944c88013215600440c29026830f))))) (q (q (q (ReplayFast.packedGroup 6 0xfe01f8212807728ec27c803a841b0d6c57441e78696090c5f041c996da08c40f782d0836718447d741998c2245120c5c7ed102e26920b4c0030875058e10c81c882430e64090415b801610f20abc5bb21ad053e002879a81930bac06441278bee0e92088c01900b504062e8871481fb18e451640f988ea092c4ef8a5f0efa06543ce889902d2199a071c2e924a61f3206ec82b10d2203a060c54b033100f63ae87068077498494583bf083100e627582db00020cec31b88c7013e00e4209803d007606cc07c869f010100e616d800300020cec04f83930e8e06cc0aa8b0b0071015623980c1135e19bc53785b50a56214c2a8850300a9033e2ca83d4815f11cc34180e280b7040402d8924810b177419a405b858e016c067808501ba13ac057820d06160afc1a58973002603f400680071d5103f602d80cf041a021405780dd09d60c2c15f834b12e6049c1858621046e2be437787fa810b0444057820d00b6033c04284eb09fe0cd42a791af09fe11dc1279197169606845a74085815e0444067805b029e0ecc086820d010a46bc1708007002610e2042c29108ee093c60186d712e620f446392090e86021c042889d1146199c0b1821d01fa0d8c1eb8705245a465a07ec49f04f603f4412414f822202bc10680cf00b60fe40a784eb09fe0cd42a78157239e056c405415782ae11dc127864b117a47320a7c20d02220fe40578501029e464c8d8855f0f8d053e10680af02220fe4280814f090a056e0069014829f0834057811107f21404067919308e61ecc2618326824f184c4d791c8822302bc06d820d00b6033c00581110afe0cd421e84eb088e04bc1a589730b750446057820d019e044427f9099235e13fc4818758822308dc2dd8477049e300c41e88c724122d6c45190a307ae429206ec30b057e0cd40ad8bc6815f033c06e805b015e004c185820d0d06171c2758111024e4524763800703fd049e2d081d282232c9c0f340dd80b6033c0578621061608dc57c818b0dde2eca057c20d00b6033c05780dd022244e406d868306fa103c1f38b43060615b40a784eb066a15dc40d8259024d053e13e91968223033c00580dd029e02bc106805b02fa0fe489c815702220f2416c84eb0bbe0cd42a78309001a001c80c828d08e64abc583834b0e020aec2ed8b0486130f240ab866f10d6214c1a582bb0bb60c2425191cf08ee2c1c3808b04861347445a791de85b3055c06d800b090a00340039019051a11cc2af8afd0b162bfa146c0131dc90446341863b0222107c1bf8969018a46bc8cb86a915c5037605780cf00b60374211863d22710376057913900b6033c2628a490a9e0d2c30990a310d6001c0098ee8815f0834067800b00b613fc16c843708e61ecc0a7883f252a0c9c1e4834304fa002c06d84ff0f8e153c21e844716360f24341828d03fe00340d18fe708e613fc06d8741015e0c245de80dd13fa28a213ec683081e09f43e3434389fe036c005805b02fa0fe40ab86ff160e2bf416d86b90b162ee45818b1b0d4e28fa193c00b029e13fc06d805b07664b0c29b83f90cba055c37f8b0715fa0b6c35c8bb9057e2c0c51f86a70c3a306458d430988ee1d0458342d98c26464402d80cf0d060b64899427d8a9e0cd43b5832684b30ec4033840b02a5083617a80ce839718f420340cf88f209641f780cf1f2a21ec0e58fa10ab2300400e8f588397016c1c28f7f114a3e62067c0cf003a09641f781cb04fa0b7c10680130d11083623984f9041a004c505427d800e016c00983ac8397016c185801d0cfa09f441a840f055a0d2c0e584730cb6414c82c842f207909f61fc85ff0397464c1a8904c819f0fbc12c8343019e0b7c0e5890312e20d120e5c473001a13e41068ffe819f0d0c12c83ef00b60c2420a80cf04fa1fbc0e583f884fb415c13e904c819f016c1f7830904b20d0c06783f90a4e0e0416d83ab08e6287422b85868757004c28c40cf81b6033c27a840d225d0c261f7825900b60dfc258830907f218040e5c1cb05bd0d0e1f78259003a1804242866b2416260416f42e1935e074c8c9425988f2249402d83ab16aa0c2c33e862105c213620c5c30b0cfa18845d7863d15f22fec156834304b2062c2ec43ab875610c221cced507ae3b6a218c3ef003a18040e985ba882b007430043c7843221fa1d5c0130d310d1600e905880b7105402d808e862b0adc1a242ed82ae413213ec981107a068402185b30b7509b62a7823a843f231c23f414588e61ef202dc0130d3209044928421082a051402d867503ff11cc1d5405b8842051433a805b082a07fc16f82370afe133427588dd14ce16ea0ffc421028a19d402d861305be0e1c7999132839b1bbc33a86ab039a1b120a2c05b082a05140ff826d0c2611cc0868001105a29bc21880c1135e1e5c2a7859106960d6c29584990b6a158c43a87570eb609f422c821f013e1d1c02e8155087109b610b85ba83ff0514218835b11ba09b416f4145808611e420a842100b60514239877d14de22642a7855911ba19cc31d8b3907061c9412186c90b75051620a805b084207fc16f863d028a18f448e85bb11ba0f1c163c01d054d07fe0ff82de855313ac176419f88e629f202dc24100b62c8c0cf405b833e016c2aa85a0833f067c1548f5c833f016c20a819f07f20b1c482866f10a6118418a84a32275) (q (ReplayFast.packedGroup 6 0x3fea0eccf2300123fc20cac1f50ffa030a07ccff500123c9a071c0e301f206263c68f1282df07d43e180c281f3038c00083af01862c4452381f70911038e000801501c503ae0089056818f0b9c27c80c681c703ac00081f501862c443ef8219055e03e40b78f2b049a038c797861913a23c941eb925682df0c7c49f834b02de0b9c5cd89b3148105be0c480090f163f0c7fc890b02de495c0718f510ff2102451a418989e61df444490951f3605bc82940f980022c4415780c3043207d43ef8f231fe200245cd904b09e624fc18f8f9306960cfa075c00103ea262c3b78b9b00224162058c1f5131501864ec8aaa8003000476180010ee61df44448ed4806313ec0754001869e00040188189075e002c0d8877300c21ccc3be866b11ce1fb43ff927b037206f40ec82e905ca095c5d581951f3e0c0c7978ffd1c6e38ec18a879904460e3a030c7730016120c0308bab1742279c337877d0a9e21a43ff8817016212f44648a91106e46ba030c77304ad000601881890002086c7f09137056e22dc27740018ee619bc000877d10a61e5c3ff82d7044212a402b80f900c246920cacf9d032a46ca16bc7731736092600b883a8163467c7fa86c7234100c6018898d224e1df4444916280c7005c8234031831202c43b980630c720b5c3be881700623f8489b88a905d22dca018c63900620d341b582b71ea206546024031846e1bac2c1824908ce00c477e84ed1ea100c615b8993069600c44228f9685af1dcc16b912d1fc244dc15b8237090e44c4553873085af0b5c77e8ff1164a1ffc2058fc3106e3fe2205c2370dd6160c7fa890b08ce196c428886d1f690b5e31c82d7069a0adc1b5c9930b3e0d642b3434d9e5a425c59283590ffe479c8d642d78b06092415b877d116e264c1a58a171112414a124c2370c723cb48c4919f05ae0f1460a40638ee6018c3be8817048a44bc7f09137225a3c4c7bf82b7115226bc45b80392079091627984a8825700e44d74031856e19ac93d80010f5e1df406e84d50a9e1a9406c8889026204ac0aa8f9b049600c44b140638ee61bf41b5822111f2015c03191a7056e22dc3e440638efa1fb400087970cde223c4298a970c2208941c48245049209347189189069a018a1b5c7731fc244dc15b88b70e6102c6058834f83121372058c0b103120eba1a0c559101d02c63b9877d0312205c3ff88f901620efc1b580568163469c05891aa8313062421642e19e36449c8b1824d152e45820c4c18905c2086c3be87ed003644d47bf881f09dd0b863b984f31736221a12bc2571e623cac40e82dd803e3c0a12bc77f0829018e16e8062843700140018ef88313095c216877303123c4c8998fe1225a0d04170912f108e28840c59139043640f2170c2e11e250d063b983410cde18e46079130868344cc7898773225e0b8622a87a5226906260c9840b046e1df43f687ff05c20624223877d0fda0b743ff80010f2e19bc44788530dfa1a1c11283890d6e495c1a0834f069a0914031919285bb0b740ec81ba83130624794440b885e18e421c843d08ae1df43f68aeb1e56102c797445785ae2c9411287ff0af2495c7cd8639233a1acc00b8aeb0c0110f60c98f29164a1fb43ff8188887346147918ff1152e09348c3442f885e10e421e84479e4a1914795443d8efa1ffc3f680010f2e19bc44788530dfa1a1c11283890d6e0d042bc9257069e0d341228b9b14ea20c416e8063209a0d8600b8f9480c711543de806308d24adc32a875f158e0d8221cc77d111246920c4ce291c4a1a1c30b91a524ae2f6c0c491e4885f1df43ff82e084af095c216d1611fda3c6c8938a97049a458a12bc42d04ae19d43b9877d1442062c89c903d04ca1bbc30c8517055e1c8436f42578ee61a1c217825709e62e6c7d08431802e4162217c7731e620d6c46182551dde005c78142578efa1ffc33788d103260dac7128ff704ae185a216c773085a44b43be866b1442062c89c9135207a186400b850b1efd10b63b9842d1e523cc477e8cd31e4e0d6c337877d10a22aac46888170492093432782570d2a1c2c38488e90aa64af2216c773164a1ffc20ac415235610b48d8441586b60dac428824d2349104e1ea91ae856319bc434817714fa1344269846f08d21cda12bc77d102e0d6c962885115c2264c17282dd048a0ac412b421b8afa135a0c4c22304360622206c51712f5102e17491e487df235446b8b6887cf46648c9807b232d0f5e29a87f887ab19ec39a43c98462030a0b4d051209a416475881691e050efe8da861123550ec6173925a86db08ac0d5827f042109be117836d04dd0eb62578630875741644e78f58808f15641ad8299127e205c40991f924121584023844106ca1c2c24882450b350ea642e87b6874b000c76b43998c223ca21bfc88908e22b221b1d127226a3dfc3ba913886a3005c826434991124a2c8fc89a082c706b40b181ae868726d41d09056867707140d5411d87520472193d05702c24132184c2e70f210c0e8d08b0f1f2d0b868c29187085a3c8a0c0cf93230246148c591871e4611540c042d9a35e465c32291a8858f037c1e2428d93aa466a13ed2831002266a13dc4a91076092c0ac4275a31209663089184836706cc7d541998332450201dc2e70075093e1ac8274843b474c30891d482774a0c4008ab10275084e31a83490095) (ReplayFast.packedGroup 6 0xa4039409185922c42046cff3002a3b3c00284f300363e52042c43b234d02062398b4a80f30b043fb4073806e467c01b8611233501be16081f3035901b600284f28083135442f8760806f1a0c020803700da01cc037837d0ece2d0c5f8836d00cd01ce1c0858112ed01be014800b00de0964005918880df1a0c01b806d0082002c037857f16362184426812900f201cc1c840798afe2c6c19a86830016005c0798273010a155c194848d089501ce341803700da1b142bf833500e609cc16486cd0d5901ce01b857f024a1a0c0368041163621340678129010a0ca404a844a80df01cc0378029226d01be014804100e601bc0fb8f2d232a469c05784551f3a005c03c815a80e71a1c341803700da010400580730afe2c6c04288610aae213419481290896025424640738d0e0ebc54282af00de1a1c020861111f202848d48789015e12a4007801712ce20ec179807c80df18fc1ea406d858a2dc2030c2db1791012e11581ef179500de039804b00c200dc025806d0082002c7918ff123124634164894d05761d541a59237093a153c262918080db002c12c4037809600dc030c41f0592020201bc04b006e00a40364037806e01840148ffa80c300dc025804100de29240a48acf00c22eec1b88f2f1e5a3a747988f2b01222f2c781822b053901be02087730cde19ac3bc884310a622d43a9808d232a466479291931d9e09cc03782db09d6247c076904d081a465a046c7790ea618dc3e586830522023403784eb23d6295c8d8834b0939023679880511e5500de0258687006e01b6341800b1622020458e82c50582019c1b882bf053e0c141838a870b16056a01bc04b006e01b2040c979018901b603686111fed01b602083990142018652484c50696259201bc687009623e403080410ee604cc046894d108e19bc3a987550fda210c03784eb23d60e148d8849d069601b415f82db037600dc76a406180820e62025c061210a0184014800b03320104030818900963c4c0698fe080c30184039c02913fd0186030800b00820764341808080c3012c014807300c2035406c80bf200d0366014834920250356020802903ee1a0c05480d31e850186020802903ee018480b800f028e3d4a030c04100520184069cb1103ea030c15780d480c33d241af8060817f1a0c2be86390f3e021439a81270cd101ce02580bf01b201043418b1103ea030c157821901ea034c03940f5932e3caa06cc0d900123fe41a482371fe503660208f2b069208dc79240bf817e012a06ac21901a502fe05f8041162207d406182af04320354069891b1ffd034e099894d011a18dc3a984270e8a301c06940d592363cc205fc041016f18443c4408d929a1ed43a984eb00dd0206054918680e702a47fc406f8266177c19a84cf0a9e036424b928680db035434d80d2809700a41d7802900821dcc34180a90e310106341804b008201961be8bbb0fea103c5f0836d07b2019a025c1b1009601044c78a4904622f342df82c106e20644140826a80971a0c020898f04620b1432380490b7201ca020c04100520eba020c0290d060194020857f010a2a1422e814b058201cc49881c4808301940368011001e00a4341800b162207d406182c1046a041c020815b0ae6088c2fe853d009601a4037848d089901be30480f480832c4416283150092030c11a81f5001e00a434186190e6a0c1c08086f309ce143c104806f0172010407a406d950a0b1418a8049036207ec032806d001600a4341808d057e0b6c18283d90046056c2b982230bfa14f404081cf0282191c04e81bb0fda1db4172883a811b2a14162831507ea01240d881fb00ca01b4014800b07a202dc011810b0a221424104808d00de11341478041068d02de54282c5062a0f4c03281fb009206c403680290d06005c0ad8573044617f429e8081039e0504323809d12ce20ec47c873d029d02062b982370356020405f85c902f5020604689f317c61132036c2370d06002c30c8a85058a2244024831500460c1c1568af917f21bcc09c850f04120234037844b016a1c0a032c0290d0607a4007808100221f84042857700da088c29e8541162207d406182c100960714032893080db00a4008800f0fc2021417e8205038a01b415d82c503d901b61b4812300ce02dc03642058d060c1c10d4081810207a41028029073e20a434181f501860c541ba82bf12d20c14304815b0aea088c2fe853d174908160f4802901020044181408183f61a0c17e8891020e07a40078029001607d40618219038a0cc41838a8713f613ac10287f9241649ec254824b010246348c0904b12524232040c24b082e109c025809d015e0204176908e83d30b5c1d982d7105207a418aca8505821dda0f4c2d700520dd415f868305760f744b083050662056c2ba82230bfa14f4304856b03d2242212bc25710ed0b5e54282c505821ddc34182d70e6a07ec31f404996ee012216bc00b00520b5c18a8274867f00147664315895202bc11042d78052005c18182d706290c7e7f8904b029e3b3218ac00b04e90c0e0ad800b0b162a1a0adcb1b0b1a056a16bc01717e22a14157802906e60afc09782db0a9e20ec11084c705ad0b964b3814f11f10b5e540896700fa3fe212bc24d1501088e005899e81670714059806683db019c0e281ec84370dcc15640a7814e3c6a0fbcf2d0012))) (q (ReplayFast.packedGroup 6 0x46c431d80e5082502e601b80e3002e003c829809f1da9021603280511e4e19d40428f2b013b11c424540859e4e3cac238809d0ee6003c0428eef0fd2094c3a18878813b01447958b131096213c8fc91ed2482062c57d8f030b4a3cba042c00f1dde004440f8f0280cb00dc8b08037014e28643d2916280bb00dc071403f963a0b2c31d803f045e047201fc03f035d014602888f880af2c745e6872b03e216240d7405180ca014431e88bb00a2017403280370362021400d80150172086402b91ad1dae3e74129841d0fe5021602e8015006e021426e861109aa3b4c04e89cc81732f3439583d304d609fc224405d84ea00dc0288065010a017426e803b02c207dc41d91b3235a186400b85051f39017604284d500ae01740288065101a002431e883b002e306c07740b78c7a0e0c3758583167216b407782610279021605b828d00ca014431e83d5010a3cb4004863d01ca46ca05bc28d00ca014431e83d500ba0e6430891a90143211c4c2408b8c7a0f5433f857d065e2d642d689b90d1a014a028c05100ca00dc0d8898f0fea0b4c3d583a70176022c5f04085806e4592028c22100a202dc050803709ba0a340329189002a07dc33591ed0ef24904042863b15d60f048d940a183ee028402b40b780a20194308878903f600dc8b082b70cde264c2cf883110d222ac1de91a9051a118c16d8341097612f44a08619077e13ac090810f0dca1a72057c773002a0762054c98d0012005478e405180a2088204ec2b70c1d024e0048f2480a301740058065006e06c4049809d01522c344c787f516da0b4c0e783a701762f8400b824303721e443f682e723f241c4836901f00a2417a054c065013a024c02e800b006e06c43088b0d131e1fd45b682d3039e0e9c5f080bb0486005c3c881b905ce1fb4835905b20ce081c80e409d801602740fb8057231202868d384550f4a46b204ec09300ba019415b86110f12167c04e8979235102764c989ff06ba46aa049c09300ca017401b81b10f220b9c41d898f0fea005c13782d28127002c049918900160964049c05d012607dc04e8056813f0b9c12a88e703f20d2c1218155042208bc532409d973620ec00b80110952259c09581168127017415b8065012612d405b83bf0c22389471488b70b3e015482880171f3101e68b1832d211501ce00a800080df005c829820d20b1019603283ae80db3b344ac918c80cb0174032806d002209ea036c00f00cb017447c8967000a2e6c124824480bf11548c2405d806e1372027cf471d9d00de02e80370c0e01b201bc05d070a00a41d78029006e019401b807900ba2c44162804f01721824340805f03da0dd44b083dd2581013e027803700cb030c10c86372412080c0078072809f017401b8b11058a01e4027806503da017a027c05d009e186458882c500f21a040d8805f001e07b408480c106ea0c1c3a783e480bf1e2430881f6809f2c4416280790a4e0e0404f81ed001e29942f385eb0b9a054c096403780be0174037803700ca20a403381ef01a606ac3048219038a1dcc55686810cae4b0201bc22100de017c01b804f014202a44cb809c81432a0404a87d910d2214c0fe82a31406006c05f80051fe1013e02e804f014202a600d805d0d0202a405740a18d0202a404ec0a11ff1013e0d8805d0a4e0c741fa83d907b60b6c1c0868115020254126888910a6095c0de876d009e08643f4854f0356087c22081cf1406119c238801b019e027418f405f806e01bc30c805d0d0220a404f806703de06ac10c8289038a0f8431886f30ee602a431b8aab1daa48241a58203258201cc365801b00be3fe2039c24d015d017e21a85f7091e1c7c2a780dd235900de014805d00be1a0401b80730186086458882c5006e03e403c805d006e003c0f6817f06ea136a05cc0c303ea034c089819513e62cfc05c821280bf00dc3b1805e81a707bc0d582890225027e1ba8307258101ce054919c80cb0dd418292c080bf265c10e405d80ba01b4025c04b059219dc1398bd506e20d9c0338bad0df2097c5f9405d80ba01b458e807900be2eec033837107de2c440fa839d053d017e02e806d07920174036803700be2f4458882af051a088447c805713fe1a144a491a680bf2c741be87671776034c3068b31042a0f7c3a587f700cd017606c806d00ca03545dd80730ee601bc0798243032219bc3be863711f2015c1df896713fe12a4434889b0fda1d143e58719013e0e4c2ae85c10266040c08c805f037219842de846d0a52134c02e839506ae21ca079cbbb179a0b8c1158994817f02fc75340d980da019406a8bbb0c7a1d9c0ef8b4d166208ac1ef80670e960a9419c82fb067a20845b480ff095618c2032cbbb046222ec3fa8b6d0c1a0194323828b00ce0dc45f083d90559035603980858ee6088447c8057077e259c2ac80dd0109034e1be840f16861d22067cbbf013501b6014806d075d0316541803903a501b6014806d11f1025613e8a8080db025400d801512ce01b4254409591f203140078011012a06c4399883b0952030c10c82030ff21ffc905926104ea13e43b08c032359031604a88f912ce0014279806f0952005c95582751076001401b83e3018a265c8d640c589f203ec26a8041117e28ac15782db17f6148205fced71d9a2e0c76c40af89e606ca050ced5235a461c45791ae812b) (q (ReplayFast.packedGroup 6 0x2c4ee403d806e00ac005801500a200f40238b0d1d9226b45b681cf072e08c403c861b10561df459688d10fda0b6c0dc824317c2250c1a5823922d2458c5e88a3722cd011e01b802b002a26b401b912709e6006c7c3403d8056186c01b80150822014400080a92562002c01b8f1b22be458421d9168805700f48c0802b007a011c0278231010208fc8cb404f80a2244c01e8047006e06c4040804f012e026c174823f043221047ca80170a420c6c00792ab231e180482681bf1d9d027e27e87710315026e023803d232d025e01e912e809f00f48978051010200ac03c803d008e465c174823f049e08648478841012e0dec58b85811526137c09780f1009d025e01e8047232e0ba401e91991f2a4b1400b800f102241347678d2d09f9020601b803d22b9013e0ba8522808f00f401580510ce201e430c86ef07ea02540238081227a013c45d4081807a011c028816f1dba00144cb91b8809f18ec04b898e808f0144338802b00f21864377809500da073c1fa804f008e099404b8080808f014437786190ce21d3c02c80470db6109c28d89088103014431f874c809f01440b7803d009e19c401580790c321bbc04a83f507aa0204132863f012f01545f0409587b21662040c05100da073c03c86ef0c3219c43a7820f0db5015630c8671064208e2023c6ef0c3219c43a7805906661b6a01ec02b007a0144586807900aa0204023809516220abc89a913905d20a5c40891ed14fe003c7bf4095805600f40288b0d00f201540408047017a1222040c0510ce61864377874f00b21b6c27582db00da073c0dd87ed25160c5c896406d8f8606aa02cc74f0c550156028804700b20154061816f0432461c8c5824d05d221da02ac05500b301440158079008e00f4586805902de06c416c82e9036e003c399405980da0164032877d111246ba02cc0510ce6186437780590e9e19ac270888280f3244c0e2833b035e07bc4cc406d85d2288411f821904ad01960028ed880b30144377861915020254238837f049a226c33184270c5d01567668443230d011e032802b007a2c3401b9127006e458c3229160807b00ac0238055007a08c45b681cf01863e4c8c38ecd16a200144fb403d808e00f402c80c316220864157918d0f4244b202ac047007a00ac028806d11760e5c4c787f516da1824166819117c201541908239046208fc8c5406d801e0166023803d00da44b2023c03d0056014402388bb04620e5c5b68609047e073c02c80c30f220b6c0408079000a2a0476c82a90771020611880c3140601e65b681cf131e0abc02fc99303ce0e2a02cc02b00a2011c5b681cf131e0b34157803d0fea01640c88be106960ec400b8425132501560c88be104620fd41458915016601c40a5811f00bd011e02a8047007a01e40fa8f7f0102004481e408188e601440c5928b237609e421383cb227101e60fa898b1f42092c0ac8011075501560078047807a00ac03c80470102025c6ef913b000a01540cf8f7e80ab37b47c08a211736015204bc005012d020603c802b007a011c040913b00f200ac01e80470102377c89885591bc600140288687032620ac51082b107d6214c46891390e7613ac21f862b0c9a2a62040c00512322e6c21840479d86013402881931db63b441ad8559008e499c15782651db101e601e8079002e0204002809714423dfc24a913880f301e4002809b173640f204dc9190efa22248d84097923213cc7d040819d463b6c4e78ec280f33b6c75881051d8500f601e806480bf117c250809a807b00ac01e82310186017a02ccb1d0fea08c4168805880bf00ac01e805116da073c4c782cd0fea08c401b81ef00ce3b24002838b00be090c4a1405f806e01e48b4403d806e06c48b49127007a030c10c805f22be156400789bb01023e1a01ec03722d237fc6fd80510d0e064c4d6809722be19bc31b8a7d07360ac42ac817110a62344237846909a2134c39d843f07d6059432684f706aa00f204bc051006e3b244d684f30ef23e1c3a98017208e27048b38265055e035c26781cc80bf014433a8037224e06c400789bb1f0e04ec01ac4731086214c37487b2805700ac8c0805f006a00ac02e89790c760764049c0e52315017e01b802b22b500d60158065231a00ac791805f00a2461c01a816f001e060201ac05d03b23b34415842910a6423401a809f010b3e4c00b904a80cb00dc8ad402b810a0194015803701c6024c31d80e512f2465a015c0652332024c04291930cde22d404b918f017600ac8cb40bb80ca024c8c9866b0c32142c7ca8065012602145cd8350812f024c8cc80bb0c6e1f2c3be88171e4a025c847813306ba046c12a86950a9e413426b91968177014406181f514421f0c8cb4097806e038c02880931d9e027c826840d07ce0d82042c03722ba0196042803700ca038c0d880bb012e02fc8d28471078605c432d8a6f212646ac82880c18a9e0e0c50b8530817f19bc4298949087611543d290952362051421f863b07063e6c2a78151142e414a04bc03701c63cac23883c31e0e030479781eb017e025a060cf2b0c320f0c78384710cd605c438780bf8d9e3cc205dc0510ee6290c06181f50f8628d427b80df16510216042919b0f12014433a80b9813a4692042c085001211543d2919d00ca1154004866f10a605143d2803701c63e6c05c90950852) (ReplayFast.packedGroup 6 0xdc896913906c63dfc89a807b09d61e7c89d403b82de00f2018c031008a00ec023c02b000223b40169131225a44e417482c709ee037c31c88b5227603b489a403b80a200ac338874d0c321bbc036863904ca069c01d403180a200040158017001e00c4022802d005600044768fe1225a40f4761809f22710116015800111da00b401b91268063003c03c83f500da08dc1328055034e00c201ec74d0c721034011403b95160b6c2e886df002e0fdc28e890880631d3431c86ef0c320fc40188647016a242421a85f5074600f2018c57f008900b60168047007600c4029918b0fca3e4a029c1b1005600044768733145e46848d78ffd1f3e085c03280c701d5013e47681b10e66015a018c03b008e00b4028800100f200ac01886390fae013c8c59183230e0934580908d002e0dec2f6904a809f00ac0188639008e00ec0168017006e06c4028802b12260c6c290800f2556013c1638ff51da2027c827404fa3423b647fe90570c020b9c0df4031807600ac000802d11da00c48c591870a9a03a201dc04700a200ac000806d0e9a18e413281a70c3205bc338802d00f20fd402785e9052a00ec56983130dce2942027c02d002e00ee028802b00da1d3431c803b04c9011e0168047009e462c8c382e9049a06da027c04700a200ac0008675005a01e447681b1009e1ccc02b86390fae15f45ac89e704c6123402987510e4a1c6c1a586a90965015e100835b236e1f947d0404f805608dc018c02b000223b400b800f006201bc0c58771009e13f47fc82b91ffd013e8db881d235d011e028802b005a01b411b8265081a00ee0d3803b15160b9c1d5403b95160b9c037402d805a00ec023802b000223b401b81b113763e1c8b384f3135a030c10c887705e600448234047807600dc8ad80370056011c31c916322be459c13e83c4808f00dc8af916322d2459c05280628077014403681cf02de00dc8b189ad156900b60158051006e19d48ad9163049a00b48b3803b1f0e058c3b484771112411c9458323046e1064043825109d605540b68061099100ee01b8fed002e003c823830d1d9100b6028802b000201e41fa8037036205bc0368237039e0994206803b034e01542bf802d00e204bc0448022807745a48b1813f211500c676d8eb11daa2074761402d8afe11940684001805a0054000402d805a00ac02880370062000401d863d1fda3fc47fe81611fea09c404583871ffe3f0c1ae8695102247b47fc8a7f001e3d4201dc02d006e038c7f64001805a00c4015803700023fb43b983a11ff900c6028816f006100e61ae855d24960af2018c02b00a200dc3bd8000805b00c4023804f007200b40158009003e0d0a018c02b008e18f401c8051145a00b401c804f00763cbc7958f3100620b7201dc03900163c9a01cc047005a00e403981d9005618f404940398056011c02e808b005a00e435a8985108e017a01cc02b008e017405b808b0c7a00b421b807300be468451a91a9213200ec19388470cde22641e686b3002e3e7c01c8ed900ae086455091af08ee094c43c4073808e25e402ec05d005a013c8c58f2300560284023405d80e60174004802b005a011c027863d01020584174892b2346467454188b509ca061400b904e810300240158047005a10dc8d091af00760c9c0088ed9002e03147cf40738056011c31e805d001200b402780e5005618f40288271070e42648db835d04da4a1a02ec02b005a011c027805d00bf3c9c0b08f2e80bb00b4023804f005618f40288271070e3cc47958f071e5e0d7449588d104da28da027c02b008e18f43a68050808f0174016c02d008e0054005803722be459c76489cb1265011e028802b0ce200b430f8f33008d00b60158051006e00b431e874d009e022c8ad8037014e00ac01b915f089e459a027c03722b60144015804f005a18f43a68037014e458c8b39169030e3e1a027c03722b600dc015802d0c7a01443a6804f22be458c8b39169088a13dc45980ed05e6018a027c03700a200ac016863d1e3609c41c3802b005a18f40a6803700a21d34053916122c6459c1289169211604cc4a68637119a1d140278ab30e12153c08a8a5308f616b404c8a54809f193c3269272807b19c437884df0d5500b601b82e0805700ac7f9802b1fee00f4016802b009e017c0fd841112160564119404f80563fc401e802d0056013c02fc0511fc222ec1188609010208fc7fe404f8c8a3fe201ec02b1fee00f420880af005a00ac30d800b00a200dc07192b11dfa3fd421d8ffe807b00ac7fb802b1fe20144016802b1dfa115401e8b1102de0abc7fc8ffd16260ba4402884e807b1dcc22a87a51ff100b601580371fd900ae016805f006e00f48ae82e90f2200ac00f8037005600f4005802d002a186c02f8051256245748c79199232600c40b4402d805600f4028805f009e00b48cb802b007a014400f826500da069c54582e7209900b6339802d232d017e01e912f005600f4046404f806e00f48ae4047806e01ca01ec02b002a00f4023805f009d02064c78b0d072e01e41fa86ef00aa02545f0405f96da073c4c782af0102001402f40818612007c758404f807a00ac00a804f000a1df43f687ff1736007c829899b2079013e76a8ec31da6093456d8159110d011e015803d00a2186c01b801500024ac420880af1736011c00f8168808f)))) (q (q (ReplayFast.packedGroup 6 0x341d040498c7a00e40178001011e0034024861304820ff41d091a8809300e4000804903961082024c02f00720004047800d00a6014402488dd07fe11e4142891c8093011c20880a900aa01a401c81b107da01440178001011e003431e806502fa01243098057054d01262628573009219dc14f837105de018c0338209045a01d2031c6830a82142407b82fb00e2019a02ac03900021084054803900a619dc14f837106ce015420182c303a20cf4031825f02b901a631e803903620e3403489ab16d101561b3837100a902a602380390c7a101c000808f07fe02a4262854f008e19dc14f8039069600bc000808f250e116a054c0470cee0a7c1a5863d080e00e4000808f00a600bc30988dd07fe11e41438f2880a318f43a68047805600e2017c039000224840174039807202a402880c700e602a402880c7045e00e4195804700ce09740574051815200e40c68047007202a419581af10920e9c033837105a5011e01c80a90656208c0238051015a019c12e88f0815b1c9c05440518642063a023c0ad007202a41958823018e08bc03380bb041608c4306860900a200a4009801d0042011c0f281ad17da0b6c1ed8a650196031435380c8819706b415787731062025c8ad40c98d2e2cfc31840c7815200e40d581c104210316264858b0505030e17f830f00cd03067cc919b235629348d240ad807202a419581e5079602b405bc4af097102be3ea88f1062201ba054c111007101be03981e50c3a044c59f806f13e502662fe847c80e702644c38b3f0d2d00e601c80c3007f10440394039807e025401c9111016e3c3a01fc0a9012a030c023910b009a00fc888910f141a238427b807b82de445201fc04d138e00e405480c3008e442c8888ebd08e2196c0b884b72066030488b4039a10202a40618047221600fc01c911710ce2c341f483c3141a469201fc047221602a404a88670072445c58680c3138e00fc0644039818e011c88580c30152031404a8a15015e003c8858559082201ec2208039109d03260088f7509ea40ca063c0a9018a011c88580c30ab202543bc83eb09ee00e6882908100724452062c0950052219a054c0a92219030e0fd80c2815302a405ec00b221102a6888800b00e602a454491130cea011c88580b71462027205bc0472216263c11887f516da0b3403c81c903ea0ddc4a18f75142a090c12340a99512444c02591112102011c885847103f63f5405480b70052445c066910481530cb44d491168097002c0394047808e02a405e4047808e02a488740478152011c11b91170c7a1844889823b1e1e3f54025854f0afe44144a99080808f011c054910c808f02a4023409983c6187404c40a981520442023c047070a012a023d10510ce18f40fd804722122a2488988bb026a08bc115874d1226445403383c50f2a0314819892d14da0a5c1a582af05c62c441308022818b00444e3866e8187011c884407b80f62faa05fc08b0b4502ee0da811080b7006402d408b8002442a03ec00500f9011e87d808b0c7a02ec2a7845105ee1b4423384531eea011c85580151d7a02fc5e6824307263c3c1cb82a0817f086411887f31e1d02ee05d80bd91da219a05dc015138e002c88680bd0176445205ec63d06a6025205dcaaf0535022e30d829b221643ec05e80151276445c50a808b001602ec88640bda21643ec00a801b142a3dd475e9105001644343bc87531faa03ec0ed91132562445c05dca4d222102de87d8b0d146102d600081788167100c1fd823d109100e6338803880a30cac31d80508097443c3098a892156012c88940af83d64442054c32b0c7a0fbc3ea861d03ca18c40c689870369029e0f08448801300247ea40a5874a3cb2050c0130c3a07942e285490c61027e00c81ad04d20fcc169409b9d9a3fc44a591828133261c3184097a08e458c8af915d15be45a204aca89222500ce1a5812d025e04c40aa8033052607e202ac067045a0152046cadb0117006c7ba4089878e030a040c0c905d613e41928831019620ca03dc07b223211d488d407b88ee11cc88e4073904e023c8564071845a191a037c5fd08fa1a5a036cfa11f363e540f58f9e80d72fdc185867d17f623fc156406184321f5202dc06100b501962548029124d018e0338bad03a1017e089805f0d2e14f449a405f90e225fc23e404f80163e4c7cd805f009e004c50189a880bf017c7ca406197ee0c2c5cc88ff057d017e041804f809e3dd202ec82305aa0cea02bc42300ae427485184ff14d5015e52486590bf501565e681dd0e55014e000806a80a306d41b78378809f00040d2825a808f209c0c98110808b0004021c02d008500f60008042805b00b401d801500361f6a01dc00104b500b6016800104b600dc0008926806f200c0cb402d805a00040078157163e2ec2018c00107f100b60fd8001004e433a015c42100030144015800111da00b400a803b017a00dc0188488807701440158001005a00ec01b80fd0062013a01bc037005600044769127006e00b400a803b135a13cc7c3403b803600b2018c0150c36002c03c83f500da2eac20d8265034e006c2f4829515a616ac58c84e2805b011401d8047008a00b4028802b000223b401886710e9a1864377806d0c72073c13281a7151644b47bf913505b616dc1dc403b806206c4028802b000200ec022802d11da) (q (ReplayFast.packedGroup 6 0x164c02e85430991017e33d82f10de6139a02ec0130d2e024c21a403782220aac01b87130e22018a01bc111006e1f5401e811103ca0144039801d063206b41fa8a46806f04440f2861d001601741fa87d5035a032401b84b90141016e01a802700a2449a01ec05b00bd00d6043803d00ca00f400e80350016456a043c03d0016021c02d801d006a456a043c03d0222002c04380a113e61f52043c03d010e0444049833d01120fd400e8318811300f40438111012601d401b80888127079430e83ad0d2d022601e8a63022100de33a800b059a1a9c0618037099101d608881e50c3a01bc05381a9066e044c03a80990971021e01e805f85f2017c0884075822602dc31a405f8c3a002c00981e50052017a032c2bf1772013e5478110807b002c05e800105ea02aa01bc5ef0b39009e01a8017009e023c01e803500a2009c0d2803700ca1ccc7d0835b24f22dec2068f9e80cb01447bf4037809e023c0328027006e069401a80511d863f8430a85a9226e103489c402780ca013c047803d004e3dd402890fb222221940a18088804f00f47ba8065009e023c028910b21f621940ff80270cea444a032c0110069013e01a8011000200f402890fb007a00d402780170002445c8888f75142a050a027c0010cfe013c7ba8237221628540ff404f802e00d201ec01d006b0a4402880350222019401e81e50faa1f7c11a860311e2071c04f403d806a00f40278083006a04440f287d5035a01d433f808680eb00d4088805100e9021e0f2861d001601bc06486a70dee132c26485750a45020e17581110c3a07940d682af052e2044905889f01050196032803500261dca041c2eb02cd01d689c80a9236d019601a811103ca01443ea81ad0fbe0abc11387d31061018647888070fa900f6028800b225a01d401e857f001600d4009806500d2013c11b891900c2020c770406180ca002c01a801300d2244201ec00b006a004c034803d211a0194030803480eb014400580752259020e019900280eb002c03a803500ca3b3400c8f93009e021c049908d00d23fc404189108127013c00588a7230d021e005918080c301841da408380160d6c019854f0b0229bc8e084751f4501d6009803480cb044401a405780263b3201ec051001644b201ac045006a08dc88b803d04b6024c1ad82291fa900f602890fb006a00f411b8074807b00d44338a15046e445c028891921f500d601e8035017900f6016803500a2002c87e800b00a200040eb4035806a024c01a8051007900d601680350129009e02886150106009a01ac057009e19d4885805122223af4238800f1eea1ccc01a88a708d62004840808714b60d9488b834b02aa16040974057809e015c03280ad220219d404e9110815b0004391808e80cb014403280012226403402b80650002444c3088083000a00047ec40838c22000404191171352448a04bc0010129020e1ad8001026e3f52032c8f3008b01440224057a2160144016912e809f02b4826809700ae013c03290331eb2000412d8689032d0196032808320b1019608880a9012d015e00c805720660004057404fa0a6014481e8057015a01940588111011e06840d187a1009e02fc832404f801e013c11b8803207102c600080132065022611b9116809f013c7ad4065801e0194044800100263dd2032c08f00ca065c7ac40af854e023a056ca07000240cc04b8057140e004c054905920a610944d440a983ca262a04bc0512079024e02890fa80fb014402140758162445a034c33f1fe1019e016910480cb0444819406383ca1c4c0e685430795015e005904a80a30144031868300fa01a4033405180a2019c30980971f32015c306809300ca00e403381a500ea419c20691d880eb018c03e80390bca019c01c81d5039e01d202bc60d012e01f401c8067034a018c05480ad1f1a45e48be805722f502a604b806701523072056c61300cd02a603389250072019c0d288dd00ce018c01c87850b75025e00b8096810b021401c409780ca0a9c03340938c2a019a032c07d00ce018c032867b00d301a430980b880eb019c309803900023b4c03a8420810b000448e407d85ea019a032c0690072018c0058085116e0194337884322ce456c4ce916280cb01a4341808500c601f4032802e80fb002c8c5809d235d019601c806705e601f417a80690d06018c04e81ff1daa003c0324085855e01a401c80670cd6066c8f68401165a248c16d8bb922cd01d601c8067034a25ec0e683cb0a1e141c219407180ca3e1a034c4a500cf00e400081c280c7012402ad1910c2600e400090d080a3014401c800102ad0146028803900760694024802f00aa018c8ad9181231a0acc55e806723162a6c3c2808480cf00e400086190dde19c403382db052e205c9308177099e0b3c19b86ae80c700ec024861300c64642033c5d10db620e41e740638076015401c81a511ba00e4017800d149a018c2d382a7002e2492031c039034a12d4017800d009245748b48097149a005c7c3405580aa090401d405784a6101413b82b480ab012401d82df08f200ec0178039001a014402a83d5012501561ea803b005e003430a803901ca027433a91b280a300ec120803900020ff40ce403b807600e2024c051009218f4253804680930124029c0b50071014601780390002096c31e83fd123a090401c800104b6) (ReplayFast.packedGroup 5 0x42040b9812f0a9e12fc016c4eb09ee016488a402b800228344168471222100960018001221e0234888400d805a000a003c1fb000700940208039005601040178031001a010400386190ce23ccc01c80030086069402540038082000c01c8031003e005430982a71da60b9c0ea84e9005d000e0018241006300ec0204007804a000c02080390002001c4978041009200e4000825b0072069416f85bb11ba06740f58042800f0214020400380820124001801b000e010401c800104b6184c76980150005001e00380550081001e00580410072000412d8613000e0e140604003809e009400180410072010c1c28001008a00fc7d08f951f362b7c7ac8a77006221ec196403f808200e4000825b007e0034017403f8016010c012804f008200e41c2800104b6011c022805117a200fc01885ff02be4132028c6770072103c53b82db005e003403f82a6808b013c012804100720004001825b00860e14036802f001a0b7c2dd8a4d11b900fe2fc8a1d08ee464a012c00b008200fc01c4003808a010c012804f008200e4000808f001611e4020803900060e14025c0010095011e0238040804b0094027c049008100960228025008200e400089910016010401c800101c20114020803900860004028804f011e00e40ea8c1d05be0ea400b82a680a3010401c800104b6010402780390002116c21082df014600c41968156809f010401c838500022822022c00f0089012e0ab82df02e22372018c041006200e2022c00b00860114020838500923b4476d8ecf0ab230043974045808200e400780011321010600591311496010487d800121710106022804b224e04440f28fe1003a40f40098ec3035a00a401082af226e0104021404b803a40f40098ec30ca23f82022c111227201ac01b83ae808705e48c2804b1e46010c00080572211010e0218455008a08943f98001221200647c9404380864602025c0012212002c0228013003a1f54034877d0ffe018416d860301350116029912c8087014c896804304ea00a48ad40438002442413a8a730152463201fc00101c100f60888005106218dc16d920900c100de08881e5003a071c180831114c60b3446f87d4806b01ac08840278222000c59288310ffe0b6c030400b8016009c15f8bb9009e002c0138bb9006e0b2403e8035006f011404a40358016009c5dc8035059200fa013c037006a009c01e8013220900f601a805b006e009c882916302221f5400c8219135a21fc0384037806a009c028802d224d002e005803d006e012a01ec051008600de01b80290016025a01bc001001600d401391048017002c01e8111006e01d433d805f0d2e))) (q (ReplayFast.packedGroup 4 0x2a47678ed913a23b6a008c00301b6003c0f281ad055e1f7c01e80a900220fcc1698ff314e63ffa008c07911f1003e003800303ca06b415787df0faa004c059823d044e0fd447888df05b620c401383990149002601080428003096c000910f001e022c30891130022002478740118006000488786112226004401480668013000c000804d044a00548828009076a2aac840834b06b60edc88b40098002002200ac003000202441648ebd17aa0d2c1c44011800202540018001002a42041ac8011142a244200ac0030002004475e8fd5142a005400d801f22223dd4819814313be445c2c18032802b000c0058011000228548868043002a005c7ba821722210056005804300023f54086910d00223af46de8db92066008c07d807700f20eec0b98015102e00941bd8182804b000c000911706b60a6496282af04ca24b200ac4f925161dc4930868b0ca6039c25f89e30856124c2e1816b0b1e2d9a008c00b0002443c8868011002a40cc0218fd50c22444c0149105010201ea007c00304b60004007806700520252007c25b0002443c012800100563dd40078a148057000c0008adb2221009612d8001012a002c000910d221e0094021802b00f200bc7ba819f135e00b488b402f8016000c03c8001221a24643be866f1222445c3ee88690696) (q (ReplayFast.packedGroup 3 0x10c00c8f510f763fe2002c001003a096c00080150022001c002800f208e19bc421800904ce00647c3400f800e001412d80010022003c00d80210086005c011401b800a096c00086510042004433788430086099c00c8f9e801f001400180150efa1ffc00787d50c060182003c25b00020054010801300863b247698eb101023b64003803712ad005e30089ae8023004400b80110036007c539801d2099008e00c8f588037006c008801d208d007e00180a90689006e0088029002f007441d401180220056014803500de1f52008c01300221f5400c82191f0e26b4001887f22c5004600180210086020c30e80130022) (ReplayFast.packedGroup 1 0xd0006209c00040038222064c000c25b000200140058ff5002a457c00580030026079476889ef00790016001825b000200440028ff70042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39652 : (runProg 6 (evenMask 217) (s39652,get4 s39652 0) p39652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h98 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s39652 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3525,(R (R Z7261 u74 74) u119 119),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5001,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1651 96),Z5727,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),(R (R Z6496 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3761,(R (R Z7413 u34 34) u98 98),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5139,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,Z5958,Z2014,Z2014⟩,⟨(R u113 Z2937 113),(R Z6682 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z591,Z4752,(R Z7573 u118 118),Z591⟩,⟨Z1395,Z5288,Z1395,Z1395⟩,⟨Z2210,Z6124,Z2210,Z2210⟩,⟨Z3109,(R Z6915 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z777,Z4915,(R (R Z7733 u34 34) u98 98),Z777⟩,⟨Z1511,Z5557,Z1511,Z1511⟩,⟨Z2340,Z6320,Z2340,Z2340⟩,⟨Z3327,Z7111,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3579,Z7307,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1102,Z5030,Z1102,Z1102⟩,⟨Z1808,Z5760,Z1808,Z1808⟩,⟨(R u113 Z2616 113),(R (R Z6540 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z356,Z3828,(R Z7480 u118 118),Z356⟩,⟨Z1287,Z5186,Z1287,Z1287⟩,⟨(R u112 Z2058 112),Z6001,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2978,Z6734,Z2978,Z2978⟩⟩,⟨⟨Z648,Z4778,Z7617,Z648⟩,⟨Z1413,Z5362,Z1413,Z1413⟩,⟨Z2239,Z6168,Z2239,Z2239⟩,⟨Z3155,(R Z6988 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R u50 Z902 50),Z4935,(R (R Z7752 u34 34) u98 98),(R u50 Z902 50)⟩,⟨(R u32 Z1533 32),Z5580,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),Z6374,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3390,(R (R Z7136 u34 34) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3649,(R Z7339 u119 119),(R u67 Z174 67)⟩,⟨(R Z1147 u118 118),Z5060,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5826,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2745 50),(R (R Z6568 u34 34) u98 98),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z470,Z3863,Z7510,Z470⟩,⟨Z1335,Z5227,Z1335,Z1335⟩,⟨Z2110,Z6042,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),Z6817,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z693,Z4820,(R Z7655 u118 118),Z693⟩,⟨(R u96 Z1451 96),Z5430,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3222,(R Z7029 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u67 Z968 67),Z4951,(R Z7793 u119 119),(R u67 Z968 67)⟩,⟨(R u32 Z1575 32),Z5649,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),Z6414,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,(R Z7186 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3699,Z7368,(R Z270 u5 5)⟩,⟨Z1188,Z5093,Z1188,Z1188⟩,⟨(R Z1972 u98 98),Z5859,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6612 u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z3881,Z7532,Z522⟩,⟨Z1368,Z5259,Z1368,Z1368⟩,⟨Z2168,(R Z6084 u118 118),Z2168,Z2168⟩,⟨Z3050,Z6855,Z3050,Z3050⟩⟩,⟨⟨Z740,Z4875,(R (R (R Z7692 u34 34) u98 98) u118 118),Z740⟩,⟨Z1488,Z5514,Z1488,Z1488⟩,⟨Z2316,(R Z6276 u118 118),Z2316,Z2316⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7083,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1016,Z4976,Z1016,Z1016⟩,⟨(R u96 Z1607 96),Z5693,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),(R (R Z6454 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,(R (R (R Z7228 u34 34) u74 74) u98 98),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3531,(R Z7271 u74 74),(R u1 Z40 1)⟩,⟨Z1070,Z5007,Z1070,Z1070⟩,⟨(R u96 Z1655 96),Z5733,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2511 113),Z6508,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u67 Z331 67),Z3778,Z7432,(R u67 Z331 67)⟩,⟨(R u96 Z1242 96),Z5144,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2026 u119 119),Z5966,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u50 Z2957 50),(R Z6692 u119 119),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z616,Z4760,(R (R Z7588 u34 34) u98 98),Z616⟩,⟨Z1400,Z5293,Z1400,Z1400⟩,⟨Z2219,Z6134,Z2219,Z2219⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6949 u34 34) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4923,(R (R Z7738 u34 34) u98 98),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1515,Z5561,Z1515,Z1515⟩,⟨Z2344,Z6340,Z2344,Z2344⟩,⟨Z3335,Z7119,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z153,Z3596,Z7312,Z153⟩,⟨Z1121,Z5035,Z1121,Z1121⟩,⟨Z1825,Z5791,Z1825,Z1825⟩,⟨(R u116 Z2672 116),(R (R (R Z6551 u34 34) u98 98) u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z374,Z3832,Z7488,Z374⟩,⟨(R (R Z1304 u73 73) u81 81),Z5194,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R Z6012 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R (R Z6760 u74 74) u119 119),Z2991,Z2991⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4782,Z7634,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1420 32),Z5379,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),(R Z6180 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3163,(R (R (R Z6996 u34 34) u98 98) u118 118),Z3163,Z3163⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4939,(R (R (R Z7761 u34 34) u98 98) u118 118),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1547 96),Z5584,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2386 112),Z6392,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,(R Z7154 u119 119),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z187,Z3661,Z7345,Z187⟩,⟨Z1159,Z5065,Z1159,Z1159⟩,⟨Z1911,Z5830,Z1911,Z1911⟩,⟨Z2749,Z6576,Z2749,Z2749⟩⟩,⟨⟨Z474,Z3868,(R Z7518 u119 119),Z474⟩,⟨Z1342,Z5232,Z1342,Z1342⟩,⟨(R (R Z2133 u73 73) u97 97),Z6050,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3031,(R (R Z6829 u34 34) u98 98),Z3031,Z3031⟩⟩,⟨⟨Z705,Z4824,(R Z7663 u119 119),Z705⟩,⟨(R u96 Z1458 96),Z5462,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z6242,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,Z7035,Z3234,Z3234⟩⟩,⟨⟨Z980,Z4957,(R (R Z7808 u118 118) u119 119),Z980⟩,⟨(R u32 Z1579 32),Z5658,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R Z6430 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3443,(R (R (R Z7205 u34 34) u74 74) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z289,Z3706,(R Z7390 u118 118),Z289⟩,⟨(R Z1198 u119 119),Z5107,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1978,Z5864,Z1978,Z1978⟩,⟨Z2840,Z6620,Z2840,Z2840⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3886,Z7545,(R (R Z536 u3 3) u9 9)⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨(R (R Z2188 u74 74) u98 98),Z6096,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3075,(R Z6876 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z747,Z4882,(R (R Z7696 u34 34) u98 98),Z747⟩,⟨Z1498,Z5529,Z1498,Z1498⟩,⟨Z2326,Z6286,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7088,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u116 Z1024 116),Z4981,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u32 Z1629 32),Z5697,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),Z6460,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3501,(R Z7235 u74 74),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3555,(R (R Z7285 u74 74) u118 118),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R Z1089 u69 69) u81 81),Z5016,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6524,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z336,Z3820,(R (R Z7446 u34 34) u98 98),Z336⟩,⟨Z1254,Z5152,Z1254,Z1254⟩,⟨(R u48 Z2032 48),Z5978,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u50 Z2961 50),(R Z6700 u119 119),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z622,Z4769,(R (R (R Z7593 u34 34) u98 98) u119 119),Z622⟩,⟨Z1404,Z5305,Z1404,Z1404⟩,⟨Z2228,Z6142,Z2228,Z2228⟩,⟨Z3139,Z6963,Z3139,Z3139⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4927,(R (R (R Z7743 u34 34) u98 98) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1519,Z5565,Z1519,Z1519⟩,⟨(R u48 Z2350 48),Z6348,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,Z7126,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z158,Z3616,Z7319,Z158⟩,⟨Z1127,Z5046,Z1127,Z1127⟩,⟨(R u116 Z1852 116),Z5809,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z6557 u34 34) u98 98),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z380,Z3855,Z7494,Z380⟩,⟨Z1313,Z5198,Z1313,Z1313⟩,⟨(R u112 Z2074 112),Z6022,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u114 114),(R (R Z6769 u34 34) u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z671,Z4794,(R (R Z7645 u34 34) u98 98),Z671⟩,⟨(R u32 Z1430 32),Z5407,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z6192 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R (R Z7000 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z936,Z4943,(R (R (R Z7765 u34 34) u98 98) u119 119),Z936⟩,⟨(R u96 Z1557 96),Z5597,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2390 112),Z6402,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3417,(R Z7168 u119 119),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z260,Z3668,(R (R (R Z7357 u34 34) u98 98) u118 118),Z260⟩,⟨Z1165,Z5069,Z1165,Z1165⟩,⟨(R (R Z1923 u69 69) u97 97),Z5836,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u50 Z2753 50),(R Z6588 u119 119),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z479,Z3872,(R (R Z7523 u34 34) u98 98),Z479⟩,⟨Z1355,Z5236,Z1355,Z1355⟩,⟨Z2140,Z6060,Z2140,Z2140⟩,⟨Z3041,(R (R Z6841 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨Z721,Z4846,(R (R Z7678 u118 118) u119 119),Z721⟩,⟨Z1478,Z5484,Z1478,Z1478⟩,⟨Z2303,Z6250,Z2303,Z2303⟩,⟨Z3253,(R (R (R Z7043 u34 34) u74 74) u98 98),Z3253,Z3253⟩⟩,⟨⟨Z990,Z4967,Z7817,Z990⟩,⟨(R u96 Z1599 96),Z5674,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),Z6440,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3451,(R Z7215 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3719,Z7396,(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1210 32),Z5116,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,Z5871,Z1989,Z1989⟩,⟨(R u113 Z2921 113),(R Z6636 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u67 Z556 67),Z4739,(R Z7560 u118 118),(R u67 Z556 67)⟩,⟨Z1379,Z5267,Z1379,Z1379⟩,⟨Z2198,(R Z6104 u74 74),Z2198,Z2198⟩,⟨Z3081,(R Z6896 u118 118),Z3081,Z3081⟩⟩,⟨⟨Z762,Z4904,(R Z7701 u119 119),Z762⟩,⟨Z1503,Z5537,Z1503,Z1503⟩,⟨Z2330,Z6294,Z2330,Z2330⟩,⟨Z3319,Z7093,Z3319,Z3319⟩⟩,⟨⟨Z1029,Z4992,Z1029,Z1029⟩,⟨(R u96 Z1643 96),Z5705,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),(R Z6476 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3509,(R (R (R Z7248 u34 34) u74 74) u98 98),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3561,(R Z7292 u74 74),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1095,Z5020,Z1095,Z1095⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5746,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z6534 u34 34) u98 98),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z346,Z3824,(R (R Z7451 u34 34) u98 98),Z346⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5173,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R (R Z5992 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,Z6712,Z2965,Z2965⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4773,Z7597,(R (R Z640 u5 5) u9 9)⟩,⟨Z1409,Z5332,Z1409,Z1409⟩,⟨Z2235,(R Z6156 u119 119),Z2235,Z2235⟩,⟨Z3151,Z6980,Z3151,Z3151⟩⟩,⟨⟨Z897,Z4931,(R (R Z7747 u34 34) u98 98),Z897⟩,⟨(R u32 Z1523 32),Z5575,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R (R Z6364 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,(R (R (R Z7132 u34 34) u98 98) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3620,Z7331,(R Z162 u3 3)⟩,⟨(R Z1143 u118 118),Z5056,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1873,Z5816,Z1873,Z1873⟩,⟨(R u113 Z2724 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z392,Z3859,(R (R Z7502 u34 34) u98 98),Z392⟩,⟨Z1328,Z5217,Z1328,Z1328⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6034 u74 74),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3006,(R (R Z6796 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨Z679,Z4807,(R (R Z7650 u34 34) u98 98),Z679⟩,⟨(R u96 Z1444 96),Z5423,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R Z6202 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3207,Z7014,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4947,(R Z7772 u119 119),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1561 96),Z5624,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),(R (R Z6409 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3427,(R Z7180 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z265,Z3675,(R (R Z7361 u34 34) u98 98),Z265⟩,⟨Z1175,Z5077,Z1175,Z1175⟩,⟨(R Z1950 u34 34),Z5854,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2796,Z6598,Z2796,Z2796⟩⟩,⟨⟨(R Z484 u9 9),Z3877,(R (R Z7528 u34 34) u98 98),(R Z484 u9 9)⟩,⟨(R Z1359 u74 74),Z5253,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2159,Z6066,Z2159,Z2159⟩,⟨Z3046,(R (R Z6846 u34 34) u98 98),Z3046,Z3046⟩⟩,⟨⟨Z736,Z4860,Z7687,Z736⟩,⟨Z1483,Z5502,Z1483,Z1483⟩,⟨Z2312,Z6260,Z2312,Z2312⟩,⟨(R Z3262 u119 119),(R (R Z7058 u34 34) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z997,Z4971,(R (R Z7843 u118 118) u119 119),Z997⟩,⟨(R u96 Z1603 96),Z5683,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),Z6448,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,(R (R Z7222 u74 74) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z308,Z3756,Z7404,Z308⟩,⟨(R u32 Z1219 32),Z5132,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1997,(R Z5938 u119 119),Z1997,Z1997⟩,⟨(R u113 Z2930 113),Z6648,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z565,Z4745,Z7566,Z565⟩,⟨Z1388,Z5277,Z1388,Z1388⟩,⟨Z2204,Z6114,Z2204,Z2204⟩,⟨(R u116 Z3093 116),(R Z6905 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z772,Z4911,(R (R Z7723 u118 118) u119 119),Z772⟩,⟨Z1507,Z5541,Z1507,Z1507⟩,⟨Z2335,Z6308,Z2335,Z2335⟩,⟨Z3323,Z7099,Z3323,Z3323⟩⟩,⟨⟨Z1036,Z4996,Z1036,Z1036⟩,⟨(R u96 Z1647 96),Z5720,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),Z6492,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3519,(R (R (R (R Z7253 u34 34) u74 74) u98 98) u119 119),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3527,(R Z7264 u74 74),(R u1 Z36 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5002,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1652 96),Z5728,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),Z6498,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3762,Z7422,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5141,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z5960,Z2016,Z2016⟩,⟨(R u113 Z2939 113),(R Z6684 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z612 u74 74),Z4754,Z7577,(R Z612 u74 74)⟩,⟨Z1397,Z5289,Z1397,Z1397⟩,⟨Z2212,Z6128,Z2212,Z2212⟩,⟨Z3115,(R (R Z6922 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4916,(R (R Z7734 u34 34) u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1512,Z5558,Z1512,Z1512⟩,⟨Z2341,Z6324,Z2341,Z2341⟩,⟨Z3328,(R Z7113 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3589,Z7308,(R u67 Z139 67)⟩,⟨Z1103,Z5031,Z1103,Z1103⟩,⟨(R u67 Z1809 67),Z5774,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2617 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z3829,(R Z7481 u118 118),Z359⟩,⟨Z1293,Z5189,Z1293,Z1293⟩,⟨(R u112 Z2061 112),Z6002,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R (R Z6738 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z654,Z4779,(R (R Z7623 u118 118) u119 119),Z654⟩,⟨(R u32 Z1414 32),Z5368,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2240,(R Z6176 u74 74),Z2240,Z2240⟩,⟨Z3156,(R (R Z6992 u34 34) u98 98),Z3156,Z3156⟩⟩,⟨⟨(R u50 Z903 50),Z4936,(R (R Z7753 u34 34) u98 98),(R u50 Z903 50)⟩,⟨(R u32 Z1534 32),Z5581,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),Z6376,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,Z7144,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3651,Z7341,(R u67 Z177 67)⟩,⟨Z1148,Z5061,Z1148,Z1148⟩,⟨Z1899,Z5827,Z1899,Z1899⟩,⟨(R u50 Z2746 50),Z6570,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z471,Z3864,Z7511,Z471⟩,⟨Z1337,Z5229,Z1337,Z1337⟩,⟨Z2121,Z6044,Z2121,Z2121⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6819 u34 34) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z694,Z4821,(R Z7656 u119 119),Z694⟩,⟨(R u96 Z1452 96),Z5453,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6224 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3223,(R Z7031 u119 119),Z3223,Z3223⟩⟩,⟨⟨(R u67 Z970 67),Z4952,Z7794,(R u67 Z970 67)⟩,⟨(R u32 Z1576 32),Z5652,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),Z6416,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3436,(R (R (R Z7192 u34 34) u74 74) u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3701,Z7375,(R Z272 u5 5)⟩,⟨Z1195,Z5097,Z1195,Z1195⟩,⟨(R Z1974 u118 118),Z5860,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6613 u119 119),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z3883,Z7539,Z531⟩,⟨Z1369,Z5260,Z1369,Z1369⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6088 u119 119),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3051,(R Z6858 u118 118),Z3051,Z3051⟩⟩,⟨⟨Z741,Z4877,(R (R (R Z7693 u34 34) u98 98) u119 119),Z741⟩,⟨Z1489,Z5521,Z1489,Z1489⟩,⟨Z2318,(R Z6280 u119 119),Z2318,Z2318⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7084,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1017,Z4977,Z1017,Z1017⟩,⟨(R u96 Z1608 96),Z5694,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2463 48),(R (R Z6455 u34 34) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3495,(R Z7230 u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3533,(R (R Z7274 u74 74) u119 119),(R u1 Z41 1)⟩,⟨Z1072,Z5013,Z1072,Z1072⟩,⟨(R u96 Z1656 96),Z5738,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2512 113),(R Z6514 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u67 Z332 67),Z3783,(R (R Z7434 u34 34) u98 98),(R u67 Z332 67)⟩,⟨(R u96 Z1244 96),Z5145,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2027 u119 119),Z5968,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2958,(R Z6694 u119 119),Z2958,Z2958⟩⟩,⟨⟨(R Z617 u74 74),Z4762,(R (R Z7589 u34 34) u98 98),(R Z617 u74 74)⟩,⟨Z1401,Z5298,Z1401,Z1401⟩,⟨Z2225,Z6136,Z2225,Z2225⟩,⟨(R (R Z3130 u53 53) u57 57),Z6951,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4924,(R (R Z7739 u34 34) u98 98),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1516,Z5562,Z1516,Z1516⟩,⟨Z2345,Z6342,Z2345,Z2345⟩,⟨Z3337,Z7120,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z154,Z3613,Z7313,Z154⟩,⟨Z1122,Z5036,Z1122,Z1122⟩,⟨Z1827,Z5792,Z1827,Z1827⟩,⟨(R u116 Z2673 116),(R (R (R Z6552 u34 34) u98 98) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z377,Z3849,(R (R Z7491 u34 34) u98 98),Z377⟩,⟨(R (R Z1305 u73 73) u81 81),Z5195,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),(R Z6014 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u114 114),(R Z6762 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z668 u69 69),Z4783,Z7635,(R Z668 u69 69)⟩,⟨(R u32 Z1424 32),Z5380,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),(R Z6182 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3165,(R (R (R Z6997 u34 34) u98 98) u119 119),Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4940,(R (R (R Z7762 u34 34) u98 98) u118 118),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1548 96),Z5585,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),Z6394,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,(R (R Z7163 u118 118) u119 119),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3663,(R (R Z7353 u34 34) u98 98),(R Z193 u66 66)⟩,⟨Z1160,Z5066,Z1160,Z1160⟩,⟨(R (R Z1919 u69 69) u97 97),Z5831,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2750,(R Z6582 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z475,Z3869,Z7520,Z475⟩,⟨Z1348,Z5233,Z1348,Z1348⟩,⟨(R (R Z2134 u73 73) u97 97),Z6052,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3032,Z6831,Z3032,Z3032⟩⟩,⟨⟨Z706,Z4825,Z7665,Z706⟩,⟨Z1466,Z5473,Z1466,Z1466⟩,⟨(R u112 Z2286 112),Z6244,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3235,Z7036,Z3235,Z3235⟩⟩,⟨⟨(R u67 Z981 67),Z4958,(R Z7809 u118 118),(R u67 Z981 67)⟩,⟨(R u32 Z1580 32),Z5659,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R Z6432 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3445,(R (R Z7211 u74 74) u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z293,Z3708,(R Z7391 u118 118),Z293⟩,⟨(R Z1199 u119 119),Z5109,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1984,Z5865,Z1984,Z1984⟩,⟨(R Z2865 u52 52),Z6624,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4733,Z7549,(R (R Z538 u3 3) u9 9)⟩,⟨Z1376,Z5264,Z1376,Z1376⟩,⟨Z2189,Z6098,Z2189,Z2189⟩,⟨(R Z3077 u52 52),Z6889,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z748,Z4889,Z7697,Z748⟩,⟨Z1499,Z5533,Z1499,Z1499⟩,⟨Z2327,Z6288,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7090 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u116 Z1025 116),Z4983,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u32 Z1632 32),Z5702,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2472 112),Z6464,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3503,(R Z7237 u74 74),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3557,(R (R Z7287 u74 74) u119 119),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R Z1091 u69 69) u81 81),Z5017,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1770,Z5743,Z1770,Z1770⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6526,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨(R u67 Z343 67),Z3821,(R (R (R Z7448 u34 34) u98 98) u118 118),(R u67 Z343 67)⟩,⟨Z1255,Z5157,Z1255,Z1255⟩,⟨(R u48 Z2035 48),Z5982,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,Z6704,Z2962,Z2962⟩⟩,⟨⟨Z628,Z4770,(R (R Z7594 u34 34) u98 98),Z628⟩,⟨Z1405,Z5306,Z1405,Z1405⟩,⟨Z2229,Z6144,Z2229,Z2229⟩,⟨Z3145,(R (R Z6972 u34 34) u98 98),Z3145,Z3145⟩⟩,⟨⟨Z883,Z4928,(R (R (R Z7744 u34 34) u98 98) u119 119),Z883⟩,⟨(R u32 Z1520 32),Z5571,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),Z6352,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,(R (R Z7128 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z159,Z3617,(R (R Z7322 u34 34) u98 98),Z159⟩,⟨Z1129,Z5049,Z1129,Z1129⟩,⟨(R u116 Z1863 116),Z5810,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z6558 u34 34) u98 98),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z382,Z3856,Z7498,Z382⟩,⟨Z1315,Z5203,Z1315,Z1315⟩,⟨(R u112 Z2076 112),Z6026,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2998 u114 114),Z6770,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z676,Z4799,(R (R (R Z7647 u34 34) u98 98) u118 118),Z676⟩,⟨(R u32 Z1431 32),Z5414,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z6194 u34 34) u74 74) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,Z7009,Z3182,Z3182⟩⟩,⟨⟨Z941,Z4944,(R (R Z7766 u34 34) u98 98),Z941⟩,⟨(R u96 Z1558 96),Z5603,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3420,(R Z7177 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z261,Z3670,(R (R (R Z7358 u34 34) u98 98) u119 119),Z261⟩,⟨Z1167,Z5070,Z1167,Z1167⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨Z2754,Z6592,Z2754,Z2754⟩⟩,⟨⟨(R Z480 u9 9),Z3874,(R (R Z7524 u34 34) u98 98),(R Z480 u9 9)⟩,⟨(R Z1356 u74 74),Z5241,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2143,(R (R Z6061 u34 34) u98 98),Z2143,Z2143⟩,⟨Z3042,(R (R (R Z6843 u34 34) u98 98) u118 118),Z3042,Z3042⟩⟩,⟨⟨(R Z723 u74 74),Z4848,(R Z7683 u119 119),(R Z723 u74 74)⟩,⟨Z1479,Z5487,Z1479,Z1479⟩,⟨Z2307,Z6252,Z2307,Z2307⟩,⟨(R Z3258 u119 119),(R Z7050 u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z991,Z4968,(R (R Z7823 u118 118) u119 119),Z991⟩,⟨(R u96 Z1600 96),Z5679,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),Z6442,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,(R Z7216 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3733,Z7398,(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1215 32),Z5122,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z5872,Z1990,Z1990⟩,⟨(R u113 Z2924 113),(R Z6640 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z557,Z4740,(R Z7562 u119 119),Z557⟩,⟨Z1380,Z5269,Z1380,Z1380⟩,⟨Z2200,Z6108,Z2200,Z2200⟩,⟨(R u116 Z3086 116),Z6899,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z764,Z4905,(R Z7707 u118 118),Z764⟩,⟨Z1504,Z5538,Z1504,Z1504⟩,⟨Z2332,Z6298,Z2332,Z2332⟩,⟨Z3320,Z7094,Z3320,Z3320⟩⟩,⟨⟨(R u116 Z1030 116),Z4993,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1644 96),Z5706,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),(R Z6480 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,(R (R (R Z7249 u34 34) u74 74) u98 98),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3564,(R (R Z7297 u34 34) u98 98),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1098,Z5021,Z1098,Z1098⟩,⟨Z1796,Z5748,Z1796,Z1796⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z6537 u34 34) u98 98),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3825,(R (R Z7452 u34 34) u98 98),(R Z350 u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5183,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z5994,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2966 50),(R Z6714 u74 74),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4774,(R Z7601 u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨Z1410,Z5342,Z1410,Z1410⟩,⟨Z2236,Z6162,Z2236,Z2236⟩,⟨Z3152,(R (R Z6982 u34 34) u98 98),Z3152,Z3152⟩⟩,⟨⟨(R u50 Z898 50),Z4932,(R (R (R Z7749 u34 34) u98 98) u118 118),(R u50 Z898 50)⟩,⟨(R u32 Z1530 32),Z5576,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2362 48),Z6366,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,(R (R (R Z7133 u34 34) u98 98) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3644,Z7332,(R Z163 u3 3)⟩,⟨(R Z1144 u118 118),Z5057,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5823,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2725 113),(R (R Z6563 u34 34) u98 98),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z403,Z3860,Z7503,Z403⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6035 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z6805,Z3009,Z3009⟩⟩,⟨⟨Z680,Z4808,(R (R Z7651 u34 34) u98 98),Z680⟩,⟨(R u96 Z1445 96),Z5425,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z6204 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3208 u118 118),(R Z7018 u119 119),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4948,Z7781,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1572,Z5630,Z1572,Z1572⟩,⟨(R u48 Z2405 48),(R (R Z6410 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3428,(R Z7181 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z267,Z3677,(R Z7365 u118 118),Z267⟩,⟨Z1177,Z5078,Z1177,Z1177⟩,⟨Z1954,Z5855,Z1954,Z1954⟩,⟨Z2797,Z6600,Z2797,Z2797⟩⟩,⟨⟨Z512,Z3878,(R (R Z7529 u34 34) u98 98),Z512⟩,⟨Z1360,Z5255,Z1360,Z1360⟩,⟨(R Z2161 u34 34),Z6070,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3047,(R (R Z6847 u34 34) u98 98),Z3047,Z3047⟩⟩,⟨⟨Z737,Z4862,(R (R Z7688 u34 34) u98 98),Z737⟩,⟨Z1484,Z5505,Z1484,Z1484⟩,⟨Z2313,Z6264,Z2313,Z2313⟩,⟨Z3264,Z7067,Z3264,Z3264⟩⟩,⟨⟨(R Z1011 u52 52),Z4972,(R (R Z7844 u118 118) u119 119),(R Z1011 u52 52)⟩,⟨(R u96 Z1604 96),Z5684,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),Z6450,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3460,(R (R Z7223 u74 74) u119 119),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z309,Z3758,(R Z7407 u119 119),Z309⟩,⟨(R u32 Z1221 32),Z5133,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1998,Z5951,Z1998,Z1998⟩,⟨(R u113 Z2933 113),Z6652,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z4746,(R (R Z7568 u34 34) u98 98),Z567⟩,⟨Z1389,Z5284,Z1389,Z1389⟩,⟨Z2205,Z6118,Z2205,Z2205⟩,⟨Z3101,(R Z6906 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z773,Z4912,(R Z7725 u118 118),Z773⟩,⟨Z1508,Z5543,Z1508,Z1508⟩,⟨Z2336,(R (R Z6310 u34 34) u98 98),Z2336,Z2336⟩,⟨Z3324,(R Z7103 u119 119),Z3324,Z3324⟩⟩,⟨⟨Z1042,Z4997,Z1042,Z1042⟩,⟨(R u96 Z1648 96),Z5723,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R (R Z6493 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3521,(R (R (R Z7254 u34 34) u74 74) u98 98),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3528,(R (R Z7268 u74 74) u119 119),(R u1 Z37 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5004,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1653 96),Z5730,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),Z6500,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3763,(R (R Z7424 u34 34) u98 98),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5142,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2024 u119 119),(R Z5962 u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2942,(R Z6686 u118 118),Z2942,Z2942⟩⟩,⟨⟨(R Z613 u74 74),Z4756,(R (R Z7578 u34 34) u98 98),(R Z613 u74 74)⟩,⟨Z1398,Z5290,Z1398,Z1398⟩,⟨Z2217,(R (R Z6130 u34 34) u98 98),Z2217,Z2217⟩,⟨Z3121,(R Z6928 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4921,(R (R (R Z7736 u34 34) u98 98) u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1513,Z5559,Z1513,Z1513⟩,⟨Z2342,(R Z6332 u118 118),Z2342,Z2342⟩,⟨Z3331,Z7116,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z141,Z3594,Z7309,Z141⟩,⟨Z1105,Z5033,Z1105,Z1105⟩,⟨(R Z1812 u97 97),Z5785,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2664 116),(R (R (R Z6549 u34 34) u98 98) u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z360,Z3830,(R Z7482 u118 118),Z360⟩,⟨(R (R Z1301 u73 73) u81 81),Z5192,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6003,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,(R Z6752 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z660,Z4780,(R Z7629 u119 119),Z660⟩,⟨(R u32 Z1418 32),Z5375,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2241,(R Z6178 u74 74),Z2241,Z2241⟩,⟨Z3157,(R (R Z6993 u34 34) u98 98),Z3157,Z3157⟩⟩,⟨⟨(R Z904 u17 17),Z4937,(R (R (R (R Z7759 u34 34) u98 98) u118 118) u119 119),(R Z904 u17 17)⟩,⟨(R u32 Z1535 32),Z5582,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),(R Z6384 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,(R Z7147 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z185,Z3652,Z7342,Z185⟩,⟨Z1149,Z5062,Z1149,Z1149⟩,⟨Z1900,Z5828,Z1900,Z1900⟩,⟨(R u50 Z2747 50),Z6572,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z472,Z3866,(R (R Z7512 u34 34) u98 98),Z472⟩,⟨Z1338,Z5230,Z1338,Z1338⟩,⟨(R Z2130 u97 97),Z6046,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3026,Z6822,Z3026,Z3026⟩⟩,⟨⟨Z695,Z4822,Z7657,Z695⟩,⟨(R u96 Z1456 96),Z5455,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R Z6228 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3224,(R Z7032 u119 119),Z3224,Z3224⟩⟩,⟨⟨(R u67 Z972 67),Z4955,(R Z7798 u118 118),(R u67 Z972 67)⟩,⟨(R u32 Z1577 32),Z5655,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),Z6420,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,(R Z7202 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z287,Z3703,Z7376,Z287⟩,⟨(R Z1196 u119 119),Z5104,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5861,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R Z2812 u51 51),(R Z6614 u119 119),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3884,(R Z7542 u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨Z1371,Z5261,Z1371,Z1371⟩,⟨(R (R Z2186 u74 74) u98 98),Z6092,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3052,Z6861,Z3052,Z3052⟩⟩,⟨⟨Z742,Z4878,(R (R Z7694 u34 34) u98 98),Z742⟩,⟨Z1490,Z5524,Z1490,Z1490⟩,⟨Z2319,Z6282,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7085 u34 34) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u116 Z1019 116),Z4978,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1624,Z5695,Z1624,Z1624⟩,⟨(R u48 Z2466 48),(R (R Z6456 u34 34) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3498,(R (R Z7233 u74 74) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3536,(R Z7277 u74 74),(R u1 Z43 1)⟩,⟨Z1077,Z5014,Z1077,Z1077⟩,⟨(R u96 Z1657 96),Z5740,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2515 113),(R Z6516 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u67 Z333 67),Z3810,(R (R Z7444 u34 34) u98 98),(R u67 Z333 67)⟩,⟨(R u96 Z1245 96),Z5146,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2028 u119 119),Z5970,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2959,(R Z6696 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z618,Z4763,(R (R Z7590 u34 34) u98 98),Z618⟩,⟨Z1402,Z5303,Z1402,Z1402⟩,⟨Z2226,Z6138,Z2226,Z2226⟩,⟨(R (R Z3131 u53 53) u57 57),Z6958,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4925,(R (R Z7740 u34 34) u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1517,Z5563,Z1517,Z1517⟩,⟨Z2348,Z6344,Z2348,Z2348⟩,⟨Z3339,(R Z7123 u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z155,Z3614,(R Z7316 u119 119),Z155⟩,⟨Z1124,Z5042,Z1124,Z1124⟩,⟨(R (R Z1844 u34 34) u52 52),Z5794,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 Z2674 116),(R (R (R Z6554 u34 34) u98 98) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z378,Z3852,Z7492,Z378⟩,⟨(R (R Z1306 u73 73) u81 81),Z5196,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),(R Z6016 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u114 114),Z6765,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4788,(R (R Z7643 u34 34) u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1425 32),Z5389,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),(R Z6186 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3175,(R (R Z6998 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4941,(R (R (R Z7763 u34 34) u98 98) u119 119),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1549 96),Z5586,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2388 112),Z6396,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,(R Z7165 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z247,Z3665,(R (R Z7354 u34 34) u98 98),Z247⟩,⟨Z1161,Z5067,Z1161,Z1161⟩,⟨(R (R Z1920 u69 69) u97 97),Z5833,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u50 Z2751 50),(R Z6584 u118 118),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z476,Z3870,Z7521,Z476⟩,⟨Z1351,Z5234,Z1351,Z1351⟩,⟨(R (R Z2135 u73 73) u97 97),Z6054,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3035,(R (R Z6839 u34 34) u98 98),Z3035,Z3035⟩⟩,⟨⟨(R Z718 u74 74),Z4840,Z7666,(R Z718 u74 74)⟩,⟨Z1471,Z5476,Z1471,Z1471⟩,⟨(R u112 Z2287 112),Z6246,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,(R Z7039 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R Z984 u81 81),Z4960,(R Z7810 u118 118),(R Z984 u81 81)⟩,⟨(R u32 Z1581 32),Z5661,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z6434 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3446,(R Z7213 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3710,(R Z7392 u119 119),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1200 u119 119),Z5111,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1987,Z5867,Z1987,Z1987⟩,⟨(R Z2866 u52 52),Z6626,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z548,Z4734,Z7550,Z548⟩,⟨Z1377,Z5265,Z1377,Z1377⟩,⟨Z2191,Z6100,Z2191,Z2191⟩,⟨(R Z3078 u52 52),Z6890,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z749,Z4900,Z7698,Z749⟩,⟨Z1500,Z5534,Z1500,Z1500⟩,⟨Z2328,Z6290,Z2328,Z2328⟩,⟨Z3317,(R Z7091 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z1027,Z4985,Z1027,Z1027⟩,⟨(R u32 Z1635 32),Z5703,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2473 112),Z6467,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3505,(R (R (R Z7238 u34 34) u74 74) u98 98),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3559,(R (R Z7288 u74 74) u119 119),(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R Z1093 u69 69) u81 81),Z5018,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5744,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6528,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R u67 Z344 67),Z3822,(R (R (R Z7449 u34 34) u98 98) u119 119),(R u67 Z344 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5164,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2038 48),Z5986,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u50 Z2963 50),Z6708,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z634,Z4771,(R (R Z7595 u34 34) u98 98),Z634⟩,⟨Z1407,Z5309,Z1407,Z1407⟩,⟨Z2230,(R Z6152 u118 118),Z2230,Z2230⟩,⟨Z3146,Z6975,Z3146,Z3146⟩⟩,⟨⟨Z895,Z4929,(R (R Z7745 u34 34) u98 98),Z895⟩,⟨(R u32 Z1521 32),Z5573,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),Z6356,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3357,(R (R Z7129 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z160,Z3618,Z7324,Z160⟩,⟨Z1133,Z5053,Z1133,Z1133⟩,⟨(R Z1866 u98 98),Z5813,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z6560 u34 34) u98 98),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z383,Z3857,Z7499,Z383⟩,⟨Z1316,Z5211,Z1316,Z1316⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z2999,(R (R Z6783 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z677,Z4802,(R (R (R Z7648 u34 34) u98 98) u119 119),Z677⟩,⟨(R u32 Z1432 32),Z5417,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z6196 u34 34) u74 74) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3184,(R Z7011 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4945,(R (R Z7767 u34 34) u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1559 96),Z5605,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),Z6406,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,(R (R (R Z7178 u34 34) u74 74) u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z262,Z3671,(R (R Z7359 u34 34) u98 98),Z262⟩,⟨Z1168,Z5071,Z1168,Z1168⟩,⟨Z1934,Z5849,Z1934,Z1934⟩,⟨(R Z2758 u53 53),Z6594,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R Z481 u9 9),Z3875,(R (R (R Z7526 u34 34) u98 98) u118 118),(R Z481 u9 9)⟩,⟨(R Z1357 u74 74),Z5242,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2146,(R (R Z6062 u34 34) u98 98),Z2146,Z2146⟩,⟨Z3043,(R (R (R Z6844 u34 34) u98 98) u119 119),Z3043,Z3043⟩⟩,⟨⟨Z724,Z4853,(R Z7684 u119 119),Z724⟩,⟨Z1481,Z5499,Z1481,Z1481⟩,⟨Z2308,(R (R Z6254 u34 34) u98 98),Z2308,Z2308⟩,⟨Z3260,Z7054,Z3260,Z3260⟩⟩,⟨⟨Z992,Z4969,(R Z7827 u119 119),Z992⟩,⟨(R u96 Z1601 96),Z5681,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),Z6444,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3454,(R (R (R Z7217 u34 34) u74 74) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3738,(R (R Z7401 u34 34) u98 98),(R Z299 u66 66)⟩,⟨(R u32 Z1216 32),Z5127,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,(R Z5887 u74 74),Z1993,Z1993⟩,⟨(R u113 Z2927 113),Z6644,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u67 Z558 67),Z4742,(R Z7563 u119 119),(R u67 Z558 67)⟩,⟨Z1383,Z5271,Z1383,Z1383⟩,⟨Z2202,Z6110,Z2202,Z2202⟩,⟨(R u116 Z3087 116),(R Z6903 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z766,Z4907,(R Z7708 u119 119),Z766⟩,⟨Z1505,Z5539,Z1505,Z1505⟩,⟨Z2333,Z6300,Z2333,Z2333⟩,⟨Z3321,(R (R Z7097 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u116 Z1031 116),Z4994,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u96 Z1645 96),Z5707,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),Z6484,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3512,(R (R (R Z7250 u34 34) u74 74) u98 98),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3566,(R Z7302 u118 118),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1100,Z5028,Z1100,Z1100⟩,⟨(R u67 Z1798 67),Z5749,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z6538 u34 34) u98 98),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z353,Z3826,(R Z7456 u118 118),Z353⟩,⟨Z1281,Z5184,Z1281,Z1281⟩,⟨(R u48 Z2048 48),Z5996,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2969 u57 57),(R (R Z6721 u34 34) u98 98),(R Z2969 u57 57),(R Z2969 u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4775,(R Z7608 u119 119),(R (R Z644 u5 5) u9 9)⟩,⟨Z1411,Z5353,Z1411,Z1411⟩,⟨Z2237,Z6164,Z2237,Z2237⟩,⟨Z3153,Z6983,Z3153,Z3153⟩⟩,⟨⟨(R u50 Z899 50),Z4933,(R (R (R Z7750 u34 34) u98 98) u119 119),(R u50 Z899 50)⟩,⟨(R u32 Z1531 32),Z5577,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),Z6368,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R (R Z7134 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3645,(R (R Z7333 u34 34) u98 98),(R Z164 u3 3)⟩,⟨(R Z1145 u118 118),Z5058,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5824,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2726 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z404,Z3861,Z7504,Z404⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6036 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R (R Z6808 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z689,Z4816,Z7652,Z689⟩,⟨(R u96 Z1446 96),Z5427,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),(R Z6206 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3210 u118 118),Z7021,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4949,(R (R Z7787 u118 118) u119 119),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1573 32),Z5631,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R (R Z6411 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3430,(R (R Z7184 u74 74) u119 119),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3680,(R Z7366 u119 119),(R Z268 u5 5)⟩,⟨Z1185,Z5083,Z1185,Z1185⟩,⟨Z1959,Z5856,Z1959,Z1959⟩,⟨Z2807,Z6602,Z2807,Z2807⟩⟩,⟨⟨Z518,Z3879,(R (R Z7530 u34 34) u98 98),Z518⟩,⟨Z1362,Z5257,Z1362,Z1362⟩,⟨(R Z2162 u34 34),Z6074,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3048,Z6848,Z3048,Z3048⟩⟩,⟨⟨Z738,Z4868,(R (R Z7689 u34 34) u98 98),Z738⟩,⟨Z1485,Z5508,Z1485,Z1485⟩,⟨Z2314,Z6268,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7072 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1014 u52 52),Z4973,(R Z7850 u119 119),(R Z1014 u52 52)⟩,⟨(R u96 Z1605 96),Z5685,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),Z6452,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,(R Z7224 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z310,Z3759,Z7409,Z310⟩,⟨(R u96 Z1229 96),Z5137,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2001,Z5954,Z2001,Z2001⟩,⟨(R u113 Z2934 113),(R (R Z6676 u118 118) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z588,Z4750,Z7569,Z588⟩,⟨Z1390,Z5286,Z1390,Z1390⟩,⟨Z2208,Z6120,Z2208,Z2208⟩,⟨Z3105,(R (R (R Z6907 u34 34) u74 74) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z774,Z4913,(R Z7726 u118 118),Z774⟩,⟨Z1509,Z5551,Z1509,Z1509⟩,⟨Z2338,Z6314,Z2338,Z2338⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩,⟨⟨Z1044,Z4999,Z1044,Z1044⟩,⟨(R u96 Z1649 96),Z5724,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R (R Z6494 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3522,(R (R (R Z7255 u34 34) u74 74) u98 98),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3530,(R Z7269 u74 74),(R u1 Z38 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5006,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1654 96),Z5731,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2487 112),Z6504,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3764,Z7431,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z5143,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,(R Z5964 u74 74),Z2025,Z2025⟩,⟨Z2946,(R Z6688 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R Z614 u74 74),Z4757,Z7580,(R Z614 u74 74)⟩,⟨Z1399,Z5291,Z1399,Z1399⟩,⟨Z2218,(R (R Z6132 u34 34) u98 98),Z2218,Z2218⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6936 u34 34) u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4922,(R (R (R Z7737 u34 34) u98 98) u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1514,Z5560,Z1514,Z1514⟩,⟨Z2343,(R Z6336 u119 119),Z2343,Z2343⟩,⟨Z3333,(R (R Z7118 u34 34) u98 98),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z152,Z3595,(R (R Z7310 u34 34) u98 98),Z152⟩,⟨Z1116,Z5034,Z1116,Z1116⟩,⟨Z1818,Z5788,Z1818,Z1818⟩,⟨(R u116 Z2671 116),(R (R (R Z6550 u34 34) u98 98) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z366,Z3831,(R Z7483 u119 119),Z366⟩,⟨(R Z1302 u81 81),Z5193,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2065 112),(R Z6010 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,(R (R (R Z6754 u34 34) u74 74) u98 98),Z2988,Z2988⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4781,(R (R Z7633 u34 34) u98 98),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1419 32),Z5376,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,(R Z6179 u74 74),Z2242,Z2242⟩,⟨Z3158,(R (R Z6994 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z920,Z4938,(R (R (R Z7760 u34 34) u98 98) u118 118),Z920⟩,⟨(R u96 Z1546 96),Z5583,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),(R Z6388 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,(R Z7153 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z186,Z3660,(R (R Z7343 u34 34) u98 98),Z186⟩,⟨Z1154,Z5064,Z1154,Z1154⟩,⟨Z1905,Z5829,Z1905,Z1905⟩,⟨Z2748,Z6574,Z2748,Z2748⟩⟩,⟨⟨Z473,Z3867,Z7514,Z473⟩,⟨Z1340,Z5231,Z1340,Z1340⟩,⟨(R (R Z2131 u73 73) u97 97),Z6048,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3028,(R Z6825 u119 119),Z3028,Z3028⟩⟩,⟨⟨Z697,Z4823,Z7660,Z697⟩,⟨(R u96 Z1457 96),Z5459,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6236,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3228,(R Z7033 u119 119),Z3228,Z3228⟩⟩,⟨⟨(R u67 Z979 67),Z4956,Z7802,(R u67 Z979 67)⟩,⟨(R u32 Z1578 32),Z5657,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),Z6424,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3439,(R Z7204 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z288,Z3704,(R (R Z7388 u118 118) u119 119),Z288⟩,⟨(R Z1197 u119 119),Z5106,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6616 u119 119),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3885,Z7544,(R (R Z534 u3 3) u9 9)⟩,⟨Z1374,Z5262,Z1374,Z1374⟩,⟨(R (R Z2187 u74 74) u98 98),Z6094,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3074 u52 52),(R (R Z6874 u118 118) u119 119),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z746,Z4880,(R (R Z7695 u34 34) u98 98),Z746⟩,⟨Z1497,Z5526,Z1497,Z1497⟩,⟨Z2320,Z6284,Z2320,Z2320⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7087,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u116 Z1022 116),Z4979,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u32 Z1628 32),Z5696,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2467 48),Z6458,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3500,(R (R Z7234 u74 74) u119 119),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3553,(R (R (R Z7283 u74 74) u118 118) u119 119),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1083,Z5015,Z1083,Z1083⟩,⟨(R u96 Z1658 96),Z5741,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6520 u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z335,Z3817,(R (R Z7445 u34 34) u98 98),Z335⟩,⟨(R u96 Z1247 96),Z5147,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2029 u119 119),Z5974,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u50 Z2960 50),(R Z6698 u119 119),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z621,Z4768,(R (R (R Z7592 u34 34) u98 98) u118 118),Z621⟩,⟨Z1403,Z5304,Z1403,Z1403⟩,⟨Z2227,Z6140,Z2227,Z2227⟩,⟨Z3133,(R (R Z6961 u34 34) u98 98),Z3133,Z3133⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4926,(R (R Z7741 u34 34) u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1518,Z5564,Z1518,Z1518⟩,⟨(R u48 Z2349 48),Z6346,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,(R Z7124 u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z157,Z3615,Z7318,Z157⟩,⟨Z1126,Z5044,Z1126,Z1126⟩,⟨(R u116 Z1850 116),Z5807,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R (R (R Z6556 u34 34) u98 98) u119 119),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z379,Z3854,Z7493,Z379⟩,⟨Z1307,Z5197,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z6020,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u114 114),Z6768,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4792,(R (R Z7644 u34 34) u98 98),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1426 32),Z5391,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R Z6188 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3176,(R (R Z6999 u34 34) u98 98),Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4942,(R (R (R Z7764 u34 34) u98 98) u119 119),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1556 96),Z5592,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2389 112),Z6398,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3412,(R Z7167 u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z258,Z3666,(R (R Z7355 u34 34) u98 98),Z258⟩,⟨Z1164,Z5068,Z1164,Z1164⟩,⟨(R (R Z1922 u69 69) u97 97),Z5834,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u50 Z2752 50),(R Z6586 u119 119),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z478,Z3871,(R (R Z7522 u34 34) u98 98),Z478⟩,⟨(R Z1354 u74 74),Z5235,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨Z3037,(R (R Z6840 u34 34) u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z720 u74 74),Z4843,(R Z7669 u119 119),(R Z720 u74 74)⟩,⟨Z1477,Z5480,Z1477,Z1477⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨Z3250,(R Z7041 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z989,Z4966,(R Z7813 u119 119),Z989⟩,⟨(R u32 Z1582 32),Z5671,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R Z6436 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3447,(R Z7214 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3716,(R Z7394 u119 119),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1209 32),Z5114,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1988,Z5870,Z1988,Z1988⟩,⟨(R (R Z2890 u118 118) u119 119),Z6628,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R u67 Z555 67),Z4735,Z7551,(R u67 Z555 67)⟩,⟨Z1378,Z5266,Z1378,Z1378⟩,⟨Z2193,(R Z6102 u74 74),Z2193,Z2193⟩,⟨(R u116 Z3080 116),(R (R Z6891 u34 34) u98 98),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z761,Z4903,(R Z7700 u118 118),Z761⟩,⟨Z1501,Z5536,Z1501,Z1501⟩,⟨Z2329,Z6292,Z2329,Z2329⟩,⟨Z3318,Z7092,Z3318,Z3318⟩⟩,⟨⟨(R u116 Z1028 116),Z4991,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u32 Z1642 32),Z5704,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),Z6468,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3506,(R Z7240 u74 74),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3560,(R Z7291 u74 74),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5019,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5745,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),Z6532,(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩⟩,⟨⟨(R u67 Z345 67),Z3823,(R (R Z7450 u34 34) u98 98),(R u67 Z345 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5171,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R (R Z5990 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u50 Z2964 50),Z6710,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4772,(R (R Z7596 u34 34) u98 98),(R (R Z639 u5 5) u9 9)⟩,⟨Z1408,Z5312,Z1408,Z1408⟩,⟨Z2231,(R Z6154 u119 119),Z2231,Z2231⟩,⟨Z3147,(R Z6977 u118 118),Z3147,Z3147⟩⟩,⟨⟨(R u50 Z896 50),Z4930,(R (R Z7746 u34 34) u98 98),(R u50 Z896 50)⟩,⟨(R u32 Z1522 32),Z5574,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),(R (R Z6362 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3372,(R (R Z7130 u34 34) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,Z3619,(R Z7328 u119 119),Z161⟩,⟨Z1138,Z5055,Z1138,Z1138⟩,⟨Z1871,Z5815,Z1871,Z1871⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z6561 u34 34) u98 98),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z391,Z3858,Z7500,Z391⟩,⟨Z1317,Z5213,Z1317,Z1317⟩,⟨Z2084,Z6032,Z2084,Z2084⟩,⟨Z3005,Z6793,Z3005,Z3005⟩⟩,⟨⟨Z678,Z4805,(R (R Z7649 u34 34) u98 98),Z678⟩,⟨(R u96 Z1440 96),Z5422,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R Z6198 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3206 u118 118),(R Z7012 u119 119),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4946,(R (R Z7768 u34 34) u98 98),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1560 96),Z5607,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),Z6408,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3425,(R Z7179 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z263,Z3672,(R (R Z7360 u34 34) u98 98),Z263⟩,⟨Z1172,Z5072,Z1172,Z1172⟩,⟨(R Z1946 u34 34),Z5852,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2795,Z6596,Z2795,Z2795⟩⟩,⟨⟨(R Z483 u9 9),Z3876,(R (R (R Z7527 u34 34) u98 98) u119 119),(R Z483 u9 9)⟩,⟨(R Z1358 u74 74),Z5252,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2158 u34 34),(R (R Z6064 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3044,(R (R Z6845 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨Z735,Z4854,Z7686,Z735⟩,⟨Z1482,Z5501,Z1482,Z1482⟩,⟨Z2310,Z6258,Z2310,Z2310⟩,⟨(R Z3261 u119 119),Z7057,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z995,Z4970,Z7831,Z995⟩,⟨(R u96 Z1602 96),Z5682,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),Z6446,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,(R Z7219 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z300,Z3741,Z7403,Z300⟩,⟨(R u32 Z1218 32),Z5129,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1996,(R Z5934 u118 118),Z1996,Z1996⟩,⟨(R u113 Z2928 113),Z6646,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z561 u73 73),Z4743,Z7565,(R Z561 u73 73)⟩,⟨Z1385,Z5272,Z1385,Z1385⟩,⟨Z2203,Z6112,Z2203,Z2203⟩,⟨(R u116 Z3092 116),(R Z6904 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z771,Z4910,(R Z7713 u118 118),Z771⟩,⟨Z1506,Z5540,Z1506,Z1506⟩,⟨Z2334,Z6304,Z2334,Z2334⟩,⟨Z3322,Z7098,Z3322,Z3322⟩⟩,⟨⟨(R u116 Z1034 116),Z4995,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u96 Z1646 96),Z5712,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),Z6488,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3515,(R (R (R (R Z7252 u34 34) u74 74) u98 98) u118 118),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3572,Z7304,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1101,Z5029,Z1101,Z1101⟩,⟨(R u67 Z1800 67),Z5751,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2615 113),(R (R Z6539 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,Z3827,(R Z7469 u118 118),Z354⟩,⟨Z1284,Z5185,Z1284,Z1284⟩,⟨(R u48 Z2050 48),Z5998,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2976,Z6729,Z2976,Z2976⟩⟩,⟨⟨Z647,Z4776,Z7610,Z647⟩,⟨Z1412,Z5357,Z1412,Z1412⟩,⟨Z2238,Z6166,Z2238,Z2238⟩,⟨Z3154,(R Z6987 u118 118),Z3154,Z3154⟩⟩,⟨⟨(R u50 Z901 50),Z4934,(R (R Z7751 u34 34) u98 98),(R u50 Z901 50)⟩,⟨(R u32 Z1532 32),Z5579,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),Z6371,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,(R (R Z7135 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3647,Z7335,(R u67 Z173 67)⟩,⟨(R Z1146 u118 118),Z5059,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5825,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2731 u118 118) u119 119),(R (R Z6566 u34 34) u98 98),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨Z405,Z3862,(R Z7508 u119 119),Z405⟩,⟨Z1333,Z5225,Z1333,Z1333⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6040,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6814 u119 119),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z692,Z4817,Z7653,Z692⟩,⟨(R u96 Z1450 96),Z5429,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R Z6208 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R (R Z7027 u118 118) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z967,Z4950,(R Z7792 u119 119),Z967⟩,⟨(R u32 Z1574 32),Z5648,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R (R Z6412 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R Z7185 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3697,Z7367,(R Z269 u5 5)⟩,⟨Z1186,Z5091,Z1186,Z1186⟩,⟨(R (R Z1971 u98 98) u118 118),Z5857,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6604,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z3880,Z7531,Z519⟩,⟨Z1363,Z5258,Z1363,Z1363⟩,⟨Z2165,Z6076,Z2165,Z2165⟩,⟨Z3049,Z6854,Z3049,Z3049⟩⟩,⟨⟨Z739,Z4870,(R (R Z7690 u34 34) u98 98),Z739⟩,⟨Z1486,Z5513,Z1486,Z1486⟩,⟨Z2315,(R Z6274 u118 118),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7082,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1015 u52 52),Z4974,(R Z7851 u119 119),(R Z1015 u52 52)⟩,⟨(R u96 Z1606 96),Z5692,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R (R Z6453 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3467,(R Z7226 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z320,Z3760,Z7410,Z320⟩,⟨(R u96 Z1232 96),Z5138,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,Z5956,Z2004,Z2004⟩,⟨(R u113 Z2936 113),(R Z6680 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z590,Z4751,Z7570,Z590⟩,⟨Z1394,Z5287,Z1394,Z1394⟩,⟨Z2209,Z6122,Z2209,Z2209⟩,⟨Z3108,(R Z6909 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z775,Z4914,(R Z7728 u119 119),Z775⟩,⟨Z1510,Z5553,Z1510,Z1510⟩,⟨Z2339,Z6316,Z2339,Z2339⟩,⟨Z3326,(R (R Z7108 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5000,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u96 Z1650 96),Z5726,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),(R (R Z6495 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3524,(R (R (R Z7256 u34 34) u74 74) u98 98),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39652 ok39652)
