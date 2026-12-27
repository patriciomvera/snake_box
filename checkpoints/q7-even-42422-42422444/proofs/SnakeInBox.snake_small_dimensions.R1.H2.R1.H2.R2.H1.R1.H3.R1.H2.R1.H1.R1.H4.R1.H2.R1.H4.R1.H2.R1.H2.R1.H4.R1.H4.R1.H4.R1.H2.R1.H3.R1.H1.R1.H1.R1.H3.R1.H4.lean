import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s23893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855148809891132719132) (lf 57349) (lf 57349)) (node (lf 828755251310133384) (lf 90169349013516) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465169) (lf 1108000964973756498) (lf 5436465169) (lf 5436465169)) (lf 16577880279)) (node (node (lf 9597722763) (lf 8855337962174994251806) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 1071934784022577166) (lf 29140480991253) (lf 29140480991253)) (lf 9076798002144061571270) (lf 3293443)) (node (node (lf 3422773267) (lf 747686058359308302) (lf 3422773267) (lf 3422773267)) (node (lf 12685107381) (lf 15972810778) (lf 12685107381) (lf 12685107381)) (lf 14967070879) (lf 3293515)) (node (node (lf 103914386137229) (lf 9224011622776840503304) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101532535098593320968) (lf 16509747250) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1135039063399416012) (lf 981891933633462330))) (node (node (node (lf 2483101701) (lf 6863008536317934354460) (lf 2483101701) (lf 2483101701)) (node (lf 15906218149) (lf 8781541968785162420236) (lf 15906218149) (lf 15906218149)) (lf 1728595) (lf 2056315)) (node (node (lf 86321394720907) (lf 9298086847040151207976) (lf 86321394720907) (lf 86321394720907)) (node (lf 9002857885867424645268) (lf 747678908983590932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16711884953) (lf 3457297)) (node (node (lf 117110136316053) (lf 1318938) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325087) (lf 111061680865316) (lf 12819325087) (lf 12819325087)) (lf 1777873) (lf 3408225)) (node (node (lf 270365) (lf 8781388844198808289288) (lf 270365) (lf 270365)) (node (lf 8634058123378647646346) (lf 137452242026566) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040943791) (lf 8043483056850111528976))) (node (node (node (lf 11208351879) (lf 8855337961075482624028) (lf 11208351879) (lf 11208351879)) (node (lf 16040468655) (lf 1062927584632979470) (lf 16040468655) (lf 16040468655)) (lf 64327135158293) (lf 114852675792889672658419804)) (node (node (lf 81605370723245044522893318) (lf 8043735281518988918842) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825541145) (lf 891794097059708948) (lf 3825541145) (lf 3825541145)) (lf 138003676356819) (lf 3522847)) (node (node (lf 963870386419859590) (lf 13557047370) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 1564861) (lf 945846088681275428) (lf 1564861) (lf 1564861)) (lf 16577847527) (lf 3211639)) (node (node (lf 11544101029) (lf 135249057988616) (lf 11544101029) (lf 11544101029)) (node (lf 1062970472097464460) (lf 16375513192) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132506990543024) (lf 8855391997673941401616))) (node (node (node (lf 92918464454791) (lf 7822230222052832739358) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702701) (lf 1125977980355887118) (lf 11879702701) (lf 11879702701)) (lf 48934106587207) (lf 16846282975)) (node (node (lf 82209907429036952849072140) (lf 88520216551438) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624059232283) (lf 11006148634) (lf 67624059232283) (lf 67624059232283)) (lf 14832853197) (lf 3408193)) (node (node (lf 50031738724379) (lf 1098993768604794962) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834057990151) (lf 130853024677926) (lf 47834057990151) (lf 47834057990151)) (lf 15906726091) (lf 3342715)) (node (node (lf 1384489) (lf 639588114645499916) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 945864780378947654) (lf 131405532717255) (lf 131405532717255)) (lf 139104933028021) (lf 8855364980474223640600)))) (node (node (node (node (lf 155655) (lf 7379454319987958022172) (lf 155655) (lf 155655)) (node (lf 11745468555) (lf 9224110704167666089996) (lf 11745468555) (lf 11745468555)) (node (lf 7583965201) (lf 1108015258624950376) (lf 7583965201) (lf 7583965201)) (lf 9150697582724241866934)) (node (node (lf 13624270987) (lf 9150566932148176764958) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 9932324884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 5973401625) (lf 3449251)) (node (node (lf 14161191059) (lf 88520216346638) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 135247849914394) (lf 12685058221) (lf 12685058221)) (lf 1827023) (lf 3162451)) (node (node (lf 990895282853224588) (lf 7748299118475156291592) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114362699792520) (lf 115455700910130) (lf 114362699792520) (lf 114362699792520)) (lf 1135039063399170220) (lf 981902379597906006))) (node (node (node (lf 1105927) (lf 7527109337371195686940) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1107962482066784268) (lf 97318390243469) (lf 97318390243469)) (lf 1522266157846519826) (lf 1702428837122097210)) (node (node (lf 774704907479523466) (lf 9298239969427482083368) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633258023) (lf 81370840186900) (lf 65424633258023) (lf 65424633258023)) (lf 67626206978075) (lf 3277077)) (node (node (lf 954862087519248530) (lf 10805379098) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564855) (lf 130852890460196) (lf 1564855) (lf 1564855)) (lf 1925351) (lf 3514795)) (node (node (lf 1319069) (lf 8781397851398063046664) (lf 1319069) (lf 1319069)) (node (lf 12249124504285802504266) (lf 130855440597066) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16040714415) (lf 7379454313390888255504))) (node (node (node (lf 13356032135) (lf 8855392004271011168284) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 738668411193950222) (lf 16040452263) (lf 16040452263)) (lf 134705007206611) (lf 139105067245805)) (node (node (lf 113811198713999) (lf 7822347338732888768584) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 9002920916466635718676) (lf 12416639145) (lf 12416639145)) (lf 1126021967399051474) (lf 3260711)) (node (node (lf 10330573028833030774792) (lf 15839010924) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548473) (lf 1062939679261524004) (lf 1548473) (lf 1548473)) (lf 16577781927) (lf 3342711)) (node (node (lf 30239724216359) (lf 9076689871766028861448) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523106831) (lf 134156257230956) (lf 44535523106831) (lf 44535523106831)) (lf 16846348531) (lf 7822122132363240767512))) (node (node (node (lf 756688309946753158) (lf 7527109338470707314718) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879686313) (lf 9530310670) (lf 11879686313) (lf 11879686313)) (lf 12618104422856315822150) (lf 137454927200446)) (node (node (lf 97316511015053) (lf 725160912994074632) (lf 97316511015053) (lf 97316511015053)) (node (lf 16845873339) (lf 91262820859930) (lf 16845873339) (lf 16845873339)) (lf 16980353237) (lf 3522881)) (node (node (lf 50031738707987) (lf 5460866824533992112136) (lf 50031738707987) (lf 50031738707987)) (node (lf 1468220762355195910) (lf 7453376409769309945894) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1958123) (lf 3473789)) (node (node (lf 57727112241161) (lf 7453124193896525578252) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 1098987168515031110) (lf 131405532717199) (lf 131405532717199)) (lf 1117027414004367540) (lf 8855401009271242670104)))) (node (node (node (node (lf 1204359) (lf 8043537106642709839900) (lf 1204359) (lf 1204359)) (node (lf 128655344107658) (lf 111060070252556) (lf 128655344107658) (lf 128655344107658)) (node (lf 14027448465) (lf 9003083094431732973676) (lf 14027448465) (lf 14027448465)) (lf 113643749955258445145505848)) (node (node (lf 42332338626571) (lf 8043618178033072422952) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915996881045) (lf 738671706104954900) (lf 103915996881045) (lf 103915996881045)) (lf 14564384969) (lf 3178761)) (node (node (lf 29139004497941) (lf 10805739540) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091053) (lf 747687705076613156) (lf 16980091053) (lf 16980091053)) (lf 106390194915959185433296928) (lf 3293523)) (node (node (lf 52231030431771) (lf 738665108095582216) (lf 52231030431771) (lf 52231030431771)) (node (lf 1663051) (lf 134148204068914) (lf 1663051) (lf 1663051)) (lf 201218144985134) (lf 7895891089861657165840))) (node (node (node (lf 2617368583) (lf 8043618171436002656284) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 6051198666989325418510) (lf 130304812884133) (lf 130304812884133)) (lf 8929206034056162730178) (lf 16980598971)) (node (node (lf 1171471) (lf 8043618181331607306286) (lf 1171471) (lf 1171471)) (node (lf 12819292327) (lf 111060607123476) (lf 12819292327) (lf 12819292327)) (lf 67626072694859) (lf 3522841)) (node (node (lf 14429905049) (lf 11141390374) (lf 14429905049) (lf 14429905049)) (node (lf 516157) (lf 7748524313849688014884) (lf 516157) (lf 516157)) (lf 1990851) (lf 3260783)) (node (node (lf 29139809902597) (lf 1071931485487251464) (lf 29139809902597) (lf 29139809902597)) (node (lf 130306960629963) (lf 14093713490) (lf 130306960629963) (lf 130306960629963)) (lf 111225898279995991998988336) (lf 7379481334988652527632))) (node (node (node (lf 40134925950981) (lf 9298140883638609985564) (lf 40134925950981) (lf 40134925950981)) (node (lf 105015105872015) (lf 91268994875406) (lf 105015105872015) (lf 105015105872015)) (lf 134705007206549) (lf 139104127525053)) (node (node (lf 6420178585566483398790) (lf 9298113886230101524552) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622745) (lf 9002956945263654748180) (lf 12416622745) (lf 12416622745)) (lf 6241869909) (lf 3457321)) (node (node (lf 14563877013) (lf 16375881844) (lf 14563877013) (lf 14563877013)) (node (lf 1515681) (lf 9224471005331995918372) (lf 1515681) (lf 1515681)) (lf 7584161865) (lf 3449251)) (node (node (lf 1324087980348203014) (lf 9076707886164538376200) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 61029271330891) (lf 135255903092846) (lf 61029271330891) (lf 61029271330891)) (lf 68727597867061) (lf 7379454317788934766616))) (node (node (node (lf 900812294652559497) (lf 8043618172535514284062) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686377) (lf 135249460641806) (lf 16174686377) (lf 16174686377)) (lf 14564384967) (lf 1056881)) (node (node (lf 7674566190327676371080) (lf 1098966828892192776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124077) (lf 409626) (lf 4094124077) (lf 4094124077)) (lf 6376087639) (lf 3227975)) (node (node (lf 85232590957989897410068490) (lf 8707493781512778776584) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127007486173319) (lf 1098969576328986662) (lf 127007486173319) (lf 127007486173319)) (lf 1941613) (lf 878288799225069596)) (node (node (lf 101716168335525) (lf 6124985642184786214924) (lf 101716168335525) (lf 101716168335525)) (node (lf 8191291231262545068174) (lf 1071967769371410506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 205616728432694) (lf 6420178592157042720796)))) (node (node (node (node (lf 1597587) (lf 9297933718055750565916) (lf 1597587) (lf 1597587)) (node (lf 11879686285) (lf 130851279847436) (lf 11879686285) (lf 11879686285)) (lf 16174948553) (lf 136905775325369)) (node (node (lf 42333143965709) (lf 8855337967672552390696) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925860) (lf 738671709728833556) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16711885013) (lf 3244303)) (node (node (lf 46732801122309) (lf 88520618999828) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228309023) (lf 1098968476816916516) (lf 4228309023) (lf 4228309023)) (lf 1826977) (lf 3359063)) (node (node (lf 14966579343) (lf 1062924286098096136) (lf 14966579343) (lf 14966579343)) (node (lf 120410416455883) (lf 129755660517446) (lf 120410416455883) (lf 120410416455883)) (lf 16175194319) (lf 6641530507245635469328))) (node (node (node (lf 1122439) (lf 7527172387765978988572) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 738668406630465550) (lf 1433647) (lf 1433647)) (lf 8929206034056095482002) (lf 9298289549712696230074)) (node (node (lf 43433863667727) (lf 9298239972726016966702) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107989974287311014) (lf 130851816718356) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 121510733439179) (lf 3326235)) (node (node (lf 819742003801768070) (lf 10805379122) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 466993) (lf 8781559996377811468324) (lf 466993) (lf 466993)) (lf 860197) (lf 3457393)) (node (node (lf 3557072901) (lf 9127657480) (lf 3557072901) (lf 3557072901)) (node (lf 1062970472298815690) (lf 135254024044626) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 132507124990160) (lf 7600959357463881646096))) (node (node (node (lf 40134926082057) (lf 6862963501421172195358) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715618958) (lf 9529868302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098997070630109332) (lf 1139544861982818492)) (node (node (lf 7600842271574581174406) (lf 9298239990318203011150) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622809) (lf 1107966880113295380) (lf 16711622809) (lf 16711622809)) (lf 8389369941) (lf 3309875)) (node (node (lf 119309428007049) (lf 1126008769299300422) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663171) (lf 111061815083046) (lf 1663171) (lf 1663171)) (lf 62129453998121) (lf 3219847)) (node (node (lf 819750800968704134) (lf 1107960283043528712) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912858300615) (lf 137455463252086) (lf 114912858300615) (lf 114912858300615)) (lf 7852433461) (lf 7896107267041817853976))) (node (node (node (lf 5033271307) (lf 7600959365160463040542) (lf 5033271307) (lf 5033271307)) (node (lf 1378133375302656018) (lf 909805197034340366) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 14430134471) (lf 3227907)) (node (node (lf 1204243) (lf 909815644810723340) (lf 1204243) (lf 1204243)) (node (lf 8389107765) (lf 13556596762) (lf 8389107765) (lf 8389107765)) (lf 6375989279) (lf 3457353)) (node (node (lf 51129237069845) (lf 7748272096877392019464) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486466157489704943750) (lf 852018) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389500973) (lf 981891931754414110)) (node (node (lf 97318121808009) (lf 747674506507796492) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092016033906830) (lf 9076897073632771997770) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130775) (lf 7600770212876601507868))))) (node (node (node (node (node (lf 90117) (lf 9150296715071022415900) (lf 90117) (lf 90117)) (node (lf 828759099802173576) (lf 7453223273088327909388) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436448841) (lf 9003083080138081812562) (lf 5436448841) (lf 5436448841)) (lf 16577781975)) (node (node (lf 1155211) (lf 8043708244528061857822) (lf 1155211) (lf 1155211)) (node (lf 64324987412517) (lf 1098956382189453326) (lf 64324987412517) (lf 64324987412517)) (lf 1777753) (lf 3318163)) (node (node (lf 5570256915) (lf 10805690382) (lf 5570256915) (lf 5570256915)) (node (lf 12685107373) (lf 16375513114) (lf 12685107373) (lf 12685107373)) (lf 14967038159) (lf 3342667)) (node (node (lf 846764701413179532) (lf 6051198663690790535176) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 114912455614601) (lf 16778215474) (lf 114912455614601) (lf 114912455614601)) (lf 1135039063399415980) (lf 927851487487967304))) (node (node (node (lf 1409392645) (lf 8855256896282189807644) (lf 1409392645) (lf 1409392645)) (node (lf 12684992653) (lf 909804097522712588) (lf 12684992653) (lf 12684992653)) (lf 50033618231379) (lf 68727731871803)) (node (node (lf 95118293049483) (lf 9298113868637915480104) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 9932521492) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3490065)) (node (node (lf 810733705035423890) (lf 108862456250394) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564859) (lf 115459727441956) (lf 1564859) (lf 1564859)) (lf 1777825) (lf 3440993)) (node (node (lf 270361) (lf 9224110701968642834440) (lf 270361) (lf 270361)) (node (lf 8634058124478159274122) (lf 115462277578826) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040911055) (lf 6862900443329807499280))) (node (node (node (lf 13355835527) (lf 9298059818845317169180) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 1098956382188814350) (lf 131403519221927) (lf 131403519221927)) (lf 12544308438262711230484) (lf 114852675792889672658288700)) (node (node (lf 87420906365067) (lf 8855419042361449857082) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639529) (lf 8781541973183208931348) (lf 8120639529) (lf 8120639529)) (lf 138003676356811) (lf 3309861)) (node (node (lf 963870386419810438) (lf 14094180434) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1564857) (lf 8707809048879858073636) (lf 1564857) (lf 1564857)) (lf 16040911047) (lf 3252619)) (node (node (lf 12080971941) (lf 137448081276936) (lf 12080971941) (lf 12080971941)) (node (lf 1062970472298815628) (lf 16509747304) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 16577896691) (lf 9298239956233342550032))) (node (node (node (lf 110512261111943) (lf 8043591150937750011934) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702697) (lf 108861181181966) (lf 11879702697) (lf 11879702697)) (lf 52232641470535) (lf 16846282943)) (node (node (lf 82209907429036952849072136) (lf 88520619204628) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638576115739) (lf 909817289648668698) (lf 34638576115739) (lf 34638576115739)) (lf 16980353243) (lf 3440961)) (node (node (lf 50029859659795) (lf 134151224066152) (lf 50029859659795) (lf 50029859659795)) (node (lf 1468220762757857351) (lf 134151559610406) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1941739) (lf 3391869)) (node (node (lf 22542605918217) (lf 6051171644292049518604) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 9002956972751445442630) (lf 113813078204559) (lf 113813078204559)) (lf 139104664330421) (lf 7896161310237346398232)))) (node (node (node (node (lf 155659) (lf 7600815248872875294748) (lf 155659) (lf 155659)) (node (lf 102266259734666) (lf 91268860657676) (lf 102266259734666) (lf 102266259734666)) (node (lf 14027448525) (lf 1099009158747635816) (lf 14027448525) (lf 14027448525)) (lf 2039929)) (node (node (lf 1663115) (lf 9298140884738121613342) (lf 1663115) (lf 1663115)) (node (lf 101716973625493) (lf 891794094777647124) (lf 101716973625493) (lf 101716973625493)) (lf 5973385241) (lf 3482023)) (node (node (lf 1728659) (lf 1071945231530573838) (lf 1728659) (lf 1728659)) (node (lf 12685058205) (lf 1099008059235991578) (lf 12685058205) (lf 12685058205)) (lf 14966972575) (lf 3195219)) (node (node (lf 1302559) (lf 666607518621007880) (lf 1302559) (lf 1302559)) (node (lf 118760746303624) (lf 1062964968028782642) (lf 118760746303624) (lf 118760746303624)) (lf 1957999) (lf 5756068777307456864272))) (node (node (node (lf 1006706695) (lf 7600896313666168111132) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 9076861010750892507148) (lf 130304007577765) (lf 130304007577765)) (lf 120410953392339) (lf 207815952777274)) (node (node (lf 918820095555379338) (lf 7822230229749414133804) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639143) (lf 1071938082557018132) (lf 12416639143) (lf 12416639143)) (lf 52232909905947) (lf 3424537)) (node (node (lf 954862087519273109) (lf 134151224066074) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819226783) (lf 134151425392676) (lf 12819226783) (lf 12819226783)) (lf 1990887) (lf 3539297)) (node (node (lf 1319065) (lf 9127215112) (lf 1319065) (lf 1319065)) (node (lf 100344827939109294114947084) (lf 134153975529546) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8855513644349823500462) (lf 7600815242275805528080))) (node (node (node (lf 1122313) (lf 8855401011470265925660) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 8707601871202370748430) (lf 12819226767) (lf 12819226767)) (lf 121510330785941) (lf 139105067245789)) (node (node (lf 113810124955787) (lf 7896134315027861192776) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639129) (lf 9076707892761608142868) (lf 12416639129) (lf 12416639129)) (lf 1126021967399051466) (lf 3309863)) (node (node (lf 84628054252200188107194376) (lf 15838748780) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548465) (lf 1071946878650482724) (lf 1548465) (lf 1548465)) (lf 15503777959) (lf 3375481)) (node (node (lf 10846928735012546469894) (lf 909801898499457032) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 52232104534087) (lf 135255768875116) (lf 52232104534087) (lf 52232104534087)) (lf 16577880275) (lf 8043483061248158040088))) (node (node (node (lf 900803498022609030) (lf 7600896314765679738910) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879686289) (lf 129751902421006) (lf 11879686289) (lf 11879686289)) (lf 135804250415315) (lf 135255903944894)) (node (node (lf 97316511015049) (lf 88519813054472) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845889723) (lf 11140382746) (lf 16845889723) (lf 16845889723)) (lf 14832803997) (lf 3547567)) (node (node (lf 50031738707979) (lf 6051162634893771505672) (lf 50031738707979) (lf 50031738707979)) (node (lf 1468220762757849094) (lf 8781541983078813581350) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16846250187) (lf 3506557)) (node (node (lf 57727112224777) (lf 639588119879991308) (lf 57727112224777) (lf 57727112224777)) (node (lf 131406606491847) (lf 1107994367903989830) (lf 131406606491847) (lf 131406606491847)) (lf 1135041812513849524) (lf 9298239960631389061144)))) (node (node (node (node (lf 1597575) (lf 9297915703657241051164) (lf 1597575) (lf 1597575)) (node (lf 128655344124042) (lf 115458116829196) (lf 128655344124042) (lf 128655344124042)) (node (lf 14027432137) (lf 9224471044914414518380) (lf 14027432137) (lf 14027432137)) (lf 113643749955257345633878072)) (node (node (lf 42333143932939) (lf 7600959370658021179432) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702859460773) (lf 90169885884436) (lf 134702859460773) (lf 134702859460773)) (lf 16711885015) (lf 3211529)) (node (node (lf 46731190542357) (lf 9933168660) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 8781397866791225835556) (lf 4228341815) (lf 4228341815)) (lf 1827037) (lf 3342675)) (node (node (lf 86441664369572614550798350) (lf 747672307484540936) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1486230763086635018) (lf 111063962566726) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1648379043718479918) (lf 9297843639466133225488))) (node (node (node (lf 4764852231) (lf 8855274910680699322396) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 666610813532012558) (lf 130303739076749) (lf 130303739076749)) (lf 8043744303020015894674) (lf 139105067032763)) (node (node (lf 25840603766799) (lf 7600959373956556062766) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505322663) (lf 115458653700116) (lf 135802505322663) (lf 135802505322663)) (lf 50033349713947) (lf 3244315)) (node (node (lf 12282224787) (lf 1098969579348983846) (lf 12282224787) (lf 12282224787)) (node (lf 516153) (lf 7748542328248197529636) (lf 516153) (lf 516153)) (lf 133056612319426) (lf 3285391)) (node (node (lf 3557105701) (lf 108860778528776) (lf 3557105701) (lf 3557105701)) (node (lf 121509793849485) (lf 129756465823826) (lf 121509793849485) (lf 121509793849485)) (lf 111225898279995991730552880) (lf 7822230214356251344912))) (node (node (node (lf 22541666230281) (lf 9298239962830412316700) (lf 22541666230281) (lf 22541666230281)) (node (lf 131404458746023) (lf 7305658328797149446158) (lf 131404458746023) (lf 131404458746023)) (lf 1098999269854716114) (lf 1139548161054703804)) (node (node (lf 7600770206283894702214) (lf 9298239987019668127816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622837) (lf 1062930883168501780) (lf 16711622837) (lf 16711622837)) (lf 8389369947) (lf 3195187)) (node (node (lf 12416393353) (lf 16375619700) (lf 12416393353) (lf 12416393353)) (node (lf 1450145) (lf 11140481062) (lf 1450145) (lf 1450145)) (lf 7047028777) (lf 3506553)) (node (node (lf 100617059377319) (lf 945830695518486536) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556239) (lf 137454926381166) (lf 61028197556239) (lf 61028197556239)) (lf 66528305913909) (lf 8043618169236979400728))) (node (node (node (lf 1138699) (lf 8855274911780210950174) (lf 1138699) (lf 1138699)) (node (lf 16174686353) (lf 137448483930126) (lf 16174686353) (lf 16174686353)) (lf 135804653068499) (lf 3162371)) (node (node (lf 7674638256168252850316) (lf 725157614727577612) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124061) (lf 108856349179930) (lf 4094124061) (lf 4094124061)) (lf 6376087631) (lf 3260743)) (node (node (lf 1286173) (lf 639585917232857096) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 13288128562) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389533805) (lf 878304192388087836)) (node (node (lf 92919941079177) (lf 81373255860236) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781587041621250719886) (lf 1098989367538286666) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1684412239320891446) (lf 6641539521041959993372)))) (node (node (node (node (lf 106662426919046) (lf 6862972507520915324956) (lf 106662426919046) (lf 106662426919046)) (node (lf 15906250925) (lf 134149814779916) (lf 15906250925) (lf 15906250925)) (lf 14027399313) (lf 1121531563521802424)) (node (node (lf 81000833945388945089052676) (lf 9150485872852442087464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098981675520925844) (lf 8781388850795878055956) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 14564368537) (lf 3293455)) (node (node (lf 83418980840614172431630340) (lf 1098966829697499156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243487) (lf 1107975676205875236) (lf 4228243487) (lf 4228243487)) (lf 1810649) (lf 3424599)) (node (node (lf 999903581619609742) (lf 90169080578056) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 120410416439435) (lf 130855172161606) (lf 120410416439435) (lf 120410416439435)) (lf 16175194287) (lf 6715317483540607893520))) (node (node (node (lf 11208302727) (lf 7600959364060951412764) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 78068681228302) (lf 61026049777679) (lf 61026049777679)) (lf 1744981) (lf 2072701)) (node (node (lf 81604190059559036492267526) (lf 8043618184630142189620) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3825655833) (lf 134150351650836) (lf 3825655833) (lf 3825655833)) (lf 138003542139091) (lf 3473693)) (node (node (lf 963857191877623942) (lf 13288874054) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 1056825) (lf 9002920925262728740900) (lf 1056825) (lf 1056825)) (lf 958573) (lf 3482023)) (node (node (lf 10773132750418941878276) (lf 129751499767816) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 990906280989769868) (lf 137453047332946) (lf 990906280989769868) (lf 990906280989769868)) (lf 132507124990128) (lf 7822320286348798918672))) (node (node (node (lf 79790579942186610048679940) (lf 8043555122140730982430) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670225) (lf 945833992576712718) (lf 3288670225) (lf 3288670225)) (lf 1098999269653364884) (lf 16846348527)) (node (node (lf 7600842271574514024582) (lf 8855401042256591503444) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 9003083046053221351444) (lf 1531963) (lf 1531963)) (lf 6241820701) (lf 3326259)) (node (node (lf 7969822190145161560200) (lf 945866983227408458) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1728707) (lf 115459861659686) (lf 1728707) (lf 1728707)) (lf 66527500509225) (lf 3244411)) (node (node (lf 1035923583082487942) (lf 9076861008551869251592) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 909835983359918150) (lf 114912858300559) (lf 114912858300559)) (lf 139104664576213) (lf 8855337958876459368472))) (node (node (node (lf 1812062219) (lf 7822320294045380313118) (lf 1812062219) (lf 1812062219)) (node (lf 1378133375436873746) (lf 945833994053369870) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 16577650899) (lf 3252619)) (node (node (lf 1812111379) (lf 945844441829752844) (lf 1812111379) (lf 1812111379)) (node (lf 4094009373) (lf 14093533210) (lf 4094009373) (lf 4094009373)) (lf 14967070935) (lf 3195211)) (node (node (lf 33537051025421) (lf 8707502788712033533960) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646665) (lf 15838576690) (lf 1646665) (lf 1646665)) (lf 139104396091597) (lf 981891932693938220)) (node (node (lf 101716168319113) (lf 9395453964) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465229) (lf 1062964968028962898) (lf 5436465229) (lf 5436465229)) (lf 16712130743) (lf 7822131141761518780444))))) (node (node (node (node (node (lf 155653) (lf 9297870667660967264284) (lf 155653) (lf 155653)) (node (lf 828759099802157192) (lf 7748371178268217606156) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436448785) (lf 1071986461069115496) (lf 5436448785) (lf 5436448785)) (lf 16577781943)) (node (node (lf 13624254603) (lf 8043744273325080887326) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 1107963581578412046) (lf 64324987412501) (lf 64324987412501)) (lf 5973401685) (lf 3326211)) (node (node (lf 5570453523) (lf 891801246435426318) (lf 5570453523) (lf 5570453523)) (node (lf 12685107357) (lf 16509747226) (lf 12685107357) (lf 12685107357)) (lf 1827031) (lf 3391821)) (node (node (lf 990879889489035404) (lf 6124985639985762959368) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 119310502125705) (lf 108858631045170) (lf 119310502125705) (lf 119310502125705)) (lf 1080994218401956012) (lf 981896882039767116))) (node (node (node (lf 2483134469) (lf 9150404801462079504412) (lf 2483134469) (lf 2483134469)) (node (lf 15906349229) (lf 8781559983183671934988) (lf 15906349229) (lf 15906349229)) (lf 1522263958689046546) (lf 207816020156506)) (node (node (lf 112711552868493) (lf 8855401018067335692328) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772796967) (lf 891794094777843732) (lf 31339772796967) (lf 31339772796967)) (lf 51133398278171) (lf 3522833)) (node (node (lf 954848893111279762) (lf 111061479538714) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819292335) (lf 11006705700) (lf 12819292335) (lf 12819292335)) (lf 1712289) (lf 3473761)) (node (node (lf 270353) (lf 747672308289945608) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 13556842570) (lf 1679437) (lf 1679437)) (lf 16040911023) (lf 7379409277394614468624))) (node (node (node (lf 1368199) (lf 8855364982673246896156) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 90169483231246) (lf 12819226791) (lf 12819226791)) (lf 134704738771155) (lf 114852675792889672121417788)) (node (node (lf 113809185431687) (lf 9150566947541339553850) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639513) (lf 909808495569223700) (lf 8120639513) (lf 8120639513)) (lf 138003407855819) (lf 3211559)) (node (node (lf 1253401) (lf 1319016) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 9076743930354720194596) (lf 1564849) (lf 1564849)) (lf 16040911015) (lf 3277175)) (node (node (lf 12081004709) (lf 891787499989942280) (lf 12081004709) (lf 12081004709)) (node (lf 1695823) (lf 16778215528) (lf 1695823) (lf 1695823)) (lf 16846332147) (lf 5829873772398985314328))) (node (node (node (lf 110511187435657) (lf 8043600158137004769310) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702673) (lf 111060204470286) (lf 11879702673) (lf 11879702673)) (lf 65426781003847) (lf 16846151871)) (node (node (lf 82209907429036952849055752) (lf 137449759055994) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624193450011) (lf 945846087204503578) (lf 67624193450011) (lf 67624193450011)) (lf 14832853149) (lf 3473729)) (node (node (lf 50029859659787) (lf 1126029660020228204) (lf 50029859659787) (lf 50029859659787)) (node (lf 12027664488512367419398) (lf 135251071254566) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16846282987) (lf 3416479)) (node (node (lf 57727112241189) (lf 639588116256112652) (lf 57727112241189) (lf 57727112241189)) (node (lf 131406606491851) (lf 1062958370959196230) (lf 131406606491851) (lf 131406606491851)) (lf 1135043461982863572) (lf 8855392002071987912728)))) (node (node (node (node (lf 1161938600137375748) (lf 7822176177757792567324) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128655344124076) (lf 9395650572) (lf 128655344124076) (lf 128655344124076)) (node (lf 14027448521) (lf 1108016358136594536) (lf 14027448521) (lf 14027448521)) (lf 66528440393833)) (node (node (lf 1155085) (lf 7379481348182792060968) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 945837291111399444) (lf 134702591025317) (lf 134702591025317)) (lf 8120901657) (lf 3514795)) (node (node (lf 1220629) (lf 1107974028549603342) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 91270471270436) (lf 16980091061) (lf 16980091061)) (lf 1826975) (lf 3227987)) (node (node (lf 34636696870927) (lf 8781316786604770230280) (lf 34636696870927) (lf 34636696870927)) (node (lf 972891882211819656) (lf 129749620686898) (lf 972891882211819656) (lf 972891882211819656)) (lf 62129856700463) (lf 7379382255796850196496))) (node (node (node (lf 2617319431) (lf 7822257242551085383708) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 9224434963340837355532) (lf 130304007577741) (lf 130304007577741)) (lf 133605361377491) (lf 16980599019)) (node (node (lf 918828891648401546) (lf 8043618180232095678508) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135802102669479) (lf 1107966880112853012) (lf 135802102669479) (lf 135802102669479)) (lf 52232909840411) (lf 3473689)) (node (node (lf 12282224793) (lf 11007172644) (lf 12282224793) (lf 12282224793)) (node (lf 1564847) (lf 135250937036836) (lf 1564847) (lf 1564847)) (lf 1892547) (lf 3211631)) (node (node (lf 1319057) (lf 909801896485994504) (lf 1319057) (lf 1319057)) (node (lf 130306155323595) (lf 135253487173706) (lf 130306155323595) (lf 130306155323595)) (lf 1974385) (lf 7895963147455695224848))) (node (node (node (lf 13745036271623) (lf 8855419025868775440412) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040583343) (lf 8781388847497343172622) (lf 16040583343) (lf 16040583343)) (lf 134704470319253) (lf 139105067245757)) (node (node (lf 113810124955783) (lf 8855365006862502707272) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622839) (lf 945837292588253204) (lf 16711622839) (lf 16711622839)) (lf 1126020867820241098) (lf 3326247)) (node (node (lf 10268876937) (lf 15973228654) (lf 10268876937) (lf 10268876937)) (node (lf 1548449) (lf 9003083054849314373668) (lf 1548449) (lf 1548449)) (lf 1108016365720617126) (lf 3408249)) (node (node (lf 1324083581899038726) (lf 8707773004689676255240) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 61028197556295) (lf 137454792163436) (lf 61028197556295) (lf 61028197556295)) (lf 16846315731) (lf 6862900447727854010392))) (node (node (node (lf 900812294115631238) (lf 7822257243650597011486) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16174686381) (lf 130851414065166) (lf 16174686381) (lf 16174686381)) (lf 14564384979) (lf 1056893)) (node (node (lf 97316510998665) (lf 10805641224) (lf 97316510998665) (lf 97316510998665)) (node (lf 137451705696443) (lf 945847186716147738) (lf 137451705696443) (lf 137451705696443)) (lf 16980353229) (lf 3162439)) (node (node (lf 85232590831888008332066826) (lf 6124949611188743929864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 118211393167559) (lf 8781559997477323096102) (lf 118211393167559) (lf 118211393167559)) (lf 2056427) (lf 3539325)) (node (node (lf 89464347826477860678565896) (lf 8707502790911056789516) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405532684431) (lf 945866979402203210) (lf 131405532684431) (lf 131405532684431)) (lf 2023543) (lf 6198817663272125448220)))) (node (node (node (node (lf 1204363) (lf 6862963500321660567580) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 9396092940) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 9224471046013926146158) (lf 16174948557) (lf 16174948557)) (lf 136905775554777)) (node (node (lf 15944059559941) (lf 7822320299542938452008) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702322458773) (lf 7453223277486374420500) (lf 134702322458773) (lf 134702322458773)) (lf 14564384921) (lf 3244301)) (node (node (lf 46732801155093) (lf 909815645347594260) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 11006263332) (lf 4228341807) (lf 4228341807)) (lf 1827033) (lf 3391829)) (node (node (lf 10551960982613844549646) (lf 9127018504) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1486237360156401674) (lf 115462009143366) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 201218077605934) (lf 5829873768000938803216))) (node (node (node (lf 4765048839) (lf 9150422815860589019164) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884109) (lf 81373390077966) (lf 130304812884109) (lf 130304812884109)) (lf 8929188018558074372242) (lf 16846315707)) (node (node (lf 43432789811215) (lf 7822320302841473335342) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577454263) (lf 9932963860) (lf 16577454263) (lf 16577454263)) (lf 67626072694811) (lf 3277083)) (node (node (lf 14429708435) (lf 1125991177113255974) (lf 14429708435) (lf 14429708435)) (node (lf 516145) (lf 909817291662245924) (lf 516145) (lf 516145)) (lf 893033) (lf 3309935)) (node (node (lf 2751766533) (lf 111059801817096) (lf 2751766533) (lf 2751766533)) (node (lf 130305886871693) (lf 130855977467986) (lf 130305886871693) (lf 130305886871693)) (lf 111225898279994892218925104) (lf 8043618164838932889616))) (node (node (node (lf 40133852274697) (lf 7379454321087469649950) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 7453232281387094294542) (lf 131403384938639) (lf 131403384938639)) (lf 990910679573217428) (lf 1139548161054572732)) (node (node (lf 7600842263877932630150) (lf 8855392031758801862734) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416524441) (lf 1071938082557460500) (lf 12416524441) (lf 12416524441)) (lf 6241869853) (lf 3227955)) (node (node (lf 14563877001) (lf 16510099574) (lf 14563877001) (lf 14563877001)) (node (lf 855787295642878112) (lf 945847186716246054) (lf 855787295642878112) (lf 855787295642878112)) (lf 66528037642313) (lf 3539321)) (node (node (lf 127005338443943) (lf 8707809033486695284744) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197523471) (lf 135256305746036) (lf 61028197523471) (lf 61028197523471)) (lf 8389566549) (lf 7600959361861928157208))) (node (node (node (lf 1006739467) (lf 9150422816960100646942) (lf 1006739467) (lf 1006739467)) (node (lf 32439284441139) (lf 891790798524825614) (lf 32439284441139) (lf 32439284441139)) (lf 14967038163) (lf 3195139)) (node (node (lf 7674638256168252850312) (lf 88520081489932) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 115454224252954) (lf 8389107771) (lf 8389107771)) (lf 6376087583) (lf 3293511)) (node (node (lf 15944730714125) (lf 78074452492296) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 13556596786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584194637) (lf 981891931620196380)) (node (node (lf 97318121824393) (lf 666609717644263436) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297806) (lf 1107996566927245386) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 205616661053494) (lf 6862900449926877265948)))) (node (node (node (node (lf 872488965) (lf 7822230220953321111580) (lf 872488965) (lf 872488965)) (node (lf 12684992677) (lf 135249326424076) (lf 12684992677) (lf 12684992677)) (lf 16174948497) (lf 136905708208312)) (node (node (lf 81000834017446539126980612) (lf 9298059825442386935848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098979476296204436) (lf 9224110708565712601108) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16711885001) (lf 3375377)) (node (node (lf 83418980840616371454885892) (lf 1107974028952256532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819325111) (lf 1125990074983792676) (lf 12819325111) (lf 12819325111)) (lf 1810641) (lf 3318163)) (node (node (lf 1318945) (lf 7453223270889304653832) (lf 1318945) (lf 1318945)) (node (lf 129207314768011) (lf 134153707094086) (lf 129207314768011) (lf 129207314768011)) (lf 132507191861423) (lf 6862891436130552741904))) (node (node (node (lf 13355786375) (lf 7822320292945868685340) (lf 13355786375) (lf 13355786375)) (node (lf 11879702695) (lf 9529671694) (lf 11879702695) (lf 11879702695)) (lf 64327403610195) (lf 68727732084845)) (node (node (lf 81605370651179753903570950) (lf 7822338320538517733428) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3825639449) (lf 135249863294996) (lf 3825639449) (lf 3825639449)) (lf 138003542139083) (lf 3490077)) (node (node (lf 963870386419859602) (lf 13556596769) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 1056817) (lf 9076707901557701165092) (lf 1056817) (lf 1056817)) (lf 892965) (lf 3506545)) (node (node (lf 99517413531813) (lf 130851011411976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062963875027697804) (lf 15838576744) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1085498367919390896) (lf 7896107262643771342864))) (node (node (node (lf 79791760533807327459983364) (lf 7379481342685233922078) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7583703081) (lf 78072305303566) (lf 7583703081) (lf 7583703081)) (lf 1098999269854716052) (lf 16846348511)) (node (node (lf 1187857) (lf 9298239993616737894484) (lf 1187857) (lf 1187857)) (node (lf 33539064487963) (lf 9076870022348193775636) (lf 33539064487963) (lf 33539064487963)) (lf 8389369885) (lf 3424565)) (node (node (lf 32437673631771) (lf 111061479784522) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630279) (lf 11140923430) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3277179)) (node (node (lf 1035927981128999046) (lf 9224434961141814099976) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405666967751) (lf 8781560015069509140550) (lf 131405666967751) (lf 131405666967751)) (lf 139104664576181) (lf 9298059816646293913624))) (node (node (node (lf 5033287691) (lf 7896107270340352737310) (lf 5033287691) (lf 5033287691)) (node (lf 1482805) (lf 8707809036785230168078) (lf 1482805) (lf 1482805)) (lf 135804653068487) (lf 3260675)) (node (node (lf 3422724115) (lf 725160913396727822) (lf 3422724115) (lf 3422724115)) (node (lf 8389107757) (lf 851994) (lf 8389107757) (lf 8389107757)) (lf 14967070927) (lf 3244363)) (node (node (lf 85835946946058649289785356) (lf 8781289765007005958152) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729796874311) (lf 15972810802) (lf 57729796874311) (lf 57729796874311)) (lf 132507057627309) (lf 927848737299611694)) (node (node (lf 828759099802173604) (lf 76972793479180) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465225) (lf 1071972167417921618) (lf 5436465225) (lf 5436465225)) (lf 136905775440087) (lf 7895918118056491204636))))) (node (node (node (node (node (lf 90119) (lf 6862945485923151052828) (lf 90119) (lf 90119)) (node (lf 12550791341) (lf 8781388846397831544844) (lf 12550791341) (lf 12550791341)) (node (lf 5436416017) (lf 1099008059235991656) (lf 5436416017) (lf 5436416017)) (lf 16577650871)) (node (node (lf 1171595) (lf 8855419026968287068190) (lf 1171595) (lf 1171595)) (node (lf 64324987297813) (lf 81367216111636) (lf 64324987297813) (lf 64324987297813)) (lf 5973401673) (lf 3350935)) (node (node (lf 1220755) (lf 945844441963970574) (lf 1220755) (lf 1220755)) (node (lf 16980091067) (lf 16778215450) (lf 16980091067) (lf 16980091067)) (lf 14967038111) (lf 3359055)) (node (node (lf 990895282853224596) (lf 81372987424776) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 118761216090310) (lf 111057654333490) (lf 118761216090310) (lf 118761216090310)) (lf 1135037413930401964) (lf 981897981551394894))) (node (node (node (lf 2483200005) (lf 7379535384781250838556) (lf 2483200005) (lf 2483200005)) (node (lf 15906218125) (lf 1071933684510949388) (lf 15906218125) (lf 15906218125)) (lf 1522266157712302098) (lf 207816020156474)) (node (node (lf 112711552966797) (lf 9298122875837170237480) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 945837291111596052) (lf 34638307680295) (lf 34638307680295)) (lf 51133398212635) (lf 3178773)) (node (node (lf 954862087250813074) (lf 115459526115354) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819292319) (lf 129753378816036) (lf 12819292319) (lf 12819292319)) (lf 999920078052524192) (lf 3490145)) (node (node (lf 1319071) (lf 91268592222216) (lf 1319071) (lf 1319071)) (node (lf 59928551710733) (lf 129755928952906) (lf 59928551710733) (lf 59928551710733)) (lf 131407143362735) (lf 8043492064049366286352))) (node (node (node (lf 1630343) (lf 8043735265026314502172) (lf 1630343) (lf 1630343)) (node (lf 11745419407) (lf 7453223274187839537166) (lf 11745419407) (lf 11745419407)) (lf 119311307530389) (lf 114852675792886373586534460)) (node (node (lf 113810124972175) (lf 9298140900131284402234) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639157) (lf 8781559987581718446100) (lf 12416639157) (lf 12416639157)) (lf 999920078253867210) (lf 3227943)) (node (node (lf 10330573028833030774804) (lf 15838576673) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1564833) (lf 9224317882944665042980) (lf 1564833) (lf 1564833)) (lf 16577781959) (lf 3309943)) (node (node (lf 1368103) (lf 8781541966586139164680) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 130857722298476) (lf 44535523139655) (lf 44535523139655)) (lf 16443662547) (lf 6862891440528599253016))) (node (node (node (lf 110512261243017) (lf 7379535385880762466334) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 115458251046926) (lf 16174686383) (lf 16174686383)) (lf 12618104422856315822162) (lf 137455464071358)) (node (node (lf 79724190736521) (lf 725157614459142152) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949019) (lf 1125990074983677978) (lf 67623924949019) (lf 67623924949019)) (lf 14832804045) (lf 3506497)) (node (node (lf 50031738740763) (lf 1108019659557224564) (lf 50031738740763) (lf 50031738740763)) (node (lf 1468216364308684806) (lf 137450094542886) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 16040943819) (lf 3441021)) (node (node (lf 57727649128487) (lf 78074720927756) (lf 57727649128487) (lf 57727649128487)) (node (lf 122609439694991) (lf 1071965570348154950) (lf 122609439694991) (lf 122609439694991)) (lf 1135043461982863540) (lf 9298113859841822457880)))) (node (node (node (node (lf 1138823) (lf 7895963154052764991516) (lf 1138823) (lf 1138823)) (node (lf 128654538801290) (lf 108861046964236) (lf 128654538801290) (lf 128654538801290)) (node (lf 16174948559) (lf 1108019656671527016) (lf 16174948559) (lf 16174948559)) (lf 113643749955258445950812216)) (node (node (lf 15944059559947) (lf 7379508369780556333096) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025301) (lf 6125057704176870785044) (lf 134702591025301) (lf 134702591025301)) (lf 14564384981) (lf 3547567)) (node (node (lf 15944596496389) (lf 747686058761961492) (lf 15944596496389) (lf 15944596496389)) (node (lf 12684992669) (lf 7305658340891777351716) (lf 12684992669) (lf 12684992669)) (lf 778329) (lf 3277139)) (node (node (lf 52228882915343) (lf 9076464691784659927048) (lf 52228882915343) (lf 52228882915343)) (node (lf 118761216090248) (lf 130849266532402) (lf 118761216090248) (lf 118761216090248)) (lf 201218144985166) (lf 7600743184681767469072))) (node (node (node (lf 4764803079) (lf 7896044218846057807900) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 666610811921399822) (lf 103915460010125) (lf 103915460010125)) (lf 133605092909203) (lf 16980599003)) (node (node (lf 918828892453707914) (lf 8043708252224643252268) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16577405111) (lf 108861583835156) (lf 16577405111) (lf 16577405111)) (lf 67626341195803) (lf 3490073)) (node (node (lf 14429708441) (lf 909817295487451172) (lf 14429708441) (lf 14429708441)) (node (lf 1564831) (lf 137449960325156) (lf 1564831) (lf 1564831)) (lf 1925315) (lf 3244399)) (node (node (lf 1351717) (lf 74773770420232) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 137452510462026) (lf 114912724082829) (lf 114912724082829)) (lf 62129856946281) (lf 9297915697060171284496))) (node (node (node (lf 13745036271621) (lf 9150566931048665137180) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452239) (lf 9224110705267177717774) (lf 16040452239) (lf 16040452239)) (lf 134704738771093) (lf 139104664527037)) (node (node (lf 113811198828687) (lf 8855392028460266979400) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622761) (lf 8781596016378737475604) (lf 12416622761) (lf 12416622761)) (lf 1126021967331868874) (lf 3424553)) (node (node (lf 12416393365) (lf 16375513121) (lf 12416393365) (lf 12416393365)) (node (lf 1515697) (lf 9224443983734231646244) (lf 1515697) (lf 1515697)) (lf 8121098345) (lf 3424633)) (node (node (lf 1324087979945549830) (lf 8781559980984648679432) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 43435743043599) (lf 134156391448686) (lf 43435743043599) (lf 43435743043599)) (lf 2007157) (lf 8043492068447412797464))) (node (node (node (lf 900812294652502150) (lf 7896044219945569435678) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879653521) (lf 134149948997646) (lf 11879653521) (lf 11879653521)) (lf 135804250415303) (lf 1056889)) (node (node (lf 6493974569610265067656) (lf 945844441561317384) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094124085) (lf 91266444738586) (lf 4094124085) (lf 4094124085)) (lf 14832738461) (lf 3211591)) (node (node (lf 85232590957988797898440714) (lf 76974940848136) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127008023109831) (lf 1071947978162110502) (lf 127008023109831) (lf 127008023109831)) (lf 1925323) (lf 3383707)) (node (node (lf 97318121824421) (lf 6051198665889813790732) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297862) (lf 1062960569982451786) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528440148023) (lf 6346391615862070296604)))) (node (node (node (node (lf 1597579) (lf 8043555121041219354652) (lf 1597579) (lf 1597579)) (node (lf 11879686309) (lf 129751768203276) (lf 11879686309) (lf 11879686309)) (lf 14027432081) (lf 136905775554745)) (node (node (lf 24740957921293) (lf 7896107275837910876200) (lf 24740957921293) (lf 24740957921293)) (node (lf 846777897163456660) (lf 7748371182666264117268) (lf 846777897163456660) (lf 846777897163456660)) (lf 14564368585) (lf 3211535)) (node (node (lf 46732801187861) (lf 945844442366623764) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 945846087204618276) (lf 4228341791) (lf 4228341791)) (lf 1827025) (lf 3424597)) (node (node (lf 12819095695) (lf 74773770223624) (lf 12819095695) (lf 12819095695)) (node (lf 1486237360290619402) (lf 13288407110) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16175194343) (lf 6198808649475800924176))) (node (node (node (lf 9597689991) (lf 9297996768450533867548) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488437388) (lf 666610817155891214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8929206032956583854226) (lf 16846119099)) (node (node (lf 43433863553039) (lf 8855337970971087274030) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577388711) (lf 129752305074196) (lf 16577388711) (lf 16577388711)) (lf 67626072629275) (lf 3293467)) (node (node (lf 14429905055) (lf 1318962) (lf 14429905055) (lf 14429905055)) (node (lf 1056831) (lf 8707773020082839044132) (lf 1056831) (lf 1056831)) (lf 958569) (lf 3342703)) (node (node (lf 3557138469) (lf 115457848393736) (lf 3557138469) (lf 3557138469)) (node (lf 130306155323533) (lf 134154512400466) (lf 130306155323533) (lf 130306155323533)) (lf 132507192107185) (lf 7527172381168909221904))) (node (node (node (lf 40134926016521) (lf 8043537107742221467678) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458745999) (lf 8781397854696597929998) (lf 131404458745999) (lf 131404458745999)) (lf 9003002018649834406036) (lf 1139548160517701820)) (node (node (lf 7600842271574581174410) (lf 9298140911126400680014) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622825) (lf 1098959680724336660) (lf 16711622825) (lf 16711622825)) (lf 6241820749) (lf 3277107)) (node (node (lf 101715094446217) (lf 16778535034) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 108862791794726) (lf 1630403) (lf 1630403)) (lf 66528037642281) (lf 3187075)) (node (node (lf 127005875364007) (lf 1071931485487693832) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 137455329034356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389566517) (lf 7822320290746845429784))) (node (node (node (lf 1812045835) (lf 9297996769550045495326) (lf 1812045835) (lf 1812045835)) (node (lf 1378131176279400466) (lf 7748542316153569624078) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 135804116164807) (lf 3219847)) (node (node (lf 7674638256168252833928) (lf 10805673996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074909) (lf 13288128538) (lf 4094074909) (lf 4094074909)) (lf 6376054863) (lf 3342663)) (node (node (lf 33537051025429) (lf 7453124191697502322696) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466154191170060422) (lf 14093533234) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727060930605) (lf 878304192522305566)) (node (node (lf 101716168335497) (lf 738667307118837772) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125265038) (lf 9224444004624952574026) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712130791) (lf 7379409283991684235292)))) (node (node (node (node (lf 1409359877) (lf 8043591149838238384156) (lf 1409359877) (lf 1409359877)) (node (lf 11611185293) (lf 137448349712396) (lf 11611185293) (lf 11611185293)) (lf 8855378520966094717072) (lf 136905573990584)) (node (node (lf 81000834017453136196747268) (lf 8855364989270316662824) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1098981675319459988) (lf 91269397528596) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 14564270233) (lf 3440913)) (node (node (lf 99516339626131) (lf 90170758299674) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325103) (lf 108862657576996) (lf 12819325103) (lf 12819325103)) (lf 1810593) (lf 3375457)) (node (node (lf 270367) (lf 7748371176069194350600) (lf 270367) (lf 270367)) (node (lf 8634004080183119200394) (lf 135253218738246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943823) (lf 7379400270195359711248))) (node (node (node (lf 1171591) (lf 7896107269240841109532) (lf 1171591) (lf 1171591)) (node (lf 11879702671) (lf 78072305106958) (lf 11879702671) (lf 11879702671)) (lf 51132995624981) (lf 68727732084797)) (node (node (lf 81605370723237347941498886) (lf 8043618185729653817398) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8120639541) (lf 137448886583316) (lf 8120639541) (lf 8120639541)) (lf 122610245066955) (lf 3359007)) (node (node (lf 963870386017157254) (lf 13557309514) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 96718788214909369626001440) (lf 9224281854147646013476) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 958501) (lf 3539313)) (node (node (lf 98967590600869) (lf 134149546344456) (lf 98967590600869) (lf 98967590600869)) (node (lf 8707854109071898132620) (lf 15972810856) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507124760752) (lf 8855337954478412857360))) (node (node (node (lf 79791760605864921497911300) (lf 8043564129339985739806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703057) (lf 1107963581577969678) (lf 7583703057) (lf 7583703057)) (lf 1761367) (lf 16846348479)) (node (node (lf 9346855575561) (lf 9298239994716249522262) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624059232307) (lf 9076897043945958047764) (lf 67624059232307) (lf 67624059232307)) (lf 14832853205) (lf 3350935)) (node (node (lf 50029859676187) (lf 1062960573539254346) (lf 50029859676187) (lf 50029859676187)) (node (lf 47834058006599) (lf 129753513033766) (lf 47834058006599) (lf 47834058006599)) (lf 16846266603) (lf 3309947)) (node (node (lf 1035927981531652230) (lf 9076870015751124008968) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 122609439695047) (lf 9076707920249398837318) (lf 122609439695047) (lf 122609439695047)) (lf 139104933028053) (lf 7822347312344609701912))) (node (node (node (lf 5033385995) (lf 8043681222930297585694) (lf 5033385995) (lf 5033385995)) (node (lf 33538661834789) (lf 1062927584633618446) (lf 33538661834789) (lf 33538661834789)) (lf 16577650887) (lf 3285391)) (node (node (lf 5570207763) (lf 88520215707662) (lf 5570207763) (lf 5570207763)) (node (lf 8389107741) (lf 15838576666) (lf 8389107741) (lf 8389107741)) (lf 1827035) (lf 3260747)) (node (node (lf 85837127663781805736230924) (lf 9076437670186895654920) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259986953) (lf 16375513138) (lf 57729259986953) (lf 57729259986953)) (lf 139104127393965) (lf 981891933230809140)) (node (node (lf 792726454291169416) (lf 1062926485121351692) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7583965263) (lf 1098993765584797778) (lf 7583965263) (lf 7583965263)) (lf 136905775440055) (lf 8043492070646436053020))))))
set_option maxRecDepth 524288 in
private def p23893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9638f8510867f1b9c19f46738dca0cfa006c67300191a16342800c8ceb19d400640e3834a038a0cac19f03291dbe0d6876e8d7706b435d40e1834a038265fc671197d32e60238cb8998b0d6c66748198352206240ac1a71029327e1678c9e81ef06b407b40f1835a03c2077c1ad01dd03d60d680f481e706b40794185835206120c1c1a9030506260d48188873f0d641cf443586b610d2219c35b086510c61ad843086ef0d5c1bb437386ae0dca1bac35706e910de1ad843688730d6c21c43a386b20e8a0adc1ab02b50e861ac83a08337069c0cd44e5810634321c5c1ad0715047e272811e814f0c3c0534c838116320a656c03919891b3e3a886ce8dd30cfc2888cad0dd12fbe29c853d17dd002e0058b348dd70cfc37586e89a37150c1f6804306f1002e29c8535166d002623284b10016001c0048c55872e1bf4214400b88ca12c462a800b18cd346629c8535164d315623284b118550fe60828c5487e70fe428b83f29a2f171c2994331806a0cc268ac10508490b0e04382c29a27022c1094d118ada343e2e68532991f00cc61547018c56323c3804d0d8ac6089c108467d8cfa0032685c04502853426123804103bd341e04380da9a0b037c05f4d0398421b4a680c4b5084d1a6e38e869a99ff12d460c4cfd807a006a67dc045003519e633c800c99f300ec00d4cf783d2073a67ac36b0be61bcc3a2c7330e891d76399875c99e7040c60c807f0e1d305e01a8c6b182d1cbe3a1872e987330e41cb4c5980ee3162678c07f19df12dc1cb4681801a1a043654ce7806a339a676c2390ced33ae3158c7b085133a61b586ef801a1bbc3ac867491671d64459472d8eb21cb2673cc7303a1339615181d099c7008c04e4ce1816a02dc42f4ccd90ba1ee263ec1a102260b040a545db8bb614ca3b7c26b01e51cee2c9839318661cd2394c4ff0cd51b3628284808d7f055c093438b883a09cc07a4389871214841c546bd8826138429345b38ce216ca35dc41b01e5178e2f184e90ca9191617f8644877f144c28b83be8d4700fc06846a18a2233340ca469d8b8e0d6c084844d086d0cc636681ce8587091c10941ed858607b20c9c7290d45038612f840901c105f60d280b509f2038434e86a10ede1cec35f86bb03260cc40be417f89ba05fc35e8646983f11e409d46bd8ed61ca435e47178b8614ca360c3570216171c60f468f8d1e1b022dacc7d0b691a263b386890e2e110a66fc03719793376045801a99b7043414d4cd9857e06842468111028d1b4639d86d099af087c0e04cd5820e1c9a355c7510d551b8e371833e99a7068c0a580e519a31aac3a8869e8d5f1ca43574cc1811233020bfc2ff02fd333e0848434999b332c38f468b8d161a82665c76f0d7d1d063ac8740999310946238276998f1b2436b8276998b0534083813e8d4b1a3c3524cc3810602b239cc68b0e711be639d86f880c3018400d4cc18082006a65fc25f081216d23b1c7650ec51ac634786b0997b021c00d4cbb80fa0e4a624c105189131c6214870f801a1c3c399867c8eaf150c1bc46918eae1a42366c6cd18e20da265cc47906f132de2848526903313940c448158642066a17ec2fd05ea0bc440c42fd902a0bf441b437986ae0de2393c0830035061e28887270885047e18581a9023e061a65ac26303a6080a659c1a9030d32c618e8354995f17142994207840e02a2459c6ef06d121e647b83548dc31b8419f485d90f202dc05a885c90f321e405988b2995b1a3c395474f8d121d3a053c1a909de029c0c447278e421c563b287148d1b1a3439385109957020c1074ca9968e12cc59f4c5d80923172359c7430d65329e28d838e994b157c2c34ca3837a081236ec7510db932862e48532993f06f41848298993b152c2994c9b861209a41aa4c998abe14ca487c90f06a9325e1458c9583e2070a649c565191531762a581de8d2f1a5c3ac86fa8d8b317436246fd8dfa1c32648c6b7191f1c743af46f181821a643784c8d983a1bea645c5430a6532262b78532990f15a42994c858ad2320234cc7430d31320e1ac856f074532062a085328cf71a6433d86c7039931fe33885b318fb0cfc39c873b0dc919fe002800302e21ad433f86ff072d31ee386875b8e861d6a63cc083043e02a238cc76f0e311c1e3b7870698ef0a540e24c6b98d60d9a37ac71d0de931d607d8023186f31640068c370d65316607d8c588d070034340c6830d011a1e34386cc98e71b341b58c718d0e1bda637c7590d2d19de33b81d098db11e4023814298d71bd438e86ca98d3062c0a14c678852319662f836a98c7042c00d4c6188ca0dac60c8c5f8dde31763ac870a8dfb1d0c37e4c5b855209ea353c7570d4d31660ba816e98af070c083829a98ab0aa42328c4898a700e400d4c5184f2311c21347118e3a1c42627c7330e1d313601a81ce989715b42994c49885209ec623c7110e3a1b62622c03104760742621c0fb02ea008c08e46778d8a19dc369827a988330743694c3f850609e261ec22707751b5e39986d698770e5461cc00d0dfa30de3a18678986b039c01b808101a930be0408c2e98671c743804c3180fe0e5a617c043003530b61e68c2b872e0dac61086fa985300fc00d4c278102309601b801a9847020400d4c218eb21bba60fc479087130763ac86c498370f341b54c19820610a260bc03503a1) (q (ReplayFast.packedGroup 6 0x39de1ab85170a2a0e1a65ac2c9196939d6162860e9ce700e40a14d0182063402117c497091e0dda115c23104560d52114c229045e0d522f1c30d0bc539c604483e3073d35ae20c8d6b0b7d39be2a580491bd60de4248838e9cdb099c6f684191bd539ae2a48ca09cd3159c1f4839e9ccf0114732c2b103bd398e2088e6189fa0fda72fc3b5046602b26d7c03b1b5e0b440e14daf80d21aec6d74e5d871e0dda72dc32f0a1a066a271c4e30cad329e2098ca70785396632b85ea9caf0844109821d042e395612283549ca3087c7284e5384421612728c20f0422372471a4e4f843e08841e14e4d8a260f0a725c4ff0c6e199a724c56f065a0c8c6894e478ade0c9418e8d129c8b142419486669c8715bc7108c8306ea0de4708c4fb1c21390611085869c7f141c6c54e35843e335c7168e350389353e2588d4e9c7b003c71bc211041e07040e28e33060238da71ac3011c6938ee2b4820e9c7315bc6d9820f1c6f0c7c71ac26306a938ce0e282cf038138c60fd81c09c5f07ec0e14e2d843e335c16781c49bd701246f54419883216fa714c1f31c5138ae020854504aa077a714c1c10612070a713c47f027d389602483789c47158c10e834b038a0c346f34e2181160e7a70fc4b108510f0620583f4877b0f0428e83bc8617087463c830b0389387628486689b2b14246ca4e1b807607dc0ec4c5589623152703c087048e01042b485451c0e0b0a70cc4651a41385e1098303041d385611e827104da076c007820e9c2709241074e1189221af2707c3d3072d38162a580491c0938361128e0b85d20842702c1db1c0a084a661c22719853826045856f0a9601246898e0783b63816107831d059237f2701c2131bfa083a09bc3f30092142c1f983f50a96103409b83769c030f4c34bc3970d2e03026ffc52903bd36ce2b78db29bfb09a418183549bf712dc3154df983b60764294831d042537ce0208df29bef06b40d5803b03e601a26fac1ad034e37ce12380d09b9b151c6e64df18b0616141868def89da19526f6c40f0b3a099c2df4deb8a960dd26f4c5291bcf161c6f2c5831bc710542df45b9883216e26f0c48f1bbf140c2934d43898a0e822f7cc1d184200d46a185ef039d03c607b80f104ca36da6eec4930c39376e085847b0b9610d26ecc2d70c3d0afe15f85d10c1d375e28283290c0e199a6eac3110afe195a6e9c4a105b2056a6e8c491093e04fa6e7ccaf0cb13736023847f06f1177628388148283177418685330aca195a09ec13d00220502640c5c91901372e1248caa9b93020c107831f04210a7e27084e7086d0a7614f83490539371e10d820e9b8b00cc1b34dc389460f141d14dc182be20da68fc3e30745216e151845f1a3d21662e48c4a8fdf1fbc42d816110b136fe073806a9b7b11fc15c4dbb918e05744284db988f210e26dbc087041d36d63a7871e9b67022c1084db180920dda691c07f1a4536be01d81f300dd36b61ab8c4a9b570aa46734da983e60702628c10518a135ce0f08d729b4f15742994da5847600c40e64da38ac614ca655c563044e32aa6d0c7630dcd17c62a785f0813b01d404e4d9f83e636626cec55f195d366e2b08085076a0e7a6ccc03b03b5365e0178d849b2b16a43354d93859a187219cc1a50e421c7c34586ab01c60ce40a54185830a062418581269b23137c2654d8f819e362a6c6c0890035362e195819a9b13019c16a815a9b0f240c2934d858dde0d9a305c60b0be50e4e1e683929a07340c13b4d83892a056a6bdc1051af5027e0ba809f0d2a19e26c0c50b033535fe184826106a923ee47d83549afb14ec29a8bc09af70aa413b4d798a6a2e5a6bbc53b143535d61d38a0a9ae709f40e14d71829a049a6b7c535176134ee07d8d3a9adb11946a14d6b881e0dd26b4c53b0a6a2ffa6b3c2cf0405359621d84269ac714d45344d61851a070a6afc2b90271357636b867c9ab7266c00f8a929ab318e41948728968314d45a0444b8212112c21b4d578946117c6a84d55897613042934d53804e2a7a6a8c5cd0871353e1cb8d4d8dfa109a6a5c6d704f5352601783689a4312cc6904d478a6a2c926a2c2a903a1350e01a83689a8305340374d3f8042269a69ec28304ed156e2f9855b039d34ee01186829a730dfc1b44d3783c2077269ac02b0d0534ce34186d904ed19362e285650c72198c3268354992b0a3464a4d31882e03d2697c4a1024d34b614881c48487151412181ef03b534a629a8d289a57041458a4d298a7a2c92693c3971a4b117c1e283789a4712cc1ba8377078a117c690c3970dfa1d0a68fc10508820a146644d1d8b8a192c31c409d8056037c00e86790d2a0272686c56506ae150c6574ccf8a6a2d7264dc27d038931f600f88b3916619d2399c0330e651d961d383928eb309ec3a8c6db0e051d0e2598c188e670f3c1b5472b8b621c9639c87208e471384264417d880205f20bfc1a102fd1c762458c7c8c8b19b432246df859e326a309c66f0c25184633786108c1f19bc30740e5834a03920a5c1a30295051e0d181468293068c0a446438cda190a323c66d0c8d190633686408b6319c42d846858dbe1a1236dc6df0db51ae636f86b88d6f1c7435b471b8ea21c6a382c7650e091ad639986b48d531ccc35446958e861a52349c7590d25144639585108e431c94288471f8e461442373c7210a21) (ReplayFast.packedGroup 6 0xd4430e43178a460d442fd861c80ab04ac0ae81a70ef20b8402a83150626217c43281d30512221c178888b057a0c5c2cdc351068e0ae218bc65b0ae6259215ec519068e0af2178c519069a147c1a386570cb218b4311866b0c0a32ba15ec66b0cd2172423342898a4a0d4c2cd85bc80ab04ac0ae81ad034e1e9c02a825f05110156095815d057a069c17982e10a460674375876d00aa218c17888891bb2173c2f08eb10c86222a178c12b02ba069c0ce82bd05e63ab444386eb0eda1d541a6851f05e219642e7861080ab0674095815d057a0bcc37186ab0f9e044402a814a85e304ac179815d05c2069c0d48eb11116191432185d10aee173c4318c9f0fdd0b960ba80e4857b069c33882899d5a221a02ac12b034e05743e781ad0f4e015443f804b0a4614941c7412b8f9e0d440d681a7033a06a41a6851f06a606ac3ff87a1062e0b9442886590b9e0bc42f085df103e04ac42382ef057a045424588e30c362044756884d04be1b8c35586dd02960a2402581af0409186e029825b1d1e052a178c51f069a06a417288510cae19642e281a70ffe0c5c3ba87cf0a4a0d4c42785c1109a18b430d82f105de0b7440b881f0a6618fc4088557127118fe1a8834d06a606f411b81fd01060754109461b835206b43d0825f091a0b1433785cf033a186a311c5a5195d186e37587550c23153c30942e5834e06a43ff83170f9e0bd4172884f058a123433681a9035a1e8428c819d0a4a0d4c1a385c1109a097c20486eb0eaa186c3088c7f0bda162c335461b83520d4c29285c10a9e2132172c63b0a4614641a8834705ca19ac333861b0aca171431c44678ada18e2170c519068e188433382e105cb17ec2fc82e4866f1c7c38d846685cb069c0d5813c85c3147c1a686210cae069c0d482e105ca059c0b0862310090b963108519068e199c2f68669035a06a43e382e50c7e0cdc0af879d081210044198599105518fe199848d058a147c1a686210cae1cfc33684af095206b40ce81a90a4a0d4c34687530b82183c31f86e90c7a057c3ce825f106518f60d681a70f46097c43942e58a3e0d3431086570e7e0ccc28c83470cd2162c33385ed0c7a0b923e3c1a7035221d40af88348e7f069c0d48dc08c7b06b40d4833702be0c6c3ce881b0812166c4194337835a069c3d18409080221cc2cc886a8667069c0d481ab0f8e057c3e642e5866a0ccc19b84af0952069c0ce81a90a4a0d4c246868d0ea61cf42e0860f0c7a16c4439815f10650b863108519068e19a42c586670bda147c1a68657035a069c0ce852506a606ac2e087cb05c221c43da88c70fa62314461866d05fe0b14246825f08121cfc35286b10dd60634070c0e102ea051a170c1ad034e067417082e50f9e0574444888b0f4e3acc44347cb835a06740d481ab1062214442787a10f96213417082e51d6719b4162848d04be1024375873f8eaa1cfc307863d0b613ac60ae84dd11151f3e0d381a903561f3c0ae87ca9b6b19bc162848d1b6a1842757c5c111853ab629283530b811a2e66581948ce7038c34586729b83370443b4d95898a36546414cef80fe0b9c25b870119dd3aae74c80350dee0d9a754c32d0b4a09642a4866a9d4f098411b4d1d89c23472752cb2b08822a4a72ec40d1cb93a8e24d815a9d43091c0ed4e218ade388207bc26b01ed3a7e03d81010d093a762b4824f04253a6e0828c709d3300d43424d2180fe348234bc3d304761a5a206c377081a0de274ac309052d38f61d0840b074537862af85c50c9218e208ec67d0d521b5c08e816104f136f601583d3187134de381839698f71434333495f849608fc1aa49298bca0b4c2f549238a2a145c1c7837291ff158c71e429f8816173414f85cd1aa2378421b48fb8ace0e8a47bc42718f618a2055c5c50ada192431c8c4b065a1694394408f8a3e146404784210156131a3dbc2db18a102ae3db839900e602ac47b8077124123ce1518d37037520e61a881a7068e06ac02381391b7a04ea3dbc073107206b40d387b69073251441c88f900ea23da475c2db04f120e60d681a91b3631e468c42078a8a09242d54091827204f40238480811f257c1038523035a069c292807311e623d403a88ff1d1a23ec1c689230122023c1cc87b7807e034a048c92906fe23aa047c1ad035202443db808f107123ee03981ad040e23cc4af88f500ea23fc74685230a4a06ac01b838700d523ce4af82070a320d441a68353068e01ec03b88f311f6131474a86689d2f06b40d580689d2b06b40d3824f07d2035a746c1ad034e361e02183e301a5307e1bd806a92bf081c74681ad035231e4496853d129124960d681a90151081e49f820700fa23e629185190a4a147c6c340ab835a06a40554207835a01cc0d3803f01a6034428c8525049e0fbc103807f125e249a103c20711f201dc492492f834e06ac0858c1e840f06b40d48073040e06b40d48c79125e139429e895e9d27004c748c5410b9614ca747c6ab0dc53a360d683b51985024e17f8642812306b40d4809101261e7a745c2cb03b93a2616782c703b9036611981c481af035c00780d89d0f00cc1e78ce89d0b0b1c0e14e8384be10242d94e8186ae0d642cc840f07dd39fe29885e50bd20c34167835482930b14246814919a333440714e7d86ae146c28e83869cf70d6c1ab8491090139e6059831b0329))) (q (ReplayFast.packedGroup 6 0x59c0d681a702c21e547568801081219c43b8816902d606741a6851f01c2013c06b8e830e7a1a3426984d1100a1fec32b86590c5a176a06bc055009a059c0b080e10126018c0d481ad034e1e547568801081219c4170852306a206741a6851f01ae17b432d865712ca201426982f50aee1b9c38f87ef0ec61d3c32185cf0c3e200c2ab82bf0fda327c3f940d78352069c29183510c3a153c401404f835206b40d387950812097c0d587c50a460d442a185450a8216942d1861d0fe2035c3fc8803016e24344828909120215542ab80350bde19d402781488127069c0d58519068e024c33586030c0a04f2049c0930a3e0d3432c82bc81c306a40d381ab01c21f12049c063035201540268167035a069c0b087951d5a2004204867103561f14170819d0b9e024c40284d305ea190c3b5868d01c3122424687fd0222200a049c055009a059c0b081a9034e147c1a686570b8a1dc4316853280c7015402681670352069c0b087710a320d1c27884ad095613cc3fe87f902ee06a402a804d02c2059c0d384f30ff21dc41a6851f0b46018c17a82ef100a1fcc0a0865880c7013402a816702c2069c0d484f30ff216a43f883150b46167c2c581ab0f8a1dc427887fd0222200c162850f035a1e5475688010812097c338816902d60b84291819d0a4a31fc19f85550aae064c35787f70fda0db41c680e30096018c6eb895901ca052c0ef8363004624d474c86f6809b06b40d3852506a601343d1812b00aa0ccc04987c7034e06a402687f509aa14640ce852506a60d1c0b280e10b7a19ac43985ed0a9e36d2070c52506a617040d3804d0b16038402a833301261f1c24681a90fea13540ce81650d1a1cf4439863d0a9e16ca0b2c05501261f1c0d3804d0eee14641a384f1095a12ac279886f10d6059443981790b3e168c0bd80e30cce180429940e38cb6038a0bdc1a706da0f84433855512b9038e2918519069a147c24085cd021618e4071843682f3069c3bb8519068e05de33586690c0618040bb856b0a6505de28c852507de11dc4ad41658a4a0d4c2cc85bc812703840d3804d00aa05940bc809309e205da070c1a7009a14941a9867101c105e60d3804d00aa0ccc2448177822221ba0b2c1a7035a1e8c292835302571024070409380aa069c0d4804d0fea13540ce868d0dce1dac38a809281c31704439409380aa069c0d4804d0fea135419982e10a460d4404985cf0c3d024e0d381a90fea0d3428f809310ee19642ef886d0226110a026c1a900aa057c2928353009a1704419404d80aa069c0d5804d02ee03840b287c681c306b40d4815f0f3a206c05984090ce213d4199819d091a04ac07086e4825706a429181ad034e0d34292851f09a620dc32b862d0256150c2d180d7121215541c3882682ef01540af81a9009a206c0d6879d09ea0ccc28c834d0a3e0d1c335866902ee17b42e487c7091a05e426988370cb2173c73a874b01c3332c73c404d809a015427a815f066614640d4834d0a3e0d4c1a380e10cd619a42f685c902ee1f1c246817909a620dc32c862d0b9e04ac73a8ea90e9602c4345417980aa0ccc24682c5035a06a40af879d081219c427a819d069a147c34687530c1e173c32c846682ef069c0d58165862e044409e40e1835a06a40af879d081219c427a8333033a162c2d085a50b5220ac05a812b01c21f1c088882f09121a82070c48d01c104ae0d48773069a147c26984d1106e20b4071c5db0cb103860d681a90f3a102412f86710a460674292868d0dca144439e87070d4a16cc1eb80e30aaa0d74025838d104d01360d681a900aa057c3ce877302c6059419982e1066a063418d831910362084144831710661f1c2048149009a014c0278683100e1b2c17881d303960af449a865b0b35015602a852506a63abc0d580550fa604ac462848d058a07b40d48831035a1ed40d3887106a206741a9825f081205e407082f705f605dc0bd88bb115a334c0258053194622420bcc1ab0fa606b43da81a710e2063418d8319029222c445f804b00a632d444840e181c2102412f86e9067e05e4357814681c3097c0c8818f067e064c35780e0825707b402a81ab0fa604ac15d82f283db01543c081a710e20b840d4834d0a4a147c1a986710cda23944618dbb0c5a16f42cb8dce8257015418982e5025606ac3e981a9106206b43da81a710e20b842918351033a0cfc37086af0ec608dc44880530e3a23040f6861e846f015418982e502560b8411b4313834e21c418c82f3862e22fa172c1a900aa20c40d38871069a147c17b82ff117617846dd423783561f4c0d48831034e21c4291819d067e1b8435787631bb207b4460848b0226051a0f6c5cf0bbe36ec26e8642825706b43da825f1d5a230a02ac1a70f9e04ac0ae80550912123444288890223148c1a885f90c3901560d3812b02ba06b43d382f30f9e0d440ce834d00aa215c029825b05821844443867108120b941898865062e22242ab823719a6039408681110d3e218c3a786cf0c2607b42e781af054108de160825b00a6069c0d4834d06a6023404b81750fde052c11b86ad035e1b440f642e58582096c029833f0c36064c1724611835a069c3d3819d0a4a0d4c2de85990512220c06b885f0802338418a88e10ce501560d3812b02ba1f3c02a82bb058a219418b88888bc3178432c45d18a46) (q (ReplayFast.packedGroup 6 0xebe32284c3097a0eba402c20f10070b6c6764645874619141d0446f88de0e141bb47fd86321ff2400c3e30632390a3ffc3a30ffe0e7a3a7c6cb0db21d3c0e845a58b4a0742194c609065238723ffc3991bd6384418b47fd9ce20f8c6f5857d062d1fee0838aa28ff307a40e6439580fe0e523fbc441084d16e62dd85b904e609c403647f582162e223f9c07f079e1c8c69b47a782161e9a3f8c3cf191d1fbe0858b228fdb0bac10947d3820e2ad23e7c10b020e2aca3e3c10b0f8d1f360838ac48f97041c55847c7820e2b321b0c3610e851f160838a9487271c0c1c947b58f3a28023d3c107154d1e8e03a8a388f431244037479d804a008c549479583060c1418782108f03285c0118ab68edb287c0118abe8d7701a435d806e8d631ac43b6475586f61d523bcc96318162dc41f78a828eef01d43414775849206423b9ccc7039d02f663780bc8ee305c43b5c6b70db11bc601986f106cd1d9e11c81cc8eab0374036474f8b4a09ea3a6c033006a29423a5c03300f61a0a39fc1df0592076a39ec0e700d11c8e01987228e57039c05441fb83f60a2c0df472598ca1092391c07b0d091c7e15681de8b931bdc38985c88e370aa4198411b828a046a38ac10715511c1e0838aaa8e0b041c56946eb820e2b6a371c24703211b8616781fc8dbb076c0ef82c904091b460838ad48d9f1b6c3b0411d823a1c4c21346ad896601fc2bb46ab8042009c4c346a58492077a34fc46506d51a3624784548d1702a405684ef196519ce22f83168cdf0dec22f83108cb311e41bb43af810a0ebc29383d9073d19361d1839f09f61c8a322c3df075d190e0548d31015d177e1da85df1b3505ce0b9816e8c7f0e7c27e84c88c7b14741fb462d86120c046d943b3988e109208fc11f015d0ebe1d783b28c470e8c71e8dde8c370c7c0ef461386aa0ab4308445d8a26145422e461183ee07722fec4350bfa10e2302c3cd19dd18060d581a9024517fe13280f48bfb137c22e425f8106097a2f7c32d0cd117861248e16845b08d411683548bbf13f46e58cc308220fda2eec0fd04f10e5625983948bb709240ed45d18b82114a2e4cc191b860daa2e0c4df09ce0e822dec2831af511b623684348b6b0dac6e18428853f13141d5829f074516ce259807f187516c623f845b808e0dda22cc45b0a3611622d4c1090e4d169616d82390425097e111825e8b430b9c25a8c4887670ecc293459b899201322ccc2e7096a31422bece11074515ee10c8241041d15de38784268397072c10641938ce2064a0c6c1a50319024e0d280928aaf01f474342bf89ce0afa2aacd9505ed143e0f98dae89eb01fc70c44f3811638e226ac31f1c69134e7028c5c89a30134326417f85fe05fa267c2c91d0913360838c52895f159464044a9848a37e2078c0f701e1122e7048c5c82d3158c0b440d78812035a100c0411d4107fe100834f03fd081e2b482068913088447f44678112361a221c10b1b7110160428e5e87df381c71543d78ada38321d5c56b1a850ea60438df486db021c6f94363806a073219fc4dd0c890b862b782e0832301140c84335810e3a72199c047125d0c660448e8c862f152c71243158a123a02189c32f18f50c462a58db085fb0c8c72542fb89da375217bc56f1a250bd624f8d8885e70d6464442f18946117c21c42ef84420712172c1dd03be07c40f78e5485c3022c1d042bf88aa14841e142bd86220aee274865685130d5c64e425f8ada382a11bc3d50476339a0e5c20f010e072a0f6c4cf0a2613320e5c015001e053465685dd0271067639786c68323152415b81de831f08cc0e0417994ea2a041e68a7882cf168c301866a82cb172464c416189ba191a026c04d02ca37840b081790f02059a0bcc17902c201340b28de11242069c0ae877902cd063612f84090b6905e60b0804d02ca37840d4877502cf14641a3818c82c301340b28de1124214640d381a9068e05e40b081670ee20636334866702f7170c0724179809a05946f08957034e06a40c687f509ea06b43ce8921066605e43e3848d0cde01342b8819d096e12a40bd8829080a1b9c38283a882f7248425481a7035206343fa84f5035a1e7419981790f8e123433781650b9e01342b8819d02f61d343a987630d1a1024419857b0afa1cfc17e864682f7248419981790f8e0b14246804d02ca37842e78519068e05ea0c6c921066605e43e3848d0cde01342b881ad034e06740af84d50f46063439f818f096e12bc0c888690af621cc2a7819388121c9465f4191880a026437387050755063e02681651bc2255a0c6c92109aa0ccc0bc87c7058a123402681651bc2173c2b88519068e0bfc32387670e9e05ee30785ed0ccd05e602681651bc224840d3817b031a063c0af877702f1063e0c6804d1bc206a43b98178831b01346f08921034e06a40b081670ee205e20bdc92102f601340b28de1034e06340ae877902f106360b2804d1bc206a43ba817882f701340b287810ba2170c6d181ab034e17f42ff813c82f314641a386690cce17dc2ae871682ef01fc2598e9a82d30884106416592a2052629b894482831524299412b8a821c5a088c53f123d03962a08da681c7172c23b843881c30fa447d40d784be16c2049c25f08121caa031c561010a0ed41d04055842a0842027c4651b55013649080930b16018c0d48055009a) (ReplayFast.packedGroup 6 0x21e411389489c3309f43004c3d8a4a147c61e83b886e3146429283710a820fda666c1ad034e33326c6c3591b19333642e8ccd0f6202e43d24ccd835a069c6664d278e2230cc00880f91a4e10a2709c0471c4d384616b8e0d84d2080a6c6c0371b19382e04480da9c130f542ca4a5783ba098c0ef44e38ca6138c224865694ab125424d843494a7295452b83cd14a5381e24784e90a4d3816193813e8cab0c3432a4df9833637de01f813e9beb00e409c44ed88160eec1de84ed0b0537ce042801a830713ac0c14ddf882a0eea6ecc5c70bd53756259816c9b9f09941074dc3842e37060fc81c08afb00c43bb857c93f30c9c4fc477780621dda6dfc54b10d911262248d9499630b1c6584dbd82061a0a6b6cde109fe137c263455b8e823074610803508ca0aa42ad8d6c8b3311042cc47318e6216526ddc2531ccd32a615b804503b91c6e0e281c104fa07843b944eb8246049c2758188826b021c09a801a849b119438d4241849a0902573cae716672ccc25984b5175d2cce5dd84b717452b9e5838afb09622be2571cb3315ce2b942588ae2966732a425b84b5166504de1f981370a16362c62e4db9808a04e26dac08b0ade395a311c5c10c4536c62b18e408ebb022c2b7820e8e6318ac3ae87309b5736ac0f6472d8df61cb42ca4daf9c9e38826d5c4c909c238826cbc1ef1b2d367e02081d89b2f085c0e04d958b8e10da24ec5c50bd6179424e82d30c3936262958529074210dc21c84e70c47123c3114d8786fe365a697cd2f0bd1353626f844d0991350e19382b89a6f0b1c16685e69a63128416c861c8dfb1d0c37e83949a4313f42934d1b80ea1a02682c6991a0921fe14a81c283a31b2c36c887f03a1345637b87130b69184e2a486129037173440d44a9807612a24b2c56d12c91c6608187188fe301f43f84193834a064a049c67101250636338818c8d2f01f434b485f8106217a51bc561146d20de1ac883690db00ec436429f8ad60a7a287c34f0a1d05fe336817e84a3021c128461180721842689c35b1a21207e07e881e88df151c23746a58a8a1a922f0c5690bc115ee041857a8b6300dc6df43ef8a8e16c21d4c3ef00820ea266ec35919b930be1ab8c2e9a1f09242a281da91070d64441424184820d52683c5c50abe0a22427c0490752021c4274cfd86ae32f238fc043197909462a48041048e0ea438f825099ef088463b4ced8106394242bc08310ad33ae1ab8cfc99cf021c10842518402091c1288e0286eb02241f1804306e933061ac8cc09003010c40047fd81121ff2670c30d053532963248ca499a7157c735411f802a047a42fc56d10bd332e1108cbf8c92160a65ac28d1c5d32ce0a2813c99470f3427a4c5f806a109462f836899430aac70d49398b8a24e2254ce291bee07cc6d4821709510ece23283b3084a1c2c3898c1d0db635ec626c27d04ea070c0f08c4c876711941d98c5a993f158c2b78b36993b070c0e281f104510946159825103bd12a625483548257159c0954c8f8ac20502644c46519d532062e182f298ff10ec41a4c7b8b863212632c43b0b8620d636b875d04f220d431441418b8605022efc5df00c5312618e82ec988f0b9c62c4c31879a348256dc6cb1b492afe110878092bb158c4ae4aad896630c208fc063076a08cc08f80d881eb09bc07a47298c9237846f483450e512016402821095570b9c25b8a7798b629d6367862a923f179c717891e9473357462d4a37844e139403183b50c66161a4fcc2c9057127a6197866a92cb006400a80ab0425257611383b50b09256e3858d14910b00644424959803236724abc03100f61a063408c4490cb21946f049398c9217aa49ac891192e0d52497c2a91889249617384b519d5247e24c861c921b311c62d4905805a33da47fc221038123ee2ae82211c25239603f807b14ed23862b188e091c7158c38b4719896635341ca447d8a8e11f2234c71908d1238600a82211c6d231e2758454918b151c00c88588b370d1c28f834d05da166a1f6c54700220fb2461c07d1b7916661428598918337c40e243ed820e0fb22bec6cb039d0dd61ba857d06f122fe0838aac917735cc6bd48b1820e2b62414c4a3105122b62b583a291230874696488b820e262a444c107146d221e03c89f890db37dc43648858aca32ba269c2490ad2134a441c56b194115f618c83e30afa39c243fc27b047221de16d82f690cf087c63b485790ae219a43ac21f038921ce2b6821290e317a415ec2bd0bcd21be2f485e70c961152436ce291b3e07cc6d481dd038609841928e8906a910be217853290d7104c73748698ada32ba433c5691ca12196191866a90c713b41e1485f9ca2215e10f892490a30a4c0e2484f848e134a426c5eb0bca211e1698ddc875f15ac1d7482f80563a7a1f6c3ed032220bc6e6850b1b1520d631d88348c17182c2f448378ad6343a41ac27d0bd520ce0ba88229063151c42c482f9b9a0fb40678190905b11fc68d482b83ca00c440b4829874a0b8209ac01102691846155861087db0adc23f88290b6104d61f6824f1a3604d4683482983ba0bd409e482780623a7a410c23b0181200e655880309c9207e14282769037149c6aa84490861205e3408da48ee31dc413d480789661c4c381874308be0de41e28c3088fb11f41f583788c2708f4309464580ee27a2309c2450c25)))) (q (q (ReplayFast.packedGroup 6 0x92471d41ad80661a0a0d5c54310d106a62a38c4a834f0d5c42c417d8a8e238a0afc0790ec9057603b8d3a8293386c02f4147807e32f2087c04719b902761e98aac813319242f3409581f630da048c6c5183101360268936811f0a04621404d81220ccc49d80910666042c2918519034e06a429281ab009a0e1c2298db90132075c022803f07e2023c07e8095013a0494215813c813b1494291809106660e1c2298db90132075c022803f0a320fc404780fd012a0d441a382b90bda376c2268149028d02561a8835304060d341a3890f11d2245448c88fd03d20f3c449408f8a4a148c0488333070e114c0eb804500520134047810b034e06ac04a845f027a0a8c04e86830d96043a04ec35106a6080c0ae86d304ee09f430081c30139057660e810f9262251448288ec812b1494291809106660e1c22980990a32075c01f83f1008a0d441a98203005236e4026808f035a069c0d481ab06d222cc37986d702be11ec09e88970f7a232c3ec883f10fa0a8c12d8095021e05f40ae827a82bf075c022809106661494291838708a636e4026808f02160d440d381a9068e06ac15c815f0279075e292852301220ccc1c384531b720134047810b034e06a40d5813b08be057e215812511da244401780fd18f90266048810b02220d1c1a6804d098a0bb41a881a706a606ac04c81d7001e01141628213047209640af813d1d260ae20afc091066636e422f847b06d21bdc343815e858b14641a385670cd1075e048810b02220ccc6dc804d0a4a148c1c3835b06a2069c1a381ab027604e423d842d0572006c1cd839d0a66075c47c4111807e337204ecd5b004223b2026c0910666148c292838708a60d3402683470122042c1768d5108f6044422f856d0b9a0b6c199835b0a3214946dc8099013a022c64182e1078a0fdc1b286f30dae074c162820f0b4e312a162c5250a3e393c61e895518b624c20e9c5cd06b61514625409d81220d1c1a6804d05da17341ad810b1aa211ec088809d1895057e4aa8d4512610446048810b06a206b40d38347035600fc1b68d5e813b024419985250a320d4c1f88ea91c390266017803311cd02460488942812f19ec05f4091812200e401f8045013a025c1ae80130a4614941a983470b360444257837104b20e346dc88f88123074c048852306a20d3428f8099020e115c14d891108820a140af8920822321642cd409983a602640888910828f24cc291835103520d341a981ab0c3e258c22988f104060dfc0f488090fa2226c24682c50c1e1d4c3578cd9028e336c4474453835a06ac67d41d38122254204ec091012e0d742918519034e06ac24087b3027a21e402282a3107203e4083809d12a20f140e9859b08a6207c488445386ba14640d681a70a4a1b64388858d094601341b683f70a8a18d462541d3835a069c0d5892712c2245c40f86d30db230841b689070e96371400f837b00d623ba04ec09706ba1ecc02281ab034e148c28c8481027a20e407c82a3013a013416d827b0da630841ae8523035a14940d5838700d636e4229409d812e0d740d581a70a461464240813d1072166c08380f9002a0a8c3d980450122147c25184c70ad60e7c30382db10e608440e98c571d2e24b404e88ec8c0f09ec36c871112861636214842708ca259c220891c8633078c0e640918b36025c1ae85230a32069c0d583190b1a20e4048458d8b36025c1ae85230a320d442928353068e0e1c3038013008a00fc01c8db9040612bc2df83f704b23334480890b11ce24240f48899111a16344494607834e06ac2cd83190272181c09d47b38a4614641a881a7068e06ac24082b902790c662918107012e004407c85c506ba14641a881ad034e14940d5838700d636e418c84810c3a04f443782a304fa09dc3698c2108a7250c476895508ca352218cc35d002206b40d585250a460e1c0358db90a3e041c22a835103520d4c18c8549040624444a288ed126207a440487d10226225218cc01910d1025e04b881d0b3624ec18c854712b2252429a8944863324ec4a1881d08a6025c1a881a7068e06ac3d982b9027a117c3d983510b361714291851f08aa25544908931063209f430e85e886330aa46bd86d30db230743888d0d0e86253449f8c450632240a3d9c0190f65207640e893a9073148c28c8351034e0d1c0d584810572011409d481d812e0d5c41c87b38a9621a42cd44539286041c49d80470223389c21d8e190221025e04b810708a5044608281a7035604e409d82a308be332204bc097123502660d381ab0272216c09d4097869a0d4414d851f0a46115c4a18d5d12560a142208111035a1ecc0d4881d0a4a147c63c88f5012e02644558e4f117935764a18d5d050a25426aec34d06a20a6c28f852308ae057c220895090c3357413c415f834e06a440e886102be057462844538a46147c2298e27835206ac092459b8a32166a198c1e106f60cc248dc9190a6e246a6dccdb9127538962a28da69c3b148c292838d1b7223e666688f89c371a4c33a4db9928a0dfc4764cfb807201aa62bc351069a315a61ec93706a206a41a681ab01f2041407e894312221804092844d053121e602285230a32069c0d5835700320d6c6dc813b056e120204ec09d06b230f204ec09d011630f204eccfb01f206b40d3836d074a08541a8834d06a60d1c481809d0a7a) (q (ReplayFast.packedGroup 6 0xff40d284148bf7228c45388a11152136c049c4f70125168e3c8878b0f1e1e3439487928733192425089390b8a179442382d30c3a157c2c085a30c720e64249c93904ce0c242e286490bca0b4c4998233052e331424945a38b8a19242f2893905a6128430e8515065a0c8c33585a31b4d1286324893904ce0c242e285e505a612842fcc65f01ed17de29c89ea89ff2234330889a898f121420ac66d09b21052250c21b04cd0cb649c82670b8a19242f282d3002e0cb2249c55f0c7213fc263851b0a3a138430e85810cb609b42df44158dce1d8c320432d8612086c07b82eb10e60c56196851884e7198c32f85bf0a421872133c5c50c92157c652841506b20d6c249850d04ce18e468e84c684cf124c20a832f0a1a157c3248583062a17142f28013002e24e4169830101ee099c13980d50335124e2e286490bca10541ab835b0926004c00c8143027612842fd8d928927124c2fc86cc8b2f138427d8354882b32942af86490b0610542e285e5127217dc27084ff06aa18542cb85328bef32942af86490b06105416985c51bc20c0419180f70b6e19742fb88648cbb145432e4c558a722f82394c4f707fa19b447445978abe19242c182fd0b2e1ca22fbc5f70a6512f627e84bd07b20d52461c04708190ace08184b311850ab615982ad01ed312e2e58438810b15bc3034061810a063c08f80610809135627284d51955312614a8128987b354c5864c378092152c0ed41cf8552073a1b2c14d06c92dbe2328c669543008469a466183c607ac550461b802614b418e861a8cbb1974330861d069e16fa589c0130032141c09c498b93362c940f48b0c911b262c446898295af2e5c29c8b1e955300e4036488f9336223c4dc46df8dbe37e2455caa9115626a2554c1e303ca275a54cc53516690efe22b84c3077d257e23f854712be376a4b3c29518ee21fc70885e892c701dc63a43b784660edc65249618a5617a24afc047045e39720d0c14d1be9067e0d0819f1ba920761f5881c92ab139c1aa4951805a1ad448440c9882203222e9c46508490dae082846519ea0dac39285d31a051fc625187f084a7094c732458586161a2a2aec4170b090e2e2ae8d9b076a08cc20283e90716161217ac3ef05ea384a4a6c94d130e00744f9494d8046007c4b7494991ce07124a2cd6314d5250e03e8e0e817b01d401580df017a19d204ac077006a025249fc18b08be050a49dc0891a3d24de2a38477087224d621a8379081a13f426f822f06a924ce290851b077524c62b18dc6875f02141d7467b860219ea496c263069e0d142b6852492570f3c6e24927995625746f68d9a8bff172c21b8435097211ac1aa4447888e11b2064c0c90bfd0f862a183e10a3d248e16382f71b66391c28c4299858e0ae41a08298923b14bc48e49218ac6088447f891d8422083c0e28e3304c6239a48dc2a912092466080810515f50a262b585c50511245e023845b03ee04ec0a8838e922b362c0a1491180723502487c039029a106a485c08b053d106e037806908360e1a0c2c471070a116a092c185024924260818077003a19f2483c3011891169e01d85a69207041c614490189fa0fd247ec2ed063e083a3b9c02d03c60aa43b948f9855234ca291c31d0a450cf618380f68677004c00c850b0a0604ea19cc33906760cf40a5ccd1029523d616b80f691e30c0c477c2eb01ed23b6176831f19550bfe2e3844d1989058617f816091d3068426e8da1067d1066138841889f300fc0838c22880314040cd40b5833e100405a84f90d41187e30f81ff040609a463b48e786020c7c07b48e1820631c23d1c0770f45232e1a583410422082c2b48258819f021c0cb80cf0426385c17648bd87aa08ec04b48ab96de07ac589489b951e07a454c48958a7226ba447c1e5134d22360f2898490fb2de41bf8b7290f307944d7486f8a0e120242dc539138920e65ae85391619207e2838df48ee703f41408772903b0f741aa481b9c0a066a3ffcea516450a1e3ff8281050e2e423ffcad705062aa23e8c10504f1126e1a5834f05350c3e27e89228307152c18b840d09fa0d52051c015029a048c051830f03050b2e09d814309360b2a32cc0470cb11ece286832f0ada15a4334472d87a61cb41cb476f8c1e33720fbc107029a04ea0fac1f503ee03da3b2c35b0b9a32623a9c349059e13aa247c48f09011bce2b583748ddf041403e83cf18a91b7e00a801101a909066398362809b013412046c5809a381a311c04d0c451af60268d888d5f01346da467b809a32c231ac04d1939184e026893489a70134269460f809a2382303c04d19d9180602687fe8b4f0134309459b809a206a1d7c04d075d0a7e026829e845b013411642e5809a0b92114c04d045116360268e7e8acf013472b422b809a08aa244c04d0911149e026895e8a4b013470144f3809a13ca291c04d1bf9135602684d48a3f0134721448b809a122a28cc04d1afd12360268d5488af013435e4453809a32da216c04d0dbd0d56026852681ef01341aa40e181120382052c0a501ed10ae03e83cf07e300cc3778dc4873b01342a384df08aa11dc2068d2106f10e6e079876f1b9d0e3609d82cb8596056a1b8c1e100b50db62e58c8486cb003c0354353879a33c21a8c477062d0d362a18d10868f022473443338aba322a162c04919b9096e682867883af) (ReplayFast.packedGroup 6 0x110c08589348ff32bf429c8ae08fef00c437347f182d2241c0e246bb8876014a339c1391c7e04fa1b2c3c50ce50a6610e852683f710ec62f411387aa08ec0894161855234cc341827d0d96070c0f081ce82470d94488826f02c1030e65681f7064e0ae414580a303f5028601c81f7029a1334656832700d20a6415c80c302460d3c05086ba8fd714040fb468180621a02360c5c70216011c49a86c08fd3088438d47bd8b961ef2065c47f1b9a157406581f68ab332b40fb83270ab20c5c15c87e7851638ba224c4bb08911f961d08e3d10c51f8e6928c708fc3102c4aa443388f2042c21947df8a722e920bcc1790fbe2fc41e78be68fbf0f541e98bda8fbb03f43edc28110c11f6640d813a84cb00d41bf8c6b04c91f5e19384008f7f15143df45098a1221922ecc22119cd175e08285d70bb223da34fc0330d3d0e3623c810b008e0e321f5c3eb0ead1f5623f81428bff0d2c12c44378b9617fc25f843685770c1c15d464185ce09e21edc3db0c81195e0858c6c871b0e340a142d38a56195c30e834905a6396232bc52b12c2195c2f247c980860dca3e1c03d06e5195e1868656819b10e421985c708b9031e06380cd00d50e1e20983868f830d542e085fe8b2f24ec2cb846682e705cc09444bd9c4212f417047bf8b8e369a246ce7109c224ea23ac5cd06aa123423a84388307152c21a818308711ef62a480e308ee060c21a4181830223f23ddc539137107ae0f5888e8f1f14d453541eb93161e3c0f58b5c8f7326ec29a89b88f632ad429a8ab68f5f2c0c29d8afe8ee31dc458147ad8046009400e89828f5735bc5d947a987620eb41aa47a59afa2f321f0c04707c11e7e29d853d16551e5e5de87938a6e2f223c8c791004a00744cd4791940200844b7478f83c6262a0f7c1ef03e203da31ac1ef03e218d414980f68f1b158c427478b95fa14d457f47718a6e2bf23b7c53d17f51da613488f48c2b185472e434781120d1c07083e909c2036c0cc84c88ec70aa40e847398a6a285a396c7230b911ca629a8a148b1311943994519844a1622125c23f049614644738ce68e3b01fc03e89e08ccf142433341838092060a373c07d0d051b960a6803906ca01bc13780c303fa0d0c0cd46df9bae39141bc46cd879e0022358c1050d5b119468a46a188be1fc234bc409121d19b60c581a08cd70a8c634433d863e0cf22cbc4170b2d036e01f80da8cc3088c04188ca8cbf07d46cc465d86b237ca320c3e706a911ae222846b086118e600f89a0823b01ec015801f1d3e047230fc2d51d15184e011867c8c13009c41545fb874e008c23445b389661fda2d1c24501ed0b9615682e48b0323f4108457b8a860d5c2e28da68933179c2f584991b25157601e847f1b9a07dc0a6850b103515660658d808a470204439825f0a4d137e15b8d0a8307137c11781828a1b0a3c35f40978062025a282cd6d00a513762278d2e89b700c468d44c7835e22aa129c54504a502560118094817b007405e44a180fa380224ec2d70c3d124e01a88bc890701f43964135808604d2237c55f199511a608185b288a7040c356419f80fe067a223c0171239060e024818282570d64095441d80621a5a20ac10504ed068e08681a280c30d64030440f805e34e2204c109088d101e00c853287ff12243b741f7807207da1fec5631ca5076e2a281da87770b2429143b38a8a36ea1ccc50d13d10cfe01e846e867315a42bd432f820a0eca196c1010ee10c6e6cb8612862b14143044309847a24c2160ce6d186d09ce244860f003509b601e8cdc84d714f457f41db80220054352824903ae15a40ed873f0a46084a133c53d14d5099601687f884bb0e9c03c84b1187509061328dc904b106962a1845a8347009c3da4161859207f20a5c41d0ab9044e01a824081e72a8c2208b7681af102c2078580816f128c61640b5850234ca052c4690dc9014e2e286491272179416982670612014c136827301ed024e280881480b3102c22940579ab20c7415c40538c92157c2c0832d1272099c18485c50bca0b4c2b885cf0c42128430e8d31108e1274290851509060c541cc814b076a029c052805300ae024c2c58e490cd5015e724842c80a7029c0f0807100a6015c0d18059016a035c0b080f309ee0ff420a80b70f8503ce42280f311b102de0d184f7082a214c45c84db022602dc19c41619096237c079c71d0d620cfa06bc7c11092237446d88d5080e19b406b40b580b202d202bc1e100e2168c20380570f921f943f387e30fbe19c406bc4f711d1015e20381a500ae1fac3f480d70fc1015e02b80b58ab226e2029c0a700a6168c3eb87dd0fb21f6c3ea81a502c1029613580a501e603dc01b8089065e036a029c1a3014e02d426380530a6615144f4414b9272171432485e505a6099c290851b09260eec191822c816b068c05384c700a60cbc72d82b90dbd014e02988cf0f76232446888b510f619c426e80b480a7136c08980530f7e234c46688b7110219b405ac31b0169014e33880530f621ee43d283ff063602e43de81a309ee1a82029c25d0582014c42e84090295131e3cf8841107620fc421883d02c3102406bc4f7098d024e31c80d70f52227444b88991126137404940d78c8217ec203866d02c223a43b4873901ae229427b889e8c831eb43d587290f5d18e640588090f2e2034407881309ee))) (q (ReplayFast.packedGroup 6 0x1bc433e8c4f11ba16cc3e4c53917811bc6029843b08a5191629f8baa8beb00c45c984530876014c44945978a722fb2238c2a90be9025e03f807b0c89016602c80970fde11c21b7c50306de0fda238c90b00b2025c59143e7803a361a0e8c031003a037c1bf81e90291016602c880c812f025c0e88ae0875f14d44ff43998a7228fa0e8c80d012f23dc04b40c79a322d2204bc09700b20eba04bc39900b2031c5008107012e00fc01a88df0112040c02c856b00ee3a6434185c903a2117c1518143027e065c0a785b507470f5c07b85271261031e04b80c707320d7404480590ad6071c3ca838903fe2c945008a931336262c0ba837f1011031e02c85b50842025c0448359099a15ac02c88df07321dbc06380771401031e01a808902063a6434186f70e2617240e8842708be0a8c25183a307420f141f387a906ce05541bd80c702790e6602c8097073202241ac89030f690e6604b88df00b215ac1cc847100b22cb402c81011402266c03b88a88733025c02c856b073211c658f84578a8e0dd21ccc0970ad61bc41f08e7107c624ec26184570f9211c41cc859688af0e1422b46f180b22c7a336c3d50476305c37882a30cd9025e04b88f780b228dc2dacd47164d025e02c8097075f022c1ac87b503d713343c8416b8b6a1d8a04bc05911ea025c01a88df020215ac6de86cb011605ac0f58b2d0cb62ca20f5ca45006a19e434c81c71b4a0f5411d81e107e202fc1bd80dd155207aa0acca490a6a292a04bc8df00b205645228b1f00f60f841d78b29047623dc02384710cba041c6ad8155070a01bc03587c303c203741e2809691ef00c408081c712ae205c1548b2d067e262a0acc8df00b22c7c50081590f6a1e4401e810719b9056602c8a4507c22ca408084db0552056459648f580ee01ec4f148df80b22c5237ac7ad12d6007c4f745b58e221bd423285b48edf10ec02987fe8b372d045a14429964a14dc595409196f614d45bc405981220162211c53916f1101e29e8b7a82e7040c21d842302e508fe01087ba80b301642fb416b820600d43018103006a08fc23282a90ec61b6c13d871102d610a2038c5390edd0166038859b11be02241ae81c70ad614e429f8bb1098a173448583ab01c2320c71e84070a9a01645e048df8b36237c03848e9831604f246fc8df01120d6448148e78a7a2f2a46fc02500ee00d4081867d0d5214e446e8b790a7e0a046218bc10876014c1cd48dd8a722ad246dc28111f123662578ad891ab14e45e148d3899a27d2468c53d1811166e46580710bee2344012853916f200d429c88a3178601ec33c86990cb62efc1ea823b1102205c6c280bf0b3626e2468c0f90202040c4858b76919f14fc5db489d8212242a2fbc5391429166e0f080390ea912f608080fb1465105e29c89d2882701dc03d89ea847f11942e4412f88ca2382038c071012328dc1cd4071811611ac2cd81c70ad601c409780431ce20f8c49d84a303d608fc20983ad082e0dcc06a8239012200b41dfc53d1375024622f8090847f15ac1ba854707c203c41cc8466825f01c445c846b00e2166c3c8812f02b2040c11f80770bed08fe29c8a5d0c062a12097c3e1020614e409781598a8e220a097c07b025e22045c788a3181904be4d788a313b101c6235889d0116166c08181c70ad600f40ac8e7107c6123449d84a3097a1ea41aa83bf082e0dcc23380d508be062c0978239047e01c40f081fd06923a9c6d982db0122001c0b886b30e1a3062048c091039912f61f1803d070a11c41b9415988d622740ac84bd0f520e6a466c539116d0e6e29c853d1779056623581c7007a022c2b58521070a0e6c0ac48cb8a7229a20acc06b00da056449681fc902f01ec40b48c9807a11c40aa87d8917b14fc53748b9805a00c44ba48b7804a285245ac53d14fd22ae6bc8b98915300b430148a7805a26ca451c07b1145229629e8b988b37166c37948a38062180a450c0251425227e03d882a913b0f7c2618c82913714e45c446f38a722ec2301c6830ec5166e379846b0a561314221446b8a722e5a02cc52b08d6016428986030b3511ce239845d88ba10c244cc10b1215225e29c8be6912714fc5ce488f8552136a440c1e315422b6a43dc53d17151bce43d883718aa1bcc440888d8a7229ea440c88306b215ac29985c50a7230045c48bff055224bc0808c411a7921ee2b58359195e20dc43d83e10a7e300a43dc3590ad632bc29f8be290cb00e432e4863810e093c71d44838476120a42ec4a30885214e226805288eb042c23a484b8106314a424c23b0b2902de34e80b705fd199e03c89fa840f0114124856907661b7470a8667040d211e30f820484170bb4105484588ca155a421c2011a12091c04382ab056214920fac24503e902de22f80b687db064415b804507da37343ea850b1b1d21062e6880a8dbf12c461c436586ca387a28dcce91aae30e225dc6df0d49112e25d844a8997172c28d8515099611aa416c10501fe2a1a2aec087120511f6023847f105a1574206847d02a220fe40d8916907b020c67543939d320e4a2aec47f008e20b42ae8e5c8dcb09f43e841238246068465685070dc920ee08284650ab61c2c70f4009879a00220d9c1b31a650f7665c8479008e0f741bb8cad1ba20e3a40ac5c71b45204e23c86c0901f011c393480d8a722bf2405c04708f2) (q (ReplayFast.packedGroup 6 0x7340598e5b10a9048e02c80e302022dd2027c0e30202023c027805902c6078c5ba812308d621042a18b7c82c70d6c0b1834d10b5058e0b181011362040443c812282c704044d6412380f600c411d83d31b4a1b2c34d8c330182058c4a140e3811e01ec018804f00b2174c07184ad006219d460e81e503c6073c09141e5806212b40188675183a14344e589cf03ca073c32d89d082470da409140e38ba601ec018808f009e17341ad84c71102038c6498675183a078c0e7853912be3032071c03100f619d460e81e3039e220429c80e2898f01ec0188675183a18342f985bd038e131c0e7895f13bd17ce03d80310cea3074415892f0be5183603d80310cea30744e281e5113e073c4e3865b1391174e02780590ba601ec01884ad16e9174e027835b0c1a2dcc1a685d28c1b023c44a42cb859610d22f9c5cd06b627140d489d88ba701ec4408539171d1436440882b1395044e6d281130d96117c61984390946250a091c9b511022ea2047c04f011e048c027850d011d038e0718bea8a1b0f24235444b97ca214c5f441b38cea307415481b3039d023e027808f004e009401c835b0e4e27ca047c44b0846040403d8031009e12b404740e386b612bc5f3408f80f604044138287006219f435487030b9a0d6c01c87270a1a11ec6ed8417087210ec251894301c62b0c0478a208a1b1734286853917d630342dec54310811436415894310ba2faa143c0310cea3074154892f039e14f469981e505020a1c5608ad30af62b52256c3cf0a35112e211804f00b2112c28680250246012c256450d80b2013c211844b020201ec09180310cea307402c83c9087a196c252444b873a040403d803108961fcc268841711bd134629c8ac511b62fd2225c10100f60d6c01c87270896105c25284ab8a8e2102252cbdd10562f6a225c07b020200c433a8c1d0cfa1aa42e688f7087a11e442084350a8610ec512808f158d10f65ef890317b5105e1ad84ae873b009c55841238b9a396c09143318a7201645d2412386ba0d6c0e381f7099a068434b845f02460a8c198433f972e14dc5ce40e3807a038c23b833f073a10d21e4c03d0b9a110c23c814d06d6130440d436b88f207da0d8c5cd0895064e23281b10e85013e46581930042013c20b836b009e064c01380250006284c559808319d62e541e48bb91762079421e865b176910f624980dd0072053460f866c87930094509800500020aa44018070870312bc600436b96ee013e0c980590de200840138025000a0004407804f079e12cc0d58c6718c2117c19c836b0cb627021b5c65b143a2af40418039029a07dc65684cd064e206c19d84010f0d0ce62b68a19157226f45e8825f01062014656404f901e00840138025000a28444da8ab10ada097c027833906d3196c5d64339804a284419c825f004e2ac401089b5127a2504002800108ca0aa40d885d3183210ec25184ab094a13445d585bd06d610f436983c918421d0439083690be61be4306838089a3143447784d0809f020c1ae83f317520f5411d804f175a00e40a684cd100a19cc3be480f80022dd41e784b30356318449c8b808de3064c43d86f108d6150c1ab84b300420094449880f10b220f2407c3570042009c01281b11832117c407854306ae00f400d840d07d6020c4f9814d107d20f650e883d1381203e407896e912726ac41e8a0c8fdb01343f680f683631c4c36d870b183a00040e781b11af51bc6378819290f7064c01086f10356225c43d808319d611c243dc02512611bc602c889300421bc40418ceb0a72272a378c0250a72288a2cbc2a9100512b65c98a11107a26d2238c53913ad06ae04e86fb183a06d46d2419388e22234238887b0de206ac02c84710b2e239432d842b0aae121c01a867518de3a6439b8703079e14e429e8bfd0476250c2c980bf095a129c0c946f188e21bc443dc10111351bc60d5805908e2239401a8675183a2ee4378803510f6073c29e81e517f51bc60d5803508e201644728675183a19f436b86f118b6073c15482db03ca141469e8bfe8de3226c238c1ab08e2016448e8539116a00d43784805806a0a8c15782b5100a086610c80f688e306ac23e84709273196c5be44718206016423887f30cb6237a3f9c03500f619d463783d504762204415895719d203043f989ca88e32dd42388bac8fe70a8c22f8747831639ca238c1030e961d1c232847088fb040c25987f2835706ac23e8c55126b0d5c407433386ae0cca378c53f08a61aec54141ab919611f402c807b0de222940418ceb126a01ec01885391b7a1b6429e8357180a06ac49c45a58552169462d46f180b211f423589550a721bc429f8bc08de300c4378495586ae01ec0188dbd0db2040c272853905b62e1c61f8c5b17e605f45fa4939971a301c2de84af181124d608180310d0a1c0c04e88810a7a2732498c539144d247629c8a78922314fc5f98bf9120707940e748f790562e1c4978bf491bf14e45f848938a722f6a23ec05908fa01c444988a98a7a285a449c26700622fbc2fa85391779202629f8bc88beb0e9c234447d8de6016404b810308fa284450789e70fee0d5c01886d90d0a1c0c04e8a190de212bc50d8a0d0b7a287223ec8cb0206016404b80310eee1a1436587030bea1f7c04e86f1101214fc5e08b7f179e07942a1847d039e2f52404c0310206) (ReplayFast.packedGroup 6 0x1cd41e9866d01c51b465de86a98092152c6cb82210ac61aa46b588c08d53012411082490fe21a9206bc0d714a11a760f088fe8be71b045ae43838a8e172c40540d78d3a17345ae86a9005200ac42085290d3611e408584430892269c26085f306aa14d41c18b5f06e6192406b46a990721a745ae807d0d0a1c0c3508d0d0d521b0629a8b5e8d5319245b080e3074a36c2350c69b16b91a765a98b5d0d361a742a18b6716c20f4c6778aea8d3b171c1ab85351b462d7a34dc53716c51a5e29c8b5c8ce3396c32b466d8aea163a306c1011145047607e811c8a1b230c28641d180ea07422f9c5151191176e018881688e7172c23945d985aa1d4a1d1c0870745032e08380ca89f7011c3ea430f89f60c3a2e9c5cb126d16f6081882c8b67158c2ec45ad86b61efa217c35b085d165603c871c8af70d6c68b41a1820e06822adc55f197d05f61ab817c833f040c0cf438b80c20e2a291c5491951013e0d7804e80af0b1c02b450d820e245a141c283072211e40858b5d0a960c5c461890107ea04dc48b80cc89e304043fc42838a8611e4085880b0d82172c141845b808e0fac2a1845b0bb6081c03387d885070a0c58844bb8092150c25d44d185ce1d6467844c780fe12b625b8c38894f14fc5eb44a58a7a2f32243c543190d112e53483d3177d0a0e29f8b70849b150c403412380fe040c09141ab809e0164590810703560a0c12681928507013c0c9828301f22b8458f8b29096608fc37f8d19189e1dbc2134283809e06ac0c9828315c22c7c2ad846508950a0e00c84af0505112e3858742887b156c4ad4283809e2cb2126c0f9009e2b842598537165623145968d1903f7013c02c876f0a0a109c16d890c8357013c58a4193809e2c8a08dc1091849013e29c811b004200940d5804f17620d6c1268bb1004e042455a411b8a7201645d2811b005214e40d5804f17620d6c0438c628237046c0c985390846013c3fc810100fe07ec08480b3050623e429f8487087a3032141c11b03f604240c987f900fe108c08080b30d061b643658539009e0a0c2b680870b4a2f0c21ec47b05fe196c605411b83f6064c29c8423009e1fe4080807f0d06003436586d90d4e10f4059844b11f200fc69982a3090e2b5408d8c0c890f1a0c36c88eb0669046e23d8ddb027e10ec08d444b86b60a0456a856d010e169446c443d821607ea0c9c5390846013c0c981fb0ff214fc21e807f020206cc08485cd008624dc607885311a110f629f844b0ae222920c9c1930b9a14e4211804f0ff2040403f86830d961b6421e828111f200fc085846b126e2f0a21ec5cd158215b404385a500862b6446289368703021c43941938a72108c0d58be1159a03f414087f906ae01fc47c8192866305541c341fb8a7207ea09ac3570269093650a8c27137107ee5d881ab8ff207ec19881ab0a7200d43e9802708a610ec25241fb8ff2108c19881ab0a721f4c14084b30a7e2e5c1cd8bc1118a014c4b2843b0f6d06ae211804f087a0e0429c8021004e22dc55a89b9006e039c0438105029a16c4034837b03c224b412681ab17860abc1678cad03f6049a1c0c04f087a14e41c0443d866210f401a8539094a10ec24344a58a7e0e6c0298bc0890f114c3fc443d8a722e5c0278403808633f21c0c8b7185e2e5a1b4c4b30ff1032e0658cea866f01fc74c87370dee00d41e68393183630e46c2840309e2129c24383370ce2163a1a6c027187107ee22f81fa8673139c22a428781f62a920e6c077142106ae12f88ef0a45064e4188c0082c7157c6528cbf074a16b439d404f8ff2013c085804f00b20d34143833902c6009c29c888882c70ce40138163094a0f3c0108027004a00d407c84b30356064c633845f03990ce60b1803500fe006407c8e990e060ce429c8a7b02ee08fc2328380867303e40b18019002a11f419c416386d2296401387a7079e009c01a84b3035631840b1436986d2223407c807f006a3a643818019096608fc097853907032a042578a8486d3226c07c836900fe3a6437b80190b122df425788d4850f232c143802700b2013c1a68381087a129629c87c6887b14e40d58021004e0094000801901f20054368888b095e234c45882a9100614f43824381850e009c3fd804e850f232c02c804f069a006407c8015087a0a1c19cc53900621b9c36c86cb06722ff42b685a507010a1e29c803101f201fc3428703013a1b9c36c86cb00322efc2b284af050e043407c80150b4a22c2143c07f00621a14389828715b22fac2d988d10af6303a21ec89b009e01641a6836901f201fc01886850e2614e407c87150b662e145c78b910a8622121b4c0f900fe00c43428703013a20ac3fa434d86d20d345ba891d006a006400880f900f610f446f84af020e134221ec03500f619e434c850d102e0f5411d81e11d561d5405f434d869a0da601385390f990d365ba891d003203e4018807b0d061b2c1a688df095e10f42a1888512210d36018807b0d061b2c2c588f71062129219cc0310dce1cd411d83d30b2908fe1e68aac83cb0f3461c41cd82c6006407c8339095e041c55e416380321c1c25788be82471a143818aac81c70f4c65d404f809e232a059c3cd0a35023e34e86a105fd013e027808f047d013e04781c701c6040402787bb03c6048c0ff835d00620e2443e892b0dda1bdc348868700be))))) (q (q (q (ReplayFast.packedGroup 6 0x28608580571642015c5ba849f00ae028448e805706ae2d6402380310ba6006c3fc8bad00e604040d940a180420e744da80cb0141127e02b8b210a96015c4098644888728440128b20826f04dc55a436b8a6e2f3a061c40d0df2397202bc0c30956015a0c1c9f1003a2612090c6f50f5a0084013896880af015c1b581210d02030c2e684790216210422181830a86128c1fa849f0ea728640118ab88e8328540118ab48e7728740118abc87eb2a7c0118a0a8243030c42f80570242030c1b583f5187a013c01e842106ae1fbc3934559965a009c55e436b82420dac2ac4721978614dc5ea43f587ea030a2acc0c30b9a15642a58dac8ab302840904383961a009450541218186015c090894d10be0cb2090c0c3070604242e684790306048223bc4d516bd11ce29b8a148707015c3c881091269030e1c180c288b7269c00f8a9e865b1aac6ad4311965e00844e140c380ae0d5c08580470036030c188845b06d6020c340431181860d5c02b80470216006c041867081870d5c023810b0036020c02b845b06220d5c023810b003611e40618a0d0046156455140c3865a36fc1ab80470216006c23c80050002030c23b8023142a11cc50e44cf8a6a1e0223bc00500022af455a847385521c6c29a8abe86d736fc23c836b099e32b2196cdbf06ae011c085801b065a008c0418a0a865b36fc2398b5c8623011c0858479065a152c23b8310865b0d5c02b80470216006c3908083000a000c00084cb0a16195c154832d0e6f265400e89fa8e430d5c02b80470216006c041871d934e0074505445b86ae015c023810b00361c7422d80a10106068e3ce81a313e50286085847906ae028222dc39108b502861b58cad05fe27e4050471d86ae015c023810b0036020c3c846a99a7e2c32340c9e7004628d2338c9e7003a25d2196c2e7096e316c33b832d0db202e46198cf08caf26ac00e8a0c8bfb2f2c29a8bc28bc708841b6450b9386007450f44ed8b8e11344b344cb9382007450e44c1937610d629d89be87bb266429a8996836b001400082a9036a06e466381ce81af0b9c06b43338b5a16d206bc4b706590336154871a80af0e0c06b83330996071c06680570981033606684c107ba29c42e38479021610d417f8813019a0ccc26580d714b228d415480fd04421fa401689751b8607142f18de8898303344a243dd819a1262199c0cd07ba0ccc2e3849887bb150c40983dc893329bc243c53714d10f7606683c99afa1e4c53f41a78a8e069a02bc5cd08f2042c023844309821f6452a81210bfa157c2e6864900ae19c2090c10b0b9a110c260804708f21f6421a83c90241015e02b8498824304840a7812d838638340e240cd870604b406b83dd072203345be43dd87ba0e4409680d7090e033624f84a3019a14ac221449f847600c44a1841d0df6062c60e8ce50cad121e0808b0087bb132c096807d01ae00c437386cb07ba00c403e86790d321a0435482a30316195a1eec71d17a10e3e60e892e86db35f43cb412d86da150c409812d0e0908be3ec849f11fe019c1c7412d825a171c243412d8a8608bc07c810101fa11e402383eb1512142c3ec812d07b9133e2678d428867088426a84ed07f908be06b84cb0e4201f401886850e06150c0238cb9078a30e465d84a3074a10cc117881d09d236c2390c0d7099600c437386cb00fa1c845ea853b17951c86018871d91f235cc0e7471585521fa22bac5750b251c1e2b4857a8e0b2dfc29b8b788da32dfc29d8b7a86db0d5c1b646a980fa00c41e988208cdb239c596448786ae121a32cc17d018f34a41cd80c68b3f2de429c8b148997132c4658a448a6701e44f1450d9b4e099a265c38d01ae132c28685430a72171c22184a309062ca2286c5c706ae1bb2265c38d01ae132c2a185c70886128c2418bbe8997204c1c6c42906a314fc3e4428385ce29ca066c4790216230c0668cb882771e7c4048b26826f14dc55d40d786a20fd406b80f906a201242a58391099611e4409865919720a0c09b813b093e142c1c68dbf0d51142e23c850c826f04dc28583b303350a0e1a8854b0505132e1a880d70a96196423c8101009203e43fc886d1cba145424f87d88507196423c80d7009203e4141886d08ef397424f8dd1045e04ec3eb843286a32d4c06b80fd06a211ce23c869b05fe2a7a1a8c0d702022bba06bc0d706a20fd61fa85350a960d5c434854b06ae173464c879287eb152c1ab85cd193221a46be8bbc86a3035c1c8866d06a20a0c1c8854b0b960d5c37683518092152c23b840d062221b41a884cb071d0d462a585cb06ae012429987bd021211dc20683510b3e0fd448084728cdb035c33686d10de2152c2bd85630f1d1bc629b8a6e8da329a4336c66d0056035c2a586d10de2204c4368537137d1be628a83f48de3152c40985370a722caa22dc54b197211e4461810b08b603361fa89010a16143406646d18a960a0c43689b88d5314dc29c8b188cdb035c2a5866d10261b4435485350de214dc60946f180fa1a1438184bb0a6e30441e98cf116151b462a583570da2171c376cda31a311b4636885390a6e2d42253c4a7165d1b4603e86850e0612ec37683d30da11bb629b853916991b4667887f88cdb01f434287030dce035c2a582830da215ec2b18569177a19b45df46d18da201f434287030dce19b425d8bbe8cdb) (q (ReplayFast.packedGroup 6 0x8041c880670f2e04143dd802d053214e429e8079045e28521bbc07d0056081e3f18c38840320e41c880670a960d5c1a8820110d2081a100c39100ce080429c834d0be21e7c3fc434d87360d4468385ac85c700ac3734299836a06ca105c56d109d0806024854b109e080412380870ada399c36e834b04d2082a0bfc62902fe05ba051c0a300ce2bc2071c92f191a038a141c0710b3509ce0618b44845f2f0c2cb8bbc81871a0c36586d90b49019e06180a30ff2015c57d810506ae1e2c30788ff045e0a8c1548b0500ce0fba117c1a10fd200c451e41958a4e0e02061c0c301462baa0b6c86916cd030e0518dbf0ff1019e0338e128147028c0618b74819700c42be8d731a65030e0b680a301860d5c2a38859175e032c5588599175605f43be40c3814605b40ca8bad0fbe2c84154835704e62eac1178543018629940d0877c845f370c01e835710d22ebc2d0845f0efa0de41bb840d0ac60684307822f08660fac6b5427381461d120cac0a30fbe06520fdc17d17dd06565ac8dbf164105b60518057174504661228e6681470464051835704e6167c08cc0a3026a07ec08c80a306ae36fc66f81a10be60a0c294854708320d5c30381a1010e040405885fd0dea13340b686d918b60a64173847882db12cc080807f0d6e30cc388819f072a2ab460c842707f6135c1d383d1090a252c55b851118b205d434782e3032a05b214ccc5b1af60b6c13e838119ce38bc14c4283896601fc693834d050510665df8535178d0a0e3af8479049b0b9c31541fb8232028c043824d020200f4141854710720e3406381fb0a72013c5e18aab0b5907ee259810100ae0d5c59682a9099a07ec2d682e704f61b3c6fd428382020d5c40386db071a031c41c886902fa16b41738c5b0ba509363c680c68233028c1ab81190f2e06863078cde8233015c3d540a3823209340d080a314b236fc5a9828316fa150c0188b79020601fc01e804b0a6e201c5bf86850c1e33dc3c388928507027437d8c1d08ed093605180908343028c02b8b7682cb0b6c60e876702d1028e051824d0342046401e83570506151c20c8d23093205ec0b24419807a04640d0824d01460a0c225803d0a8e348c01881010c1e23fc3f480670546384a0b2c16511c623fc110856305de10646f8444b8a8e0d5c0b284b3020201fc5b382e7100e1ae436d817104f6062c151860f09f50a0e22584bb14e229a4080803d099e150c29b880714de1b6c686828318b5133e22584bb14e212cc01e82211b860bbc13e8d7b0daa1b6c24c875b100e37a431d86490c4a29ca25dc44b007a00c425d8543100e209c1c784d50e7633dc390438f8db61a1c1c744bb806204042678703013a12ea267c03102021a1c23b84bb8e2a2f4223bc69d1b49112e01e8a5108962d842a185710966201c35c86a11a1a11dc5b38cf714160b9c62c8a9e889712cc0808591013a2d9c37f86a1189e359402940a381462514225835718f60db2225c547069a12ec29a8bc5089633ba25dcbc70b222f32051c24d034204644a2803d0be600c40518543100e1a1c36d85fd071f22ec0e740a3807a17cc018810100fe0d5c1c784bb0a520db42fe82a902c21c6c30380a3099d12ee08088070bfa1a1c36d892f18b60b9c5e9438f8be600c4080807f06ae0db42fe82a902c21c6c051885f099d028e14a80a309990d361ab886906d909360d0811900ae2d6c02b8bb114ce0d5c1268bb9069a2ed41c78bb302f6120e29b8bb6871f015c6b7434d8a8e015c1ab83d30a6a2ecc0b28cef1775093602b8a670062040415487e90f5506866df811980ae0e3c59984bb0b3e0d34081807f007a06845978a45161a0b9c1268b2d0a8e37340658807078a2a4c36d88271a9e04642ee424d85ce040c2418c5b16521b6c12641a1834216b46e683c519dd0686465834d0f4e150c081807f007a201c35c86db0b5a0b9c320817104f60a040c582a303422af43d68a9e869b01fc02b8bbb1646299c5bb8b5b020200c43d68bb91b9a032c1e2834d15651eb60da831689770e3c3d68b2f162a29141f684bb0b222ca23d6c3ed071e167c25d87a78b5a17c429c879f94d216461e98cee871f0e3c2a383570b210e3e3cb859f06ae0e3c2a18591818e36741c6438f8b222cb45228b29071a031c04e8d070df60e3c5864591809e1a5c2c8838c8f2f015c38fcbb10a722c8a06bc07f01ad1906080864080af0d5c085871f00ad1e4e29a8afc8f0f008c55147458a6e2e92333c07f0ccd1ce65f78b2084e7021c13980908b0b021c10f80e70b091cbe6bb8a168df32a6464f45f18be22efa37ac7391429133e26787408d8f006c08481a28bff09c46f4436b86d62efa2f8c5391651174e46a8b2c8b5b174c59745919a0e031a02bc10b008e337402b431f811615bc3ae8db3063e17fc47e4479978a14d45e6405780ae1bd218bc10105ce1be2050cba70a762eaa02bc0a100ae2eb402b83570b96151c6d1877c814302842a185690af61e1a050c0570142030e5ba8ba517520aa411d892f0d8e1b2439787450be21642050c0a100ae2d643c380570b5a1df2050c057014211e45ac854b10da01242a580c3062d1e1e02b87588efb2e9429a8ba68eb32e943aac53717551be60188a388deb015c53245d38a722f12255c6db04f50286085810f0141127e29f8c14873b0a0403d82e710c1) (ReplayFast.packedGroup 6 0x4cc70546bd97422ebc5e98ca317b1073603f81cc8d3f1bcc028c05116611a3e5c18b8100122dd2343c52d0a5e210a33fc2d7059a367a32fc24718ba0a8c245878d0a96010415086db100e2fba31ec63d108614bc04e463d8a5a0272216c2cf0ed63162167c2810c810a861408414840b0b3c102842d054209c42ad462787a600c409143798b160de22d3c10b0d0d0de62d3858f0c4e028c1bc8059161a197c05146278c7a163c313832d148a266c3cb866b85661fe2313c58f06f219ac31342c18092152c16082711ad519ae309865f851210a231ec58f06f215b442787970c7a0cb43fc80c70ede114c586802d133518f62b6884f0c4f2c84311c0591619184e59a85350a6e2cdc6838b3a8b4f002c27f437980160de427fc057163d0de62cf858f06f2028c34f8ae109fe2cbc2d38b23152629142cc82e7161a2cac11d80310cee0aa42b58b2c8b4f2b84597858f06f200f4051854b0916147c11c83c5164614ce17384b50e6113fe570858f06f2028c34f83e30ade320c22b884f09462cbc5868b2d05ce29da1bccb1506f2163c34f84ff0ff21e5c299832d148a266c1598117152914ce4d18533149e0acc59f44ff89fe2c8a04dc07b003e05d406f8c591052026a27fc3790b1e1a7c5978ae1065a169c27f899b022e29122d3c2e7096a15bc045848b0c0208e41e28730822f01ec17384b5005620bc6de867d0e261b6435a81171a0113fe5188a8f09fe176a1bccb15165e163c021869f061e2b8c3fc82e70f2e0cb42d38b2100fe266c586802d0cfa114c103843b06f21ffa2d3c2e70086152c4278d09054609ec36d88070df10c3e021856f07c624ec1878daa82df3164648862a822f05bc08b86408b1f002c58f4573961a28043bb8a448ad7151c640425b8056096a2a9c0750c05154611c83c504b50dde25883768a67184c4d1446d86b602721f8c11702dd002e0058b28866f065c176400b8016014421087ef066e2c84001800106b60e3405b81a310960cb219bc35b01160cdc00886c7164a249c68c433799ba022452283371a8e2c9c49381a30c461e4219bcb15165a06740228b0c85e7040419b400b80a2002c58a8ae10202226459083cd15c201fc21087ef0a360bcc0198a4485e72b8403f810b0a3600d40178b0d13360d8c2da400b80162cbc58a83cd19de2b82178c55705e230e20c8c07d0a65002e59083f100a2002c2e58191148a2b84019840d05e615245868b250aa6176a0c8c0511a8e0644593400b80160fc63738b148017002c590835d08da2c545968a4507aa067458685df140201d40d683f10e6a163c2a88b2488db01440c8c38d0216022c1ad85c7102a1af425c84bf08da0faa005c00b162a2cbc5938ae1148a0b9c3a583d50e6a1d7c0c8400b80a2002c044c35b02160222291c08304be169c43982eb0cbd09062b7824089bf249c06344a191ea1e8c4fb4241844e0ed465582411985109e1708c831c7a39341fb441d9b56320a1b3c1050e3501465948b1500a20d9c597841d16422c8c07c8ae1047e12cc08386ff189e1b3c213441d86ce2cbc00c856b0d1e016458680f915c2041c2da8a371402068c59280770dba0f44522836313350d9e59180f906ce2c841e684b100122b8459682e7047e01fc08386ff1a9e31947524367964616d42b1801901f22b8425a82e7020e32245498b2d0b322cac0a08927161a025450043638ada0b0c12382eb19420e8a0c8c6270ae6163a060c01d140502760208cbc80a31d140608b230d3a2c841e68363148a00cc03e87f9013a048c259871508be1bec6108c1d06ce0644586841d188a36940c582a300a239cc4cd41918066064426f8239031612821b1cb21079a021c01f86e3161a00d429187f900fe048c2598aad0e2a1bec37f845f1842307436b83670c7a0b6c439823906c6154c592463d8cfe19ac13d452396420f3459784b10ff20b9c03f8aad1a9e1bfc632838c84cb01e400e8c388223152415b81910a46011452b88470ce50306591808b06b21d140828111148a00cc1ea826510ca133450081a300ea1b7433c845f0d3218f4586823b09b6030415187468c7b0d6438742659336099452283d5006604142b7835906ba064411c81410276177c12d8a00868315bc04583410696096470b425b80ea096a264c4fd0c7a13223a2c74516462cb43cf8b21079a13d4570479f80b22c340228cdc8ecf0f34091474596461a743478b2f124a2b820b5c03502d51c6e25a82e7191105ae082856f011605aa2b5c0590ad639ac5864715896630b2387c38d191e16d20cec92f033a133a236c44508d9188e0a6803908f61a1c0fb84bf103510e631184388dcf040457046dd80660f5467446cf8ede031a26fc45f09be1a3a044c08918511a7e2888b1701fe2a4234ecd2b16450996586899b148a0994592468f96461194596468788f6312a31dc2a3127d096e00e825a8c4b13d43fc4613803e2a721edc08907b622b22eec01d07a1166e3878d008b2f04040828ae488ef0b9c23b459185ce12d462c451181fa041454b44fb98fe3402267c3d5109112ee1ea869e889701dc225447980ee184a23bc4b512c5112e25a812e8867008c3bb440d87aa01ec6c243ed86ce0dfc4cd43eb8ac202241ed87a9073d09961ea823b04c90f46017837f11650e5641c83ed045d0e061a6883886f314ac41a422f91aa))) (q (ReplayFast.packedGroup 6 0x7945e981010e461b7422f824d05070bfc253424d8066022c2b7835917ae2eec0a086b117b107962b7808b020200cc3918359113a14e47358190837714e40c8cbc30d622ec20c2c6b1138106065e08d87137d0156355805511b9056e1e78cf080ab0154033815b03020e64033835d00fe247429c82670bbe104a0c0c07b101905e625b8c5882b7056405580fd0cfa1b5c167839882b303f4019839d0ff10486019802f1301015602a85ac822f0a0407e8d3304f20a8c16d81dd1b66078410a81ba80ab1aac02a40b580fe12cc0f2405580aa232a055c02f12e901562788067006601542a281d70d4a005c039808b054606b43fc86d91a7a02d40558d1310d22b42055c6d91a7a11f44348ac880ab1fe4090806700f61c8c37b8055030a14ac055810b1132060422f82cb1aa2140420087d9068629540ad40ab959e26240ac8acc80ab019c3a586d900f60484019835d0502015429f853904f20b6c0558179022e042c12641178322233a02ac2810e961b64361807b006615b4699827905460b6c0ee811703c2005402a81ba849b146c3ef41918a0a0a0a055c5490a5a0bdc1228555050602ac5ff41859a262aca0c0c7330dba2b1a090c0670ff215b43918185024215240c082db084211f4322850517dd0606019808b0d622352090c18505b61d2c36c86c30e461bdc2b6818108fa0644563853f0976048415b8aca83230f6c15082150546084400a81168303061416d874b0db21b0c39186f700f600cc2b6808b1b6614fc358821507b6048415b8180830b1d2c36c87230dee01ec3e8827b187e0a0415181210a92060425d846515aa0f444c6418195b22b744c7815987aa361a090c56d022e006473588690dd612ec56f411783be19cc30f815b0a2a125448a411586b60f7a033c18500ce2c7a060c08303ad019e0c28b15030a019c05183e103220952033c18500ce030404184d3022a29341bc818102b104560c280c10106134c3fc8797024201241ab8cd5020a0de416182c5022e2682060c115018206460838250824306140338b2e8183061409080c10f2e04141f080490d4a0b8c15187f9148e280c4ce82e70056352c48440c180ae06142cb8121030a03043cb819106ca1d7c258824d0ff103060908115021a061402484a1069a1e5c523899d01821fe4015882f0d0619f43e28380869b01242a5848b0a3e08e41e28367148a152c024851f078a122c11c8057069a281c502853313ed0d9e02b899f134214cc4c8412180ae06140338a4f168e28244d18121169e0f8459f802b003a04140248d0f03c21fe404c866f02ed048602b8b47020a007402b8b47069a19ac59f4115830a045405183e104a9045602b81850a220de403380490a960484216879706ee0b8c08a4365896230cc3888365072d0b8e3cb80490a961a9415183670ff1045603381850a96012402b83790a220484216879706ee06445278a09153a268c01580df05c619d436c86930f2e012468786a503c20a8c3fc805b082a04542294377969e29341bb89a0885b048402b81850a22019c21683e10f2e2cfc5238a95133a045c3fc442d80ae14441bc8b39149a26841a68a06872b1ad436b8394877712d4173842c83af15a41248d0f0d4a075c1dd82128303020c2b18309044e13940c0864287d7171c21c8d9482e701ec33c86b3096a0ea40b98c70830b061423543df821233e21ecc1db19b90ea603d859a830b06142cf434d805601242a5834c830b06144654395989e0d8a1c0c7130db21ad41b1c10505ce12d467f836304f506160c28380813300ac04c4381838e0e543ef43638c7605c204cc0750131061602b83630de614f41f082c10702152c024851f07be0f64245823d048a0f840c28bc68703152c024851f078a122c11c81c70a720e042998afc830b061430883550f5203dc328851886c7015c37987bb020a122c11c854b0092147c1e2825b09be17da1a6c48b0aa2147a04cc0df0291019e2cf80670132076c0838254858b0de431c82c280cf026458f8a45058a1e5c033835700920b1439387910092152c3fc899b105e201c30940c181822672161c379153509b629a8a7c81330264235411d88820472128c26d0145082e07d8aa2840b0f34010802f0a3504ce020810b08da0102074c05708d501464e18bd3005e02da020c0410416014204cc621069901c6074868a80a301041d4813300a201c404c88ce80e304cc1d48070826701042b68251018e04cc596853f17aa02661b1809882672b5c02080c708ca04cc1b187f90752002c1f58099848e15b416182eb074619fc421852b01320812099c04106c60ea4005853f0f9204cc1024099851e02621f5c0b1038e14fc29c8bf318621de2102c2470ada0b0c17583a30cfe021c421852b1c2e192469b85e7040a367a1f4c021136d01c6038805087b70a0447982a0840300844da413380a6113c22883eb09860f6a020c0410f2e0ea434f80418266152c68482a30082200431e80f90ff20fa4371878d080e152c40081c70402197c3e543e996422c545978367900e0b9c255425586f22ca2099c133075209545b98b7d0dc61a3a12ac13306ce2b5c1f48255075217c212ac2550ff10fa61d487df00150d9e1d48133160e1b8c35e425585ce12d43808352826704cc2d6846b0b3e15bc128880d06ce2352099c63d0b1e010412a8e2b07d2) (q (ReplayFast.packedGroup 6 0x6ee0d7822e826703ec23c41178a1e001206bc133000902f61c880a28083010400240bb89ce0f0a02dca45022e2c8c0dd805b163e02ec12a80d700b202ec59487f91642016405180bd0c4d035e05d825506ae035c0e48b210116133405e41c9800a045c06b8b210d3a00c40e4805f162a2cb42b987628393196421440d7822e02ec1c880a3017a01f40188b2904760f4c06b869d0dbd035e1c880a3163a268c082825b00be282205dc3e116420f842148117014602ec19680bd80be1e4205dc07d0ad2150c1ab80310d3a1fdc34286cb0db216d40bd87f9100e167c596800f0b49017e1ab804719a9017608183a880b7045c59181bb00b6017402f8b1b079e189202fc105079e00cc1b48b6f1659017608b842900b6017432d800a80bb167c02e8b2d020a0f3c1c8803315c62dba02ec00b0ad215042e1810500fa0f3c0198b2f164a1bbc25880ab1a9e3464376845f072e10ec00b86fb0dfe30cc41a8c210e9e0b6c1f682a309ca32b43da405b80b60164590405b80ba167c02d816b16590176590800b025610a202dcb3f167a119415485a10ff1003622f82a30066003434886790d32037c02d835f00be01740e4814511d202ea02dc2a300ea0074006869101be096c05e81c9031632cc02d40b980620b9c26880d7017219da0ebc56d0fd9045e02b8b1f000a045c311811700160d6c2578005022e00cc21087f900f6167c0808b0d165a2c8415483cf0b6a1fbc401851b0852023c3da4117822e172c005835b1909045e0dd8b15165a2cbc2da835b022e2c844938ae1140201d4045831703d61e7208bc3cf022e0aa454980fd09a21fe20ddc0051619058e28b83c2823b01dc51e40b5801225da033c07b096a2382002c59f00ce00145224067816a019c002800b066610a208bc08f071902d600280b500ce002c597869d1646045c59086cd0eea2cb208bc067000a02d408b800b07b200ec3c88dcb018d045e59780ab022e2c82055c0330155045e005804507b102d603380050016074c05a80670066001400587f912322c8c59083cf09662dbc08ac65b165902d60338005001615141ac80c71b3a10a2028c28502390016465842300a202d4002835b08420454013803b0f9e1c9a08ac8cd016900160dd80b500a2019c00286f30fbe009c2d686ef0d9a117c29c88d5022a2ad2002c0c700ce014405a81bb022e372c0dd806700a202d408b81d7018e019c02880b50376045c00280030002077c1e781e5176a089c655823902c6233a0f2c067016a01441e7855f000a00041138cab04be372411e87f901ee12cc6308c670ab2117c1558cac83bf2e8c5d48bad07aa1194392843b00a619120ebc5490a45045e450802503ae110c1e780050002077c50e8cd3002e0f5c08b41df88ca14fc39286bb1435075e01288a8837702d4028803b00ce0d7466e81bb0bbe0e6a0ddc107034502d605a88ca835b2ddc07f8aa282b32ddc0818af0816b167c27880b4822f0c242a48116816b056405a80670fbe0d442e38191821603020acc0b500a2019c0c8803b03ae005c1a88c7b02b1064605a806703220e6c0338051016a0d442b181590e2e005c1848117044a193c6f34117855a045a0c8c54902b31f7c379884511a9045e01d81dd03ea077a05ac05100760f6405a4115856e32b205ac35900a2022c05a80f919f102d6045839b00ce014405a8115022e14e455a81590b59045e045856106ba17342628837190638f42a4850907ee0dbc22e40b581160e6c033835d0bbe15841ac8051007614e405a84cd022d02d629f8075142602d450d4117811600cc0d686850d861b6455a81170a9206420c0c07b00ea27ea0adc20b15e104c61e7815e824b040407e8a88822301fc61987111b7a0d8455640c1879e01f401982f0816b14e41ae83590ade05041cd85df11aa17c450a846500ea1b72055c07d079e1b7a028c0510b3d0156045856f0066040c232872c80a30114033805500a200840558791018226f2055c0b50ff200841008791022202ac1f44111879a13d44e08107022102d6010835d0f22177c1df405180a21fe2055c35b0b51014602880ab00f601fc48e40ab80ce014403b807b06ba279c2ef894480a3019c02880ab11960404391870302b61f7a055c05100aa019c465808b03ae0404391853f0dee02ac05a8471179e0bfc22f840f177d02d61ea86dd08be0bfc0c040ab8ade022c0eb80ab176a040417381ad0ebe12d431540ab82020b9c0d686d904f60a8c01987350e46382411c81df0a9206ea028c05114e60144055810100aa019c05a8109024a074c5364125923a08144ba40b5816a22f42e28a6d0a8a075c00b850c816b04045328975005e02d453340518156040402a8067035a1b64092813103ca08fc126805117ed09362a28706847f127c35282a31a7a2f5a0f2cbaf08fa2eea098c1010dba117c141803302022ebc05a8bba824b0404033805503ca08fc00a80830542049429f82c4824b06c417f844d08be049409886a504990b160e98bce8543019c3ef847d0de508fe08081d70a7e08fc5e782ff08be09362ab8ba8847f075c5da803317520f3c09141e580ce015429f81010dba117c01981e502120bfc0598baa83cb040439187030de608fc3ef40ab8202015403381e514e6022c2b7889d01560d64735868514ce1ac453841e58116075c02a80670a7e) (ReplayFast.packedGroup 6 0x1e1c50641a79436008c55d41a5941e008c55741979566008c509415982b232920c4c4af178d05ce1438af2813316f404c410f81fa043a0acc9330671043e0808a8a814f12f451d4099813203f407d8af481332a9c0808a8c809b029c04c804d00ae042419f40a78132029c02681090e09029e0878035014e0264026810902e6069a053c10f009a0d6c05341099122042467b84e302b105ce2d38ddb08f61fac6c84159889a0a546ec414586b63a42087c04d0212043c7168128821f071c02684ed0402071c02684ed112202641a2821705da06a205cc5bb07e6107a026c04d01431354433836c809b026405087e71b860b1444880b90442158c67b81c51be209ec0268169063a072a05cc0a11122041c0a684eb052a0db2053c08b09990286053821f19ae111c27c80a71122087c7168cd709e6135404c88670ca6215c0f68ae704be017c26a88670da20fcc04c84d510ce087c08283c901421e94184807d115e353c46b85d50af22f22053c0a7013222440838129032d029e4488099021a22e408e80a716ee299c5dd89b714262bec08080df003a0b9c33a88610f9e1a4c13e84eb038605141b840a7814e047445c809901722b9c08789ab1706283432b8a5915e205645ba8c7103d60994159845f16f60f145be84890ead043e04c80a701722b9c0e3810f0442158c67b88ff038a0b846f8410f823a22e404c81c7020e011c0d2850b0ce2043c0b986c910fe06240f081cf09950696082867d021e2f345838a1f0bea2eba087c105072a26544fd8aff03d62be205cc107021d029e05389ab141a29645b9815903a22de2053c099014e2b9c04c81c7020e02e4110856319ee23fc16581c482cb19d40b288608173041445c8099017225d44f38a7314d607ac53240b9820a047445c8099038e05cc0d2820b0a161cdc26582e705520fe405c8b928417041434282a10e0628745cf8bcb02622eb20b9c10501321cbc17c87a50db205cc39b801d05ce19042eb89be814f041c04c808b112215bc2c083ff020a029c13e82950e5e0be436c87a50c821cdc105817382e61eba184c3cf07a62e6a17cc3c90e5e1ddc178c01d09810b8e080886085c309c46b342a1820a05820b9c2e7020a00c43bb81730db21b920cbc0870aba14bc2c0821701e104a614585d9038503c629380f7032e03c2053c4eb0ade022c0a880a710320b8c2e88128814f022c2b782a105c2320c05383e50fc204a2171c08b0ade206409485c11a9a145c27e8dae859737c41388308812f025c2ca8af8857b09ec6f842a199060b8471e8e4f0a260fda13dc5bf1bc6147432a8db084ef24841b640f1810e036c351841101e109462f181c48403080c47f836c83530704131816906d9062614a887f18ee170c0c441a5852a21fc63b85c309ba259c24e82bc831304b44b382d70579052617c86890c8d03165ea84af179d018e031811f0cba366c062840481c70d5c0d440998132227407180990362217c44881890292015c5ce80570a6e2e5a0c0c4a30b4d038e07180990362217c44881890e0a0526084844d1891038e42f80990b9a0d6c0a481a5030212bc01a81c701c6069e390836d05521fa40808770834b0d6c2ae41818cce00d40c08a6d016e12620c0c109011e0db41b588ff03c2044a0a4c09910be15b42e681c7174a0524071875482930d6c2ae8af90202299429a82f1174e0b142448221056a0b2a071c109089a0bfc14a85e912ce1afc6ee40998132024467b870481972dd41f08b7c8133032c04c827701c602f45dc89b7055200b46b7827b1765038e04c8ba307fe1eaa065c1a704ed026613b814910be069c05e81050196183c11088ff0806078445c80cd1382132c50e8b0514e202640bb85db06f6117c0d28bd08197069c05e810506ae038c06589bb0aba02f445c818081970d5c2ae802d0b2a06045e58a6b0196285a0c0c5950a6a05845e140e3834e02f41ab84cb030225bc4dd83a70402038c2ae8974840326f468684348303007437a411d830204744f3414984ee0d5c08380470036020c0a441e9845207020a4c27706ae041c023801b00e60414128855d19ba08045328ba5142226d406f81e9003a05242be837b05520fbc5d640cb8552032a13bc277172e14dc5ce8cf7050509de1508cf704ee1eaa150c2b704ef0b8c2e2829504ee21fc63b8cf710ce071c18b843b061e041419685351796085c44882a114d60cbc0cac8f103290cbe08385d8854300d41e7872508be14d450b81d113760a84162432d977a28541d3871915f90c3e0e3887f18ee085c67b8867061e1df218bc107052a35c44b3430f820e0d6404584cd0613176410142f1942207444da42e3820a00d42b681c706da122411088ff0fd2071422382a30aba0b2c6b3827104c6160c31881688597041c0a6867303950b164488dc30fce03da031c38b1b3610147318062856f120c5d842ad8b8a21fc14a864900a6179c227891f09390a8615a8cac84ef00d413b42838a6a2e6213dc7e902022bea13bc2a9065e11941c7843b0e92182a12fcd691765097629d8b98849b00c4016897a849714d44ea423f84e2080a11ec2a918b6313413b422f8ea21902105ca430a762902102c24b041d0806018802d12ed07d6173883483d7007412e41e580ae0c3a0efc07b062d056e092815a8133007404c41c9916e2c9201bc0370e79)))) (q (q (ReplayFast.packedGroup 6 0x5ac50e40e3942a01c42b780bd0af60354048804d038e153406685350f0228b451589ff03be27b206ac8ab01c6035401a86f501222f145d8847715f9038e06a80350dea024429a81a11765035601a86f50122038c5e280d515f9038e01a86f5012214d45e68aff01ab04cc17386b503023162066c0e105fa0cd2038c04d00e22ac407184d5019a071c05e80a301aa038a066c04d00e22abc0268071017a038c0ac84890c1e03cc4908073010e04940668179032e1a043b684b1079e0e5c54483950dfd0336079803501c608840268125019a02f42e38921010e01cc11088ff088e0784307804d02f21a04089873b01ca1d4a079c04d00e22a8a071c071009a2adc0268071018314d455a4071838e02f403880a301aa03043be40d997a605ec5ec40c1818201c405180bd038e035611088ff038a359c1388293068a098c2ad82ed02d10306060807101460352060c0c100fe01e44fe807900fe0eba060c0910182007c0168071014603f405e804d038e03cc06c80e302c23022071c05701fa00b400f80e302c228a42fd8b0881c7058460040d98b86038c06c82a31a6609f409640f3803e03f401686830d9601c405180bd009a241429a891b05462f2c06cc3570b86151c6e6847f18f6038c38b83291ba61ecc09e40c180e2028c4dc80710146024407e804d017a030406c853512e2276c01182a902c2093409a808701e615b40b381951ac20b244cc87950b760b5c0ba88230a9e2092079c97113ba12c41ee82e702dd036602b824a8183011c1ab85c30a8e373423f8c7b01c61854194407181821354038407d80fa03ca038c0710ef901f606c807d05260a3433181ca81e7157c32480d9031e08cc0798583051a08fa079c55f0c92063c11983b70b0607e42df407d8aca01f206ec55f0c921d940c782330bfe160a03ec64901b2063c1198583051a16dc1014071818201c426a88aa80e3030403880bd19ae078443a829310ae020c10f84d5009a1a2c06e80f300fa124c20c40f389aa2512038c0c1017a013443a82930b0a38b466b81c700e2359a06ac0bd009a071c66b8875052603d2038c34500e103060608b9301aa03f4060804d034a283c5cb80790506047c07940d596e6030606a80c101fe01cc490877c81ff052c07e81790ef903565ba80c1817a013406a80c102b205cc0d380fd004603fa0d3ca1f044207144fd827d045e073a0b9c0fd034e05e40118172834f01cc4904173806a1fa415480bd143a05ec0afc01712410566110805302620562060c04d0352035401a80c116ee057c5be876715e1057e02681a9141a01e40d68e990dee2ddc110886314b202ac2c48b830cb62e02060ca0d00f201340d480d5006a02f4060813102e62e0a060c0bd0b8e01340d480d50442183c4318a5902b60302098c60f044211bc2248ddf1949035606a8091006a057c09886f5034e2f1c3b38afe834f03f403c80350bf60e9c1c98b0082bf03f401a804d02be1e0450b80790d061b2c36c823d179600d432d8a1703432f3423b8afe82bf00d437a85fb0f2504c601186f481ab024406a8bb3009a1e0450b835b01fa00d403c86830db21b2c4a38131178e2bfc0b082f2826302f463d823d1795035604880fd006a1ca40118079074e3a641c987030262057c1e281a101fa008c33c8695017a2ed45338569010e218c12780c3042a2ee46718c7b01ba004c06a41a1812201e41d3802301fa0e4c20c80bd06b6008c07e80791d321c0c09880350ad231ec29a85fd14d2021c0614167810e059c0cac217125a07020c4cdc3196a059e043856d02ce08740ca4167840a071205dc56f011602ea09bcdc30eba36cc7188948817b02f409b41659c66338207fc07902f1017617384b501fe017403d867d10c21ad41f840c585aa06fa05ec0bd07fe0db205dc5cd098a0a7c1d58c831c7a02ec218842f0a0639240b3409f804601dc04f40bd817a01340e388751c5a335c24d829b06160c0433080e71acd02f63ac80c50312059401680bc82cb03140c48b7f01fa068403c804d034e2e741b682210c1e1fa40b282a3055209f45ea82f5037d06860628a1a831301340d38b7f01fa286c03c836d02f300d4079c22101e502f65ce80bd137d03ce64d8164818b031402685370e8205e407980fd050a11cc03c836d02ca00b408f80bd136e22e422085b305b63144259899481e701340c4802d01e505e602685370e8200d407980fd050a05e403c81a082f3013429b8741006a03cc14280fd03a2199c0b240f381e605e45bb411f8062047c531418996e602f44d5417988a62bc2062c0c50eb1052e0118a10818b031402681c710ea38b414d830102961982062c70501fa015c0268189034e286c0bc8b9d00f20d6c01a8d7d1792183c3f480b3055203120bcc057173a01e407e80350cfa1ad45818bd705ce05e20c4c70501fa013414285370cce1d040c481a182ca0db20c4c057006a0974018805706b607ac0d08a6282cb23fc0f0816482e72df4578815b079a12b20a5c35b021600fc611408181021caa087c1891795018e087817280c30184031412d838a04b40e1411f810e248207ac21f0106359c137868a80c7047c0318405031e08cc2b08c2f029603d209bc04d026d07ae01a88a6825b21c416b812c83a3173c39741cf943e0d4c50c4071810203dc1148070839703dc1148dc08353) (q (ReplayFast.packedGroup 6 0xff200ec005090e29bc00e854900a7057c471401d800a121c5378c9506ba06bc0b4805309aa33dc110856302ba24840a181c5016a01cc05382db04fa00743388860816b00bc090897d12f202d44bf401d86ba05a402981af14c225cc52d89e514be00bc00e844b147506be00281f311fd069e024854b034e0f0428185151cb906b61108563118105a624c800502d20a4c0c54169800a0ecc0b4411f992e08ac08f81c0834f21ac6f5406183e23a240df405394c6069c5338a7114da29a43788a6908ca00142e2864900a610ec0d68a6500c2279c51e811d020610942ee870912ea1a9c48f827d052a310c51a41ad879a13d451e41a78abe00147358549110621b4536838907e625d453281a7079a1e0a0d5c3cd098d069e1bf8a6881bb296451e805714c6069c534878f001a29442e3835b1c4a29b406e860514c9037606e800d14a206a62b0815c834f037453940a7814e12f407e8a2e8263075410640dd893206a444c81a7000a29a429a8a6b01ba04c20d4c1d3034f29440d2c00d009e016a0d0cd970106050a0b4c1c3038a08c40f741439b2e050c0b48e230b45065e506807514b106561238db68327181c06b418f9b2e0c6c041824502d1050e1248168813f027c17640c58272050c6c182d10189062e0228243076603dc1558545076607bc0ee4181892e11520bdc2d105aa070a00fc04b003e060a0bcc3c3021d05ce04582490bc20bdc72482ec82e3325431a81e882c3009c3ee411783e612a40e18117058e091c6cf415d9b2e022c47d82210eba36cc0ab833d03e206fc14682bc82af08846f28db0829718b414b4137943201d453641339b2e020c35740bb90be02ea02cc00d00b104be2b3808385d223ba01dc12f0106045c0f9803b1b2e36a4714820901ee0ac40ec412f8952217c08b403980720abc339411f83de08ac69640f590da0102042c0c3009a013c006800b0cb6013c006800b010a00d40388067001a013c02d833505d60e8c4318227049e1fe404385651c2e014c4ac843b01ea068c3c8828f02ae13aa07ac10100fe003402d808708a609ca042c04f001a002c02d8863044e159421080848187030c31080cc81870034027805b026a03d40614115801a2c9c4cd8a01005a17d207ac00d009e015c0d5810706f22d2a061c00d009e100c02d4085801a013c005805b0ff2040403f8087006a021408a80f50346030c20b8b2c822b0034027800b00b61fe4080807f010e00d43c880c30229046e16f827f04f1041600687f8819b003458f804f17410216006819280cf041404280cd0de6046c3ef804f0a722f142a1800d15ae15042e98465018e03844938a690392019c57e411b809e14e45e28543001a2b5c2a085d3018e1b342588a6910c6089c50a81c900f204bc57e41058a8602140068ad7018e15042e9811b164a2c8c2328105023e014c21d843d0129047e0068b210a862b5c2a085d3164a2cbc41d8094820b021400680e100b50336042800d0a8600d456b40858a8615145ab8105023e046c2a085450a5203340458b6501c21d3452886ad010a04b65ae8535107233dc5af4085810a1a1403a8124810b2a7c61e8023010a282a066c0cd0a8a2baa092ca0b0c0e20e2066c5410a8a041408f852d16ca2d745ac8465096601fc3a1870b0e1a30843598589081e29444d3824f066a021c16d8171031603343518a9f01ce31645054105823e04142a28b52823f15145ad40e1849e0cd40708346823715141c6800d0d41038631b80e08227044c080810515d9044e574810316a9043e1d08e61073d03fe31f83a081eb0d6c08d40f380ee0d8a072c1af01ab035c41c40c999560ed46cd8cc30482039c06440cd899a269a05ec437088a1f02040c3050101027e12b83210d450256006859e80e300341c6404d818e0036038808500e20ffc006804d0f61010e17384b5020a313c27d400d809a02f40388091001a02540218031005a027c014856f01160f84066879501aa04dc65a8dc3031216e410e80f714d629c45348a6d147a391c15485af10650356021802d0f71027e07f80d513cd010e0388095001a024407e80bd009a1bd401180cd01e617142b7805707c6010c49d8e7103120e9415f8ca706e621343198db3042a027c3c540cd8dea008c0388095001a024407e80bd009a033406a85fd0552136c4a240d58ade015c4008e71091a0afc1e1852105a503361f08418812b01c4006856b01790036455803500e2035405d809101fa00342f6816b0ec603d4072400d806a01c406a80bd017615bc045809101fa01340e3809501ca2ee439d8bcb160a01dc0ae8e990e6a1d3c68a80cd14e200344e08137196a370c10a821d03ae027c5e883d5047615d2066c35910d203342a64095806a01c406a80bd06b202ec2b7808b012203f4026812b023e1e040878bb3142e2ef44a3894b15fe01dc0ae8e990e9e345415382a508c611840898167084e29ac251840d0bb615dc04a837d03ce10fc16e86e8823f035403880bd025600d42b7808b0e521e2c20c853502ba1cd40898167099e29a2089c5c5051a185c2f3862f0fc903fe4b7818913cd035606a88aa81eb057457d40e397722c1423b8bd881ab038c038809101aa17f40b587aa81c701c42b780bd0af6038c011809101aa00d407e81c70a9a0334079c11d0c0617f2071c0710122035407180e59426) (ReplayFast.packedGroup 6 0x30403f804f006a14e40668ab502c20b6c17384e50949033629f80f900fe02a40278035001a00640d1812302ee114c3b38469022219e41e583c708c2135c36c86b3033e03344898186819b14fc06182cf01b21292060c423009e01f401a800d015a041c058816b016a14e40608ab48187129c23b8a1a8183285423b8bc4816b014405d853d0a7219b405a813a817732ac4ae8d9b0b3a032205ac12b01922ef2058c00d010102b6082805115d502460288b0c80fb2bdc028810716e62abc5ab800d019a2c7c25a82e714ea0b3a021c5c3008501566cb856d025d0146028810b0082183c048405180aa042c0208015124202b4015856f00a21ff44a240518ade064c085804100fa005449081db00a2325419f40ad8216010400a892100aa0db40858041002a2484455810b008202c400a89210022041c00c854b10d202b2057caf9156228446238bae815b2b9c3c586f50efa1eac40386b9015a2adc6238bcc815b030429a8c5905ce2f1202ac10b0082041c00a835d03b6248403e80ad005e015405780b1129a1e2c20c877d0ece1eaa058c60702e214a408c40af8216010400a827680ab042c020807d002a24840ed856f03260154028c56f0082365c0998051048e385c07840ad8216010403e801512421ee203ec01500fa045a054c0350531027e10e82e4813702c4015800480fb07cc66b406181ca2c342f985ed00c101b65ae812d0d3501865a983910842018416d82e716ce1414350406196ca01845b386a107220ab403e815880c32d4c004806d09aa282a004c4650dde002437e8a5100c22d82036cb5316ae011c6fd809f0ebe1d8454f86b70e221b6c08380f280c3215c0438d7512422d7a00ec221032a007202ecc950265015664a836c80a3022c2b78054809319ec491402b816215bc303808b06b2012402b806d02e6057421384b902f21484303811700ae00ac058811d06da02443c58c95028204242bd85c705a6159c30e894d05760b6c2f3827d05c500ae019802b136501262b786070116045c028854b0092180424583c50472091418d805d02660a242f1806080bb253402e89c3135626544db896f130e0b9c25a816e80bb0264015825b141a284c50f89fb00ba27ca028c0b10ade181c045805102e6057402ac427099238846d584e102c501462b7860701620474045811706b239ac0998c970132253404d80330d0a01444d58185136d01460998c97013215bc30380b1023a022c08b894d00661a141ac8e6b00aa0adc3568b81157a2f540288b0480ab04cc64b80990ade181c058811d0116045c4a683591cd621a41ff806708321bd43c585fd07aa01541f38bb0813715bc303808b022e04cc64b894d0f2a0264058811d1b2e03bc57b89b316e62e545078aaf0056037c484805102ea19e435a8b9d0d2a0aac146809b0f3609d43cc409f896e05ba011c023153d007e0c1801f004625b2040c7df164101be03f88868027004c425406d9216183c05d406b984e004e2978607002501a60348b6907a62daa034c3d5079e2db2009c01306b6029c41c403981ca00de0058b0e8027025401c8013006e039c035808102a601a42f7406b81ce005c2978c35019e1a8a01bc0130072039c00b8863066a088c04f40138026196c027800b0185004e01c80e706b6029c1ab803702a60554035801310de01b41ad835706b22c845c98ba3175a013c23281ed15ce1e22036c0850625004e1ad801300320d5c00b80d31ce6140c240403781ce0d6c0538013003200dc2d880691cf604fc056806b816a0ae2034c013002e066419d80d2807300e4034806b00de02a40a9806c8153004c1ab87a1083501be03583570026006429880af02a604fc20d806f059a0b1c24b80a8815f00e4034835b014e004c00c80d1027e01b60aa8d31015e01b2068c2b9064a0342057c35b0a62005c22c88c708aa139c27480af1d2a179a036c0ed052e01b414e40ed8a6202a62f4838c80d70d6c05380170a5e02a403580ad802600640a982c9027d02a601c835706b602a41a1834f02a60b2416b8b13091e0482054c35b014e005c297806b83fa0d14131852480d30d6c05380130032053403480a9015a207c73b82c900d603b40fe40ad86b6029c009801906ae39ec247806b024e03b437040a9995a27e40fb4069829a004c00c8357121e01bc28a84910fb100e606380390a5e089c6e440398072005c2978069041d01b629885e9061a1792034c069003214c429680a900da03da054c235018d01b6157815301ea0c540cd8df480d306941ad80130a620d2c1a780ed015202b4116826900d201b40a68e7d052e060472c40ad802e00e4297820e815303b41a58039034a005c29783590a5a057c1348271015a02a42778def0b060ee428b840b0b5619a20afc0ed002601b4034815502be0d3c116813a82bf0d5c00b815e8073004c1ab8017007203b4130826300d201b419880ac807300e40d2805b06b6029c1ac80f7044619840f6830102d21dfc0db877a82d306941ad835915cd057e1c380ac807300640a98038824316341c640f580260d5c16b82d90c32106a040c0170a5e149c11180810421034600b852f0426385c107831d043102d60098017064a0c9c06840a78a5a03d200ec0a7003a121c53780dd0009029e0d7848714de05a468380a6803b007453140a7858200142b1815d034e))) (q (ReplayFast.packedGroup 6 0xbc439740058002001418d80d4800b0354002800f00020d0c02a810909120db2002c00101aa365c1ad809d003e0c6c017801d00ae00dc2e681b1000a008c2048474806f03540848033803e0db2017c2530001007e06a80011b2e088467b811f05de007c71981a1028609ec18e86a480570354000852b02320c6a011c3bd01de0e2405c401f81aa00041108cf7035a38cc0c740098002035c00080730012087c66b8447008a006a004c001003a025c003c68701390006575802b004600745ac800108fa29443508839000e2d9c42f85c5003e059c1a18349019a05ec719828d1ac21da416485e70bd2192c34680c280030024000801d16b200ac25986a11072001c5b3885f00de15b4011835d0e3a370c65a8189010601a427a8b651856117c017820d043a17e2017c25906560ad402e40098d4220e40038b6710be15b400f806710d21c7400b8dc3196a020c0eb821d0421001e00f81130056008c1ae801d16b2188400480ab14a2021c003802f0071001e015801f022600745ac8023001202ac52880870c42001c017c569066a093c70b832305d9001e00480370052001c015801f022600745ac802301562944017862103da00cc4c989a5135202d437f83528067021c00e8b59005612c40244009803a2d64011802b003e000c02386a10096010c004862103da12c40198087009301440308921009100ce5ac84b106ba01a41cb80330dfd012e350804710ae007c033801d0c4207b45ac802b0962008c0048b6500a6170c6428049877a01243c2400996a6002457540478d52004c1c1402f8046012c017803700871aa422d86a110ce1c7201bc01f022600ac011801d16b202ac528803700fe01bc3fc86070a5e033a01bc02b003e044c00e8b59004612c4350867d18e21194019cb5315d6010c5b2402b803e2d6a011c01d008e2d5a00fc05716ae008c025802b0ad200745ac8b5d107201b429a837f0c0e2a7c00f8b5f0442218c52880330855008e1ad802300a2269a011c02b0ad2049401185c70d41008e528801d16b21a8404780370046064201bc08f153e00ce07e8b5280571a845b08aeb003a2d641ad807f005602dc54f80fb0066116c06883f4806701fc0d580af16cd00ae014803314a2021c00d401d818a00dc00e802b16bd031601b801d199d004600880c4817b004405e40d18022212a067c011028d03360088128818700446fb40c18022100a05ac011072902ce00883ea813b004404e40af802202ca056c0111849029e0088d8c813f004467c409b802213aa035c01119b90186008806a80bb004473940518022337a020c011027d00ee00881388037004400d402b806e00741ff8838803b035c01d802b003900ee06b8041013600ec06e83c880832ec406b802b007609b201bc037002210840208051035201741ac809d12890176210802b008101462108041026607c4015801d00a20f2412382ab1b3d0146210805d008100ee0088cc0806f0144072842100b6038403080368073010401c400580760012048c56302ad01a60348a52802b085c00a40898ace035a00ec5630039020604480e080fb062c06b407986b6029a009c0110025019603d87ac80c3011c41c805196ba0ffc360404780ae2d6c5ac80470a8e0182023cb5900a22d4c008805716b6282c03c804706ae01946e683c515d62ab437f86a1072a05b2032c05716b601865b2806115d501460088934809335d45af40199b2e152417240158a92027a008c10b002201f400686f30fdd004600c807d002a004402880bb020e0034057826b003201f4008801500a202ec0328049020e003405780b5036a18341334065820e003420380ae8023042c083800d015e013c3fc8ae70b3e028c00680af009e0194008807f156226d45d787730b322eb40fd8baa8023028c355804f002203e40408d27040e1b640168987059e270a040c6ab009e2ac44da80ad175d019605785470376020200ac07d020e006400680af009e019400a87f9039a0242057c05b026a0952048c0a3020e00340d1809113e6287c4b780ad85020b9c01682e28123042c57380a3020e00340d18091136a25440574091802203e40dd8547040e201c01686b9130e16444e14015803201940518091020e01f40068051021600545788b1516ea2a8c5068b7b135612cc02781750ac6078c0f6879503fe2042032c091020e01f400681a30032042c00a839107c201642b7825500ca2bc45518a0d01962e0c5bd84b50a7e2dfc0b782db10ee36cc11280ad14b20f8c1ba8e71091a0794293864d0a560bec3e18181125102b607c889f16f10196085807d00b2041c006801907c209540d1805101f2012408e831f068202b401885390a7e06cc55a87db10ee3a9c032817d01862c0a032c0e3143901260858059020e00341f082550ade00541f183751276123422b81e50c9a1f0c6d5850103020e1423380eb00ca04f40248d930a7e25843e440ad947a28d44f383bb14e50246083807d001a006404883e10a7a0952048c571001a1ce400680a30ae2041c0d1853d022a2b8203ec05116ba014403e8b0d002a2484360407d80a21a5a00cc05100321a5c00c8051002a01f449085f280fb024400cc00d01822c5400680c100b601f4005833505b6042c07080ad020e00645498b21096602141fc8b2f165a166463d8b2a818301f405681070846) (q (ReplayFast.packedGroup 6 0x2d41e286ff155900160078001001a000c02d8059014e03840f2858e8007000c000804f00560084002839b0ac6004c27288ed044e0c1c2c383a50012007401a84690fbd00260098007073600ac655823909ca0b6c00280a30012005402f8ab0802b0e6c00982270ac613940108001009e23b41838587074a023429f8003000e00ac0dd846902fa00b40114013800a001c010802b020600040e680130bda0a64054802d003a028c0dd89b48027003c0028021039a00040278b330a7214f429f80030056001c0068a15004a0eec009801d0052031c0be8953129e191400d80a3137d004e01580210206000401a8e991b7a15dc63887130ec21b642428012800b14e4010800500ee005450a801906b213e200ac021000a01ec00081c7023a02ec13340058a7214f429f80030002013c010802b0206001400e8015003e079408680171b7a1a1436c875f0e2600946808013090a33fa012c5390002013c5e24005811615bc29c853d0a7e000c000804f0056001c0108103006a05ac74c8dbd0e261d842e486d908c200140868bc5002700ac0038021096a0b9c68086410c5213640a4400586b214e4000804f000e00840068ab5000a0b3c2c584a501b2129a001c001009e003400980030621004e0128001009e000c0098a1e8007001c010802b02060b9c29f84b5004a009c001853d0372190436c86d50d6e1d6c0bf402b801e0004006871e80532e040dd8bac804726fc0098a1a80430414000401f87c20012005c00b01820076000800d15ad006e03f8103005a0084091845319e611a414c83fb090a13dc26b80a48033003c0708004802f00040188a68801f007400780190036023c00b88dd0036171c003800f0032007400b802701fa064200dc01b0f92005a00ec01d1196005a00ec35b019d006e29f8017800200341ad80cf00b5004619b80da801f00040068019002e003c02d80810015003e0038011003e11346ed8001002e15bc00d8011003e0bfc00e845f00b2006401181b50052099c0078a3c80530aa4014823717a500a60ef819d1601008e00080170ade006c011801d003200344e08b050cda0084007c101001d008e1ad80170116133400f401d8a72016400e401f802e15bc00d800100b2001429c801d919605145e28afd00ca2f0a00dc0170102006c00b8001038e0324026401b8a722bf400b808b0ade004405984a30102001422685c700320d6c0568001001a1e4429c8a150202000402c803500ee19f40fa8bc4803303a4000800d09fd005e058800080130a043e886d3183a00043dd802d06310016000800d04aa00141ac80ce800f02540004005800a00040e380070192002400b805700020e44065809914b2283403a860916f1005e0038009002e05f40084017800a03f400080070012015c01381c70192005c5dc8a13176a223c5334017850203f400b86d30db2307400c88cb01fa24bc2198a18803329c42198a1c802f00346bd85d28013001c0028009002e018c5b98a63004e00040e380c9000200c45cf8553141d005e0ad800906a2005c0008007000a071c064856f003215342bd4019800200d4013808b0ade226c5c086ad032e3a6200bc00501fa00240138007001f00040e380c90ae2016400b800f17a204dc0544017800229c408e80a8801f003c50f888f17b1003e1ea823b0a7200d40ce8a1d0eee01d426d86d90e6a19d415382a50236164c637818d017d002600080710002071c00385c3001e36cc17b821b04b20d0c723832b0036001c045856f0002016400b8009021e145400c400f800e0004045856f00b2003c71e8093002e00040e3834100b20bb41a18e47003711ec6ed805d1d4604f2007c08b0ade003c045856f021e170c00c85150011006600383b10002003422a80190afe24a40a585ea803300040e38059063d005e28e83ad01fd005601e806a802301c4000400f816612fc05e4009800201641fb841c800f01340004005956a00040068539058500060008045000203546cb800f192a002401480110ada005c4348083000a04c40e04005803a001c00a8001001e035400480290022005c434854b192a01546cb885f0b8a007c002821d041200640ec81bd003617a42f38ea3008200ec28380230d8900a606a80011b2e01e40f98e290382027c104801903b1002600780d500120002008c01f01aa00040078c95000a365c008821d01ee091400c8e6703b214ac0de88710037374c6ee80408023000406a8d97001e32540e2829301ee091400280190022006a00fc0d50002003c64a8015000a365c110809111fe0bbc0a181a11b52193c0f7890700230c84008400f802a003c1b64007800e000200dcdff0419005e06a80010a5a005c02a81f11d12070a00cc2ab056203da00ac00101aa365c2b482490d4a00540e2867b04190056000854504921cfc06a8d97043a00bc07b400f800a000406a8d97044202440b282ee8013006400a8850800b03540508001000e035444880d5000a002400080450056365c00e80f7013601f400c8245056205340a88d3118ba0714110800f0bce21c432580230cca0d52007c0d5000a0942004c349029e026a002c00f01aa0a5400289210da2246406a8001022e24846cb828b052203dc122829504fa002400d80890a52399a00dc2db0c3609e400d86d90052007c341400f81aa0a540078032803f) (ReplayFast.packedGroup 1 0x4006800300b6002c003802100060004006800516420214597802b00fe016c043833510c6093c181803f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23893 : (runProg 6 (evenMask 217) (s23893,get4 s23893 0) p23893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h75 h77 h85 h89 h98 h116 h127
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s23893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5069,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u116 116),(R (R Z6949 u34 34) u98 98),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u48 Z2039 48),(R Z7821 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u65 Z221 65),Z5273,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R Z7159 u116 116),Z1315,Z1315⟩,Z2236,Z3325⟩,⟨⟨(R u1 Z423 1),Z6118,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1546 96),(R (R (R Z7449 u34 34) u77 77) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2431 112),Z3668⟩,⟨⟨Z714,Z6747,Z714,Z714⟩,⟨(R Z1844 u34 34),(R (R (R Z7695 u34 34) u89 89) u98 98),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R Z2781 u114 114),Z4536⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5127,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1128 85),Z7005,(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2083,Z3105⟩,⟨⟨Z275,Z5395,Z275,Z275⟩,⟨Z1359,(R Z7221 u116 116),Z1359,Z1359⟩,(R u112 Z2287 112),Z3395⟩,⟨⟨Z501,(R (R (R Z6310 u34 34) u77 77) u98 98),Z501,Z501⟩,⟨(R u96 Z1601 96),(R (R Z7523 u34 34) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2481 112),Z3759⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6802,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1922,(R (R Z7740 u34 34) u98 98),Z1922,Z1922⟩,(R u127 Z2828 127),Z4763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5153,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1178 85),(R Z7077 u77 77),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2146,Z3179⟩,⟨⟨Z326,Z5733,Z326,Z326⟩,⟨(R u32 Z1430 32),(R Z7259 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2333,Z3467⟩,⟨⟨(R u75 Z563 75),(R (R Z6539 u34 34) u98 98),(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u96 Z1643 96),(R Z7546 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2612 113),Z3852⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6846 u34 34) u98 98),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1975 u98 98),(R (R (R Z7756 u34 34) u98 98) u116 116),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R (R Z2892 u116 116) u128 128),Z4885⟩⟩,⟨⟨⟨Z173,Z5240,Z173,Z173⟩,⟨(R u96 Z1229 96),(R Z7127 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2191,(R u127 Z3251 127)⟩,⟨⟨Z377,Z5883,Z377,Z377⟩,⟨Z1476,(R (R (R Z7401 u34 34) u77 77) u98 98),Z1476,Z1476⟩,(R u112 Z2376 112),Z3615⟩,⟨⟨Z628,Z6642,Z628,Z628⟩,⟨Z1783,(R (R Z7593 u34 34) u98 98),Z1783,Z1783⟩,(R u113 Z2713 113),Z3872⟩,⟨⟨Z989,(R Z6886 u77 77),Z989,Z989⟩,⟨Z2015,(R Z7776 u116 116),Z2015,Z2015⟩,Z2985,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5078,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1071 85),Z6958,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R u48 Z2050 48),(R Z7835 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3049⟩,⟨⟨(R u65 Z233 65),Z5304,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,(R (R (R Z7192 u34 34) u77 77) u98 98),Z1333,Z1333⟩,(R u48 Z2249 48),Z3333⟩,⟨⟨(R u65 Z441 65),(R Z6146 u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1556 96),(R (R Z7477 u77 77) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u127 (R u112 Z2435 112) 127),Z3697⟩,⟨⟨(R Z721 u77 77),Z6757,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z7712 u89 89) u116 116),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R Z2786 u114 114),Z4676⟩⟩,⟨⟨⟨Z88,Z5139,Z88,Z88⟩,⟨Z1133,(R Z7025 u116 116),Z1133,Z1133⟩,(R (R Z2109 u33 33) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R Z294 u66 66),Z5413,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1375,(R (R Z7242 u89 89) u116 116),Z1375,Z1375⟩,Z2305,Z3417⟩,⟨⟨(R Z510 u66 66),(R (R Z6326 u77 77) u116 116),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z7527 u34 34) u98 98),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6814,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1945 u34 34),(R (R Z7744 u34 34) u98 98),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u127 Z2833 127),Z4789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5174,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1187 85),(R Z7089 u116 116),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2168,Z3189⟩,⟨⟨Z336,Z5761,Z336,Z336⟩,⟨(R u96 Z1444 96),Z7269,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R Z2344 u77 77),Z3503⟩,⟨⟨(R Z590 u11 11),(R (R Z6550 u34 34) u98 98),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1648 96),(R Z7552 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2616 113),Z3857⟩,⟨⟨Z941,Z6854,Z941,Z941⟩,⟨Z1984,(R (R Z7760 u34 34) u98 98),Z1984,Z1984⟩,(R u113 Z2930 113),Z4914⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5259,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 Z1238 96),(R (R (R Z7131 u34 34) u98 98) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2214 u11 11),(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z382,Z5962,Z382,Z382⟩,⟨(R u85 Z1501 85),(R (R Z7412 u77 77) u89 89),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2386 112),Z3619⟩,⟨⟨Z637,Z6714,Z637,Z637⟩,⟨(R (R Z1789 u33 33) u51 51),Z7597,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 (R u85 Z2720 85) 113),Z3877⟩,⟨⟨Z999,Z6893,Z999,Z999⟩,⟨Z2019,(R Z7784 u116 116),Z2019,Z2019⟩,(R Z2996 u114 114),Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5083,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),(R (R Z6993 u34 34) u98 98),(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R u112 Z2065 112),Z7843,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3077⟩,⟨⟨Z251,Z5368,Z251,Z251⟩,⟨Z1350,(R Z7204 u89 89),Z1350,Z1350⟩,(R u112 Z2273 112),Z3351⟩,⟨⟨Z471,(R (R Z6194 u34 34) u98 98),Z471,Z471⟩,⟨(R u96 Z1560 96),(R Z7495 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2471 48),Z3704⟩,⟨⟨Z740,(R Z6779 u77 77),Z740,Z740⟩,⟨Z1871,(R (R Z7720 u89 89) u116 116),Z1871,Z1871⟩,(R (R (R Z2809 u51 51) u53 53) u63 63),Z4745⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5143,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z7039,Z1139,Z1139⟩,Z2130,(R u127 Z3135 127)⟩,⟨⟨Z300,Z5537,Z300,Z300⟩,⟨(R u75 Z1403 75),(R (R Z7249 u34 34) u98 98),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2312,Z3439⟩,⟨⟨(R u75 Z548 75),(R (R Z6410 u34 34) u98 98),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1627 32),Z7532,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2518 113),Z3822⟩,⟨⟨Z897,(R Z6835 u89 89),Z897,Z897⟩,⟨Z1958,(R (R (R Z7748 u34 34) u98 98) u116 116),Z1958,Z1958⟩,Z2864,Z4816⟩⟩,⟨⟨⟨Z157,Z5185,Z157,Z157⟩,⟨Z1191,(R (R Z7097 u34 34) u98 98),Z1191,Z1191⟩,Z2181,Z3204⟩,⟨⟨Z347,Z5772,Z347,Z347⟩,⟨(R u96 Z1451 96),Z7275,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2349 48),Z3512⟩,⟨⟨(R u75 Z595 75),(R (R Z6558 u34 34) u98 98),(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1653 96),Z7565,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u50 Z2640 50),Z3861⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z6861,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1991,(R (R Z7764 u34 34) u98 98),Z1991,Z1991⟩,Z2959,Z4942⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5263,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1245 96),(R (R Z7135 u34 34) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u75 Z2224 75),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z401,Z6018,Z401,Z401⟩,⟨(R u32 Z1521 32),(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2402 48),Z3645⟩,⟨⟨Z644,Z6726,Z644,Z644⟩,⟨Z1810,(R Z7620 u116 116),Z1810,Z1810⟩,Z2734,Z4124⟩,⟨⟨Z1017,Z6904,Z1017,Z1017⟩,⟨Z2025,(R Z7804 u116 116),Z2025,Z2025⟩,(R (R (R Z3021 u51 51) u57 57) u63 63),Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1124 85),(R (R Z6997 u34 34) u98 98),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2073 112),Z3088⟩,⟨⟨Z262,Z5378,Z262,Z262⟩,⟨(R Z1355 u89 89),(R Z7209 u116 116),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2280 112),Z3385⟩,⟨⟨Z479,(R Z6210 u116 116),Z479,Z479⟩,⟨(R u32 Z1578 32),(R Z7519 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2476 112),Z3716⟩,⟨⟨(R u75 Z768 75),(R Z6788 u77 77),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1899,(R (R Z7736 u34 34) u98 98),Z1899,Z1899⟩,(R u127 Z2821 127),Z4755⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5148,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1148,(R Z7068 u77 77),Z1148,Z1148⟩,Z2135,Z3156⟩,⟨⟨Z320,Z5582,Z320,Z320⟩,⟨(R Z1408 u89 89),(R (R Z7253 u34 34) u98 98),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2326,Z3449⟩,⟨⟨(R u75 Z559 75),(R (R Z6510 u89 89) u116 116),(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u32 Z1636 32),Z7542,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u50 (R u49 Z2526 49) 50),Z3829⟩,⟨⟨(R u50 Z903 50),(R (R (R Z6842 u34 34) u98 98) u116 116),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1971 u98 98),(R (R Z7752 u34 34) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R Z2887 u116 116) u128 128),Z4860⟩⟩,⟨⟨⟨Z161,Z5211,Z161,Z161⟩,⟨Z1199,(R (R (R Z7118 u34 34) u89 89) u98 98),Z1199,Z1199⟩,(R Z2186 u98 98),(R Z3210 u128 128)⟩,⟨⟨Z351,Z5833,Z351,Z351⟩,⟨(R u96 Z1458 96),(R Z7281 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2360 48),Z3560⟩,⟨⟨Z611,Z6598,Z611,Z611⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7589 u34 34) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2647,Z3868⟩,⟨⟨(R Z983 u81 81),(R Z6872 u116 116),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2004,(R (R Z7768 u34 34) u98 98),Z2004,Z2004⟩,(R u50 Z2966 50),Z5015⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5269,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z7146 u116 116),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u75 Z2230 75),Z3321⟩,⟨⟨Z406,Z6070,Z406,Z406⟩,⟨(R u32 Z1532 32),(R (R (R Z7445 u34 34) u77 77) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2410 48),Z3656⟩,⟨⟨Z678,Z6741,Z678,Z678⟩,⟨Z1817,(R (R (R (R Z7691 u34 34) u89 89) u98 98) u116 116),Z1817,Z1817⟩,(R u50 Z2752 50),Z4236⟩,⟨⟨Z1027,(R Z6933 u77 77),Z1027,Z1027⟩,⟨Z2029,Z7815,Z2029,Z2029⟩,(R u127 Z3031 127),Z5065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5070,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u116 116),Z6951,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u48 Z2041 48),Z7827,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z5287,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1316,(R Z7160 u116 116),Z1316,Z1316⟩,Z2242,Z3326⟩,⟨⟨(R u1 Z424 1),(R (R Z6130 u34 34) u98 98),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1547 96),(R (R (R Z7450 u34 34) u77 77) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2432 112),Z3670⟩,⟨⟨(R Z718 u77 77),Z6750,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1851,(R (R (R Z7696 u34 34) u89 89) u98 98),Z1851,Z1851⟩,(R Z2782 u114 114),Z4560⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5134,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1129 85),(R Z7010 u116 116),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2084,Z3115⟩,⟨⟨Z281,Z5401,Z281,Z281⟩,⟨Z1360,(R (R (R Z7238 u34 34) u89 89) u98 98),Z1360,Z1360⟩,Z2295,Z3397⟩,⟨⟨(R Z506 u66 66),(R Z6314 u77 77),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R Z7524 u34 34) u98 98),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,(R u112 Z2483 112),Z3760⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6805,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1923,(R (R Z7741 u34 34) u98 98),Z1923,Z1923⟩,(R u127 Z2830 127),Z4773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5155,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z7079 u77 77),Z1181,Z1181⟩,(R Z2162 u34 34),Z3181⟩,⟨⟨Z328,Z5743,Z328,Z328⟩,⟨(R u32 Z1431 32),Z7261,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2335,Z3495⟩,⟨⟨(R u75 Z564 75),(R (R Z6542 u34 34) u98 98),(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u96 Z1644 96),Z7547,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2613 113),Z3854⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6847 u34 34) u98 98),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1976 u98 98),(R (R (R Z7757 u34 34) u98 98) u116 116),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u113 Z2921 113),Z4899⟩⟩,⟨⟨⟨Z177,Z5242,Z177,Z177⟩,⟨(R u96 Z1232 96),(R (R Z7128 u34 34) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2200,(R u127 Z3252 127)⟩,⟨⟨Z378,Z5887,Z378,Z378⟩,⟨Z1478,(R Z7403 u77 77),Z1478,Z1478⟩,(R u112 Z2377 112),Z3616⟩,⟨⟨Z631,(R Z6662 u116 116),Z631,Z631⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7594 u34 34) u98 98),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 (R u85 Z2714 85) 113),Z3874⟩,⟨⟨Z992,Z6887,Z992,Z992⟩,⟨Z2016,Z7779,Z2016,Z2016⟩,Z2991,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5080,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 (R Z1089 u81 81) 85),(R (R Z6961 u34 34) u98 98),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u112 Z2058 112),(R Z7837 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3052⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z5305,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1347,(R Z7193 u77 77),Z1347,Z1347⟩,(R u48 Z2255 48),Z3335⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z6154,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1557 96),(R Z7480 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2436 112),Z3699⟩,⟨⟨Z724,(R Z6758 u116 116),Z724,Z724⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z7713 u89 89),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,Z2787,Z4733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5140,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,Z7029,Z1134,Z1134⟩,Z2110,(R (R (R Z3131 u53 53) u57 57) u63 63)⟩,⟨⟨(R Z295 u66 66),Z5436,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u75 Z1394 75),(R Z7244 u89 89),(R u75 Z1394 75),(R u75 Z1394 75)⟩,Z2308,Z3434⟩,⟨⟨(R Z511 u66 66),(R Z6338 u77 77),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1606 96),(R (R Z7528 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2512 113),Z3764⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6829 u34 34) u89 89) u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1948,(R (R Z7745 u34 34) u98 98),Z1948,Z1948⟩,Z2836,Z4791⟩⟩,⟨⟨⟨Z141,Z5179,Z141,Z141⟩,⟨(R u85 Z1188 85),Z7090,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2169,Z3190⟩,⟨⟨Z341,Z5762,Z341,Z341⟩,⟨(R u96 Z1445 96),Z7270,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2345 u77 77),Z3505⟩,⟨⟨Z591,(R (R Z6551 u34 34) u98 98),Z591,Z591⟩,⟨(R u96 Z1649 96),(R Z7553 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2617 113),Z3858⟩,⟨⟨(R Z957 u17 17),(R Z6857 u116 116),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1988,(R (R Z7761 u34 34) u98 98),Z1988,Z1988⟩,(R u113 Z2933 113),Z4916⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5260,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 Z1241 96),(R (R Z7132 u34 34) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2218,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z385,(R Z5970 u77 77),Z385,Z385⟩,⟨(R u85 Z1507 85),(R (R (R Z7413 u34 34) u77 77) u98 98),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2387 112),Z3620⟩,⟨⟨Z638,Z6717,Z638,Z638⟩,⟨(R (R Z1791 u33 33) u51 51),Z7601,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u113 Z2724 113),Z3878⟩,⟨⟨Z1005,(R Z6895 u116 116),Z1005,Z1005⟩,⟨Z2020,(R Z7785 u116 116),Z2020,Z2020⟩,(R Z2997 u114 114),Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5086,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1094 u81 81) 85),(R (R Z6994 u34 34) u98 98),(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨(R u112 Z2067 112),Z7847,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3078⟩,⟨⟨Z256,Z5374,Z256,Z256⟩,⟨Z1351,(R (R Z7205 u34 34) u98 98),Z1351,Z1351⟩,(R u112 Z2274 112),Z3352⟩,⟨⟨Z472,(R (R Z6195 u34 34) u98 98),Z472,Z472⟩,⟨(R u32 Z1573 32),Z7497,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2472 112),Z3706⟩,⟨⟨Z748,(R Z6780 u77 77),Z748,Z748⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7733 u34 34) u98 98),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R (R Z2810 u51 51) u53 53),Z4749⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5144,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R Z7042 u89 89),Z1140,Z1140⟩,Z2131,Z3141⟩,⟨⟨Z308,Z5543,Z308,Z308⟩,⟨Z1404,(R (R Z7250 u34 34) u98 98),Z1404,Z1404⟩,Z2313,Z3445⟩,⟨⟨(R u75 Z550 75),Z6438,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1628 32),Z7539,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3823⟩,⟨⟨(R u50 Z898 50),(R (R Z6839 u34 34) u98 98),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1959,(R (R Z7749 u34 34) u98 98),Z1959,Z1959⟩,Z2865,Z4831⟩⟩,⟨⟨⟨Z158,Z5188,Z158,Z158⟩,⟨Z1192,Z7098,Z1192,Z1192⟩,(R Z2183 u98 98),(R Z3206 u128 128)⟩,⟨⟨Z348,Z5784,Z348,Z348⟩,⟨(R u96 Z1452 96),(R Z7278 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2351 48),Z3555⟩,⟨⟨(R u75 Z599 75),(R (R Z6559 u34 34) u98 98),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1655 96),(R (R (R Z7578 u34 34) u89 89) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u50 Z2644 50),Z3863⟩,⟨⟨Z967,(R Z6863 u116 116),Z967,Z967⟩,⟨Z1993,(R (R Z7765 u34 34) u98 98),Z1993,Z1993⟩,Z2962,Z5007⟩⟩,⟨⟨⟨Z194,Z5264,Z194,Z194⟩,⟨(R u96 Z1247 96),(R (R Z7136 u34 34) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2227,Z3317⟩,⟨⟨Z403,Z6030,Z403,Z403⟩,⟨(R u32 Z1522 32),(R (R Z7435 u77 77) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2403 48),Z3647⟩,⟨⟨Z671,(R Z6737 u89 89),Z671,Z671⟩,⟨Z1813,(R (R (R Z7688 u34 34) u89 89) u98 98),Z1813,Z1813⟩,(R u50 Z2745 50),Z4148⟩,⟨⟨Z1018,(R (R Z6907 u34 34) u98 98),Z1018,Z1018⟩,⟨Z2026,(R Z7805 u116 116),Z2026,Z2026⟩,(R (R Z3023 u51 51) u57 57),Z5060⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5104,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u85 Z1125 85),(R (R Z6998 u34 34) u98 98),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u112 Z2074 112),(R Z3101 u128 128)⟩,⟨⟨Z269,Z5379,Z269,Z269⟩,⟨(R Z1356 u89 89),Z7211,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u112 Z2281 112),Z3388⟩,⟨⟨Z483,Z6222,Z483,Z483⟩,⟨(R u32 Z1580 32),(R Z7520 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2477 112),Z3719⟩,⟨⟨(R Z774 u77 77),(R (R Z6796 u34 34) u98 98),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1912,(R (R Z7737 u34 34) u98 98),Z1912,Z1912⟩,(R u127 Z2822 127),Z4756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5149,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R (R Z7071 u77 77) u89 89),Z1167,Z1167⟩,Z2136,Z3158⟩,⟨⟨Z321,Z5603,Z321,Z321⟩,⟨(R u32 Z1419 32),(R (R Z7254 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2327,Z3455⟩,⟨⟨(R u75 Z560 75),(R (R Z6534 u34 34) u98 98),(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u32 Z1638 32),Z7543,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u50 (R u49 Z2527 49) 50),Z3830⟩,⟨⟨(R Z904 u17 17),(R (R Z6843 u34 34) u98 98),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1972 u98 98),(R (R Z7753 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R (R Z2888 u116 116) u128 128),Z4861⟩⟩,⟨⟨⟨Z162,Z5217,Z162,Z162⟩,⟨(R u32 Z1218 32),(R Z7121 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2187 u98 98),(R u127 Z3248 127)⟩,⟨⟨Z352,Z5839,Z352,Z352⟩,⟨Z1466,Z7287,Z1466,Z1466⟩,(R u48 Z2361 48),Z3561⟩,⟨⟨Z617,Z6602,Z617,Z617⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7590 u34 34) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2648,Z3869⟩,⟨⟨(R Z985 u81 81),Z6876,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2007,(R Z7770 u116 116),Z2007,Z2007⟩,Z2978,Z5017⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5270,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z7152 u116 116),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u75 Z2231 75),Z3322⟩,⟨⟨(R u1 Z411 1),Z6074,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1533 32),(R (R (R Z7446 u34 34) u77 77) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2428 112),Z3663⟩,⟨⟨Z679,Z6743,Z679,Z679⟩,⟨Z1818,(R (R (R Z7692 u34 34) u89 89) u98 98),Z1818,Z1818⟩,Z2774,Z4352⟩,⟨⟨Z1029,(R (R (R Z6936 u34 34) u77 77) u98 98),Z1029,Z1029⟩,⟨(R u48 Z2032 48),(R Z7818 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u127 Z3032 127),Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5071,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1041 u116 116),Z6952,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u48 Z2045 48),(R Z7833 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u65 Z227 65),Z5298,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,(R Z7161 u116 116),Z1317,Z1317⟩,(R u48 Z2243 48),Z3327⟩,⟨⟨(R u1 Z426 1),Z6134,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1548 96),(R (R (R Z7451 u34 34) u77 77) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u127 (R u112 Z2433 112) 127),Z3672⟩,⟨⟨(R Z719 u77 77),Z6751,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1853,(R (R Z7699 u89 89) u116 116),Z1853,Z1853⟩,(R Z2783 u114 114),Z4604⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5135,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1130 85),Z7012,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R (R Z2107 u33 33) u57 57),(R (R (R Z3126 u53 53) u57 57) u63 63)⟩,⟨⟨Z289,Z5404,Z289,Z289⟩,⟨Z1362,(R Z7239 u89 89),Z1362,Z1362⟩,Z2302,Z3399⟩,⟨⟨(R Z507 u66 66),(R Z6318 u77 77),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1603 96),(R (R (R Z7525 u34 34) u98 98) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2485 112),Z3761⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6807 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,(R (R (R Z7742 u34 34) u98 98) u116 116),Z1924,Z1924⟩,(R u127 Z2831 127),Z4774⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5168,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1185 85),(R (R Z7085 u34 34) u98 98),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2165,Z3182⟩,⟨⟨Z333,Z5744,Z333,Z333⟩,⟨(R u32 Z1432 32),(R Z7266 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2338,Z3500⟩,⟨⟨Z565,(R (R (R Z6546 u34 34) u98 98) u116 116),Z565,Z565⟩,⟨(R u96 Z1645 96),Z7550,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2614 113),Z3855⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6850 u116 116),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1977,(R (R (R Z7758 u34 34) u98 98) u116 116),Z1977,Z1977⟩,(R u113 Z2924 113),Z4904⟩⟩,⟨⟨⟨Z185,Z5253,Z185,Z185⟩,⟨(R u96 Z1235 96),(R (R Z7129 u34 34) u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2203,(R u127 Z3253 127)⟩,⟨⟨Z379,Z5951,Z379,Z379⟩,⟨Z1482,(R Z7404 u77 77),Z1482,Z1482⟩,(R u112 Z2378 112),Z3617⟩,⟨⟨Z633,Z6686,Z633,Z633⟩,⟨(R Z1787 u33 33),(R (R Z7595 u34 34) u98 98),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2718 113),Z3875⟩,⟨⟨Z993,(R Z6890 u89 89),Z993,Z993⟩,⟨Z2017,(R Z7782 u116 116),Z2017,Z2017⟩,(R Z2993 u114 114),Z5038⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5081,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u85 (R Z1090 u81 81) 85),(R (R (R Z6982 u34 34) u89 89) u98 98),(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u112 Z2061 112),(R Z7838 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3054⟩,⟨⟨Z247,Z5330,Z247,Z247⟩,⟨Z1348,(R Z7195 u77 77),Z1348,Z1348⟩,(R u48 Z2261 48),Z3337⟩,⟨⟨Z459,Z6162,Z459,Z459⟩,⟨(R u96 Z1558 96),(R (R Z7491 u34 34) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u127 (R u112 Z2437 112) 127),Z3701⟩,⟨⟨Z738,Z6760,Z738,Z738⟩,⟨(R Z1869 u116 116),(R (R Z7718 u89 89) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2797,Z4741⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5141,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,Z7030,Z1137,Z1137⟩,Z2121,(R u127 Z3133 127)⟩,⟨⟨(R Z296 u66 66),Z5459,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1395,(R Z7246 u89 89),Z1395,Z1395⟩,Z2310,Z3436⟩,⟨⟨(R u75 Z544 75),(R (R Z6362 u34 34) u98 98),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z7529 u34 34) u98 98),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,(R u113 Z2513 113),Z3820⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6831 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1953,(R (R Z7746 u34 34) u98 98),Z1953,Z1953⟩,Z2840,Z4793⟩⟩,⟨⟨⟨Z146,Z5183,Z146,Z146⟩,⟨(R u85 Z1189 85),Z7091,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2172,Z3191⟩,⟨⟨Z344,Z5764,Z344,Z344⟩,⟨(R u96 Z1446 96),(R Z7272 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2346 u77 77),Z3506⟩,⟨⟨(R u75 Z593 75),(R (R Z6554 u34 34) u98 98),(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1650 96),Z7561,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2626 u116 116),Z3859⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z6858,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1989,(R (R Z7762 u34 34) u98 98),Z1989,Z1989⟩,(R u113 Z2936 113),Z4926⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5261,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1242 96),(R (R Z7133 u34 34) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u75 Z2219 75),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z391,(R (R Z5990 u34 34) u98 98),Z391,Z391⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z7416 u77 77),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2388 112),Z3642⟩,⟨⟨Z640,Z6718,Z640,Z640⟩,⟨Z1796,Z7608,Z1796,Z1796⟩,(R u113 (R u85 Z2725 85) 113),Z3879⟩,⟨⟨Z1015,Z6896,Z1015,Z1015⟩,⟨Z2022,(R Z7797 u116 116),Z2022,Z2022⟩,Z2999,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5091,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R (R Z6995 u34 34) u98 98) u116 116),Z1095,Z1095⟩,⟨(R u112 Z2070 112),Z7850,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3081⟩,⟨⟨Z258,Z5375,Z258,Z258⟩,⟨Z1353,Z7207,Z1353,Z1353⟩,(R u112 Z2275 112),Z3375⟩,⟨⟨Z475,Z6202,Z475,Z475⟩,⟨(R u32 Z1574 32),(R (R (R Z7512 u34 34) u89 89) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2473 112),Z3708⟩,⟨⟨(R Z749 u11 11),(R (R (R Z6783 u34 34) u77 77) u98 98),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7734 u34 34) u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R (R (R Z2813 u51 51) u53 53) u63 63),Z4751⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5145,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,(R (R Z7043 u34 34) u98 98),Z1141,Z1141⟩,Z2133,(R u127 Z3144 127)⟩,⟨⟨Z309,Z5544,Z309,Z309⟩,⟨(R u75 Z1405 75),(R (R (R Z7251 u34 34) u98 98) u116 116),(R u75 Z1405 75),(R u75 Z1405 75)⟩,Z2314,Z3446⟩,⟨⟨(R u75 Z551 75),Z6446,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1629 32),(R Z7540 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u50 (R u49 Z2523 49) 50),Z3824⟩,⟨⟨(R u50 Z899 50),(R (R Z6840 u34 34) u98 98),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1960,(R (R Z7750 u34 34) u98 98),Z1960,Z1960⟩,Z2866,Z4854⟩⟩,⟨⟨⟨Z159,Z5198,Z159,Z159⟩,⟨Z1193,Z7099,Z1193,Z1193⟩,(R Z2184 u98 98),(R Z3207 u128 128)⟩,⟨⟨Z349,Z5819,Z349,Z349⟩,⟨(R u96 Z1456 96),(R Z7279 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2352 48),Z3557⟩,⟨⟨(R u75 Z600 75),(R (R Z6562 u34 34) u98 98),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7581 u89 89),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2645,Z3864⟩,⟨⟨Z969,Z6864,Z969,Z969⟩,⟨Z1996,(R (R Z7766 u34 34) u98 98),Z1996,Z1996⟩,(R u50 Z2963 50),Z5013⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5265,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1255,(R Z7139 u116 116),Z1255,Z1255⟩,(R u75 Z2228 75),Z3319⟩,⟨⟨Z404,(R Z6042 u77 77),Z404,Z404⟩,⟨(R u32 Z1523 32),(R (R Z7437 u77 77) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2405 48),Z3649⟩,⟨⟨Z676,(R (R Z6738 u34 34) u98 98),Z676,Z676⟩,⟨Z1814,(R (R (R Z7689 u34 34) u89 89) u98 98),Z1814,Z1814⟩,(R u50 Z2746 50),Z4172⟩,⟨⟨Z1021,(R Z6911 u116 116),Z1021,Z1021⟩,⟨Z2027,(R Z7806 u116 116),Z2027,Z2027⟩,(R (R (R Z3025 u51 51) u57 57) u63 63),Z5062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5120,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1126 85),(R (R Z6999 u34 34) u98 98),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2076 112),(R (R Z3103 u116 116) u128 128)⟩,⟨⟨Z270,Z5380,Z270,Z270⟩,⟨(R Z1357 u89 89),Z7214,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u112 Z2285 112),Z3392⟩,⟨⟨Z484,Z6226,Z484,Z484⟩,⟨(R u96 Z1599 96),(R Z7521 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2478 112),Z3756⟩,⟨⟨Z777,Z6798,Z777,Z777⟩,⟨Z1917,(R (R Z7738 u34 34) u98 98),Z1917,Z1917⟩,Z2823,Z4757⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5150,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1175 85),(R (R (R Z7072 u34 34) u77 77) u98 98),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2139,Z3163⟩,⟨⟨Z322,Z5618,Z322,Z322⟩,⟨(R u32 Z1425 32),(R (R Z7255 u34 34) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2329,Z3456⟩,⟨⟨(R u75 Z561 75),(R (R Z6537 u34 34) u98 98),(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u32 Z1640 32),Z7544,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u50 (R u49 Z2529 49) 50),Z3831⟩,⟨⟨Z920,(R (R Z6844 u34 34) u98 98),Z920,Z920⟩,⟨(R Z1973 u98 98),(R (R (R Z7754 u34 34) u98 98) u116 116),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R Z2890 u128 128),Z4862⟩⟩,⟨⟨⟨Z163,Z5225,Z163,Z163⟩,⟨(R u32 Z1219 32),(R (R Z7122 u89 89) u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R Z2188 u98 98),(R u127 Z3249 127)⟩,⟨⟨Z353,Z5848,Z353,Z353⟩,⟨Z1472,Z7288,Z1472,Z1472⟩,(R u48 Z2364 48),Z3566⟩,⟨⟨Z621,(R Z6606 u116 116),Z621,Z621⟩,⟨Z1765,(R (R (R Z7591 u34 34) u98 98) u116 116),Z1765,Z1765⟩,(R u113 Z2708 113),Z3870⟩,⟨⟨(R Z986 u81 81),Z6877,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2009,Z7772,Z2009,Z2009⟩,Z2979,Z5019⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5271,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1307,Z7153,Z1307,Z1307⟩,Z2232,Z3323⟩,⟨⟨(R u1 Z414 1),Z6102,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1534 32),(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2429 112),Z3665⟩,⟨⟨Z692,Z6744,Z692,Z692⟩,⟨Z1824,(R (R (R Z7693 u34 34) u89 89) u98 98),Z1824,Z1824⟩,Z2776,Z4392⟩,⟨⟨(R Z1037 u116 116),(R (R Z6940 u77 77) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u48 Z2035 48),(R Z7819 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3033,Z5067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5077,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1070 85),Z6955,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2048 48),(R Z7834 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z5303,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1327,(R (R Z7191 u77 77) u89 89),Z1327,Z1327⟩,(R u48 Z2247 48),Z3328⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z6142,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u96 Z1549 96),(R (R (R Z7452 u34 34) u77 77) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2434 112),Z3680⟩,⟨⟨(R Z720 u77 77),(R (R Z6754 u34 34) u98 98),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7706 u89 89) u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R Z2785 u114 114),Z4632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5138,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1131 85),(R Z7023 u116 116),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R (R Z2108 u33 33) u57 57),(R (R (R Z3127 u53 53) u57 57) u63 63)⟩,⟨⟨Z293,Z5406,Z293,Z293⟩,⟨Z1371,(R Z7241 u89 89),Z1371,Z1371⟩,Z2304,Z3412⟩,⟨⟨(R Z509 u66 66),(R Z6322 u77 77),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1604 96),(R (R Z7526 u34 34) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R u112 Z2487 112) u128 128),Z3762⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6808 u34 34) u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1934,(R (R Z7743 u34 34) u98 98),Z1934,Z1934⟩,Z2832,Z4779⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5173,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1186 85),Z7087,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2166,Z3184⟩,⟨⟨Z335,Z5745,Z335,Z335⟩,⟨(R u96 Z1440 96),Z7268,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2343 u77 77),Z3501⟩,⟨⟨(R Z588 u11 11),(R (R Z6549 u34 34) u98 98),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1646 96),Z7551,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2615 113),Z3856⟩,⟨⟨Z936,Z6852,Z936,Z936⟩,⟨Z1978,(R (R Z7759 u34 34) u98 98),Z1978,Z1978⟩,(R u113 Z2927 113),Z4910⟩⟩,⟨⟨⟨Z187,Z5258,Z187,Z187⟩,⟨(R u96 Z1236 96),(R (R Z7130 u34 34) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2212 u11 11),(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z380,Z5958,Z380,Z380⟩,⟨Z1485,(R Z7410 u77 77),Z1485,Z1485⟩,(R u112 Z2385 112),Z3618⟩,⟨⟨Z634,Z6702,Z634,Z634⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7596 u34 34) u98 98),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u113 Z2719 113),Z3876⟩,⟨⟨Z996,(R (R Z6891 u34 34) u98 98),Z996,Z996⟩,⟨Z2018,(R Z7783 u116 116),Z2018,Z2018⟩,(R Z2994 u114 114),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5082,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u85 (R Z1091 u81 81) 85),(R (R Z6992 u34 34) u98 98),(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R u112 Z2064 112),(R Z7840 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3075⟩,⟨⟨Z249,Z5342,Z249,Z249⟩,⟨Z1349,Z7202,Z1349,Z1349⟩,(R u112 Z2269 112),Z3339⟩,⟨⟨Z470,Z6182,Z470,Z470⟩,⟨(R u96 Z1559 96),Z7492,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2457 48),Z3703⟩,⟨⟨Z739,Z6762,Z739,Z739⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z7719 u89 89) u116 116),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R (R (R Z2808 u51 51) u53 53) u63 63),Z4743⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5142,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,(R Z7038 u77 77),Z1138,Z1138⟩,Z2125,(R u127 Z3134 127)⟩,⟨⟨(R Z298 u66 66),Z5483,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u75 Z1396 75),(R (R Z7248 u34 34) u98 98),(R u75 Z1396 75),(R u75 Z1396 75)⟩,Z2311,Z3437⟩,⟨⟨(R u75 Z545 75),Z6370,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z7530 u34 34) u98 98),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,(R u113 Z2516 113),Z3821⟩,⟨⟨Z883,(R (R Z6833 u89 89) u116 116),Z883,Z883⟩,⟨Z1954,(R (R Z7747 u34 34) u98 98),Z1954,Z1954⟩,Z2841,Z4797⟩⟩,⟨⟨⟨Z152,Z5184,Z152,Z152⟩,⟨(R u85 Z1190 85),Z7094,(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2178,Z3202⟩,⟨⟨Z346,Z5770,Z346,Z346⟩,⟨(R u96 Z1450 96),Z7274,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2347 u77 77),Z3510⟩,⟨⟨(R u75 Z594 75),(R (R Z6557 u34 34) u98 98),(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1652 96),Z7563,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u50 Z2639 50),Z3860⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z6859,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1990,(R (R Z7763 u34 34) u98 98),Z1990,Z1990⟩,Z2946,Z4932⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5262,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1244 96),(R (R Z7134 u34 34) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2223,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z400,Z6002,Z400,Z400⟩,⟨(R u32 Z1520 32),(R (R Z7417 u77 77) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2389 112),Z3644⟩,⟨⟨Z643,(R (R Z6721 u34 34) u98 98),Z643,Z643⟩,⟨Z1808,(R Z7619 u116 116),Z1808,Z1808⟩,(R u113 (R u85 Z2726 85) 113),Z3881⟩,⟨⟨Z1016,Z6903,Z1016,Z1016⟩,⟨Z2024,(R Z7803 u116 116),Z2024,Z2024⟩,Z3009,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5097,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u85 Z1122 85),(R (R Z6996 u34 34) u98 98),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2071 112),Z3082⟩,⟨⟨Z261,Z5376,Z261,Z261⟩,⟨(R Z1354 u89 89),Z7208,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u112 Z2279 112),Z3384⟩,⟨⟨Z478,Z6206,Z478,Z478⟩,⟨(R u32 Z1575 32),(R Z7515 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2474 112),Z3710⟩,⟨⟨(R u75 Z767 75),(R (R Z6787 u77 77) u116 116),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R (R Z7735 u34 34) u98 98) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u127 Z2818 127),Z4752⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5146,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1147,(R Z7047 u116 116),Z1147,Z1147⟩,Z2134,(R u127 Z3147 127)⟩,⟨⟨Z310,Z5547,Z310,Z310⟩,⟨(R u75 Z1406 75),(R (R Z7252 u34 34) u98 98),(R u75 Z1406 75),(R u75 Z1406 75)⟩,Z2315,Z3447⟩,⟨⟨(R u75 Z557 75),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1631 32),Z7541,(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u50 (R u49 Z2524 49) 50),Z3825⟩,⟨⟨(R u50 Z901 50),(R (R Z6841 u34 34) u98 98),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1966,(R (R Z7751 u34 34) u98 98),Z1966,Z1966⟩,Z2870,Z4859⟩⟩,⟨⟨⟨Z160,Z5203,Z160,Z160⟩,⟨Z1194,Z7103,Z1194,Z1194⟩,Z2185,(R Z3208 u128 128)⟩,⟨⟨Z350,Z5830,Z350,Z350⟩,⟨(R u96 Z1457 96),(R Z7280 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2359 48),Z3559⟩,⟨⟨Z605,(R (R Z6566 u34 34) u98 98),Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7588 u34 34) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2646,Z3866⟩,⟨⟨Z980,(R Z6870 u116 116),Z980,Z980⟩,⟨Z2002,(R (R Z7767 u34 34) u98 98),Z2002,Z2002⟩,(R u50 Z2964 50),Z5014⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5266,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1278 u17 17) u57 57),Z7145,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,Z2229,Z3320⟩,⟨⟨Z405,(R (R Z6062 u34 34) u98 98),Z405,Z405⟩,⟨(R u32 Z1531 32),(R (R (R Z7444 u34 34) u77 77) u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2406 48),Z3651⟩,⟨⟨Z677,Z6740,Z677,Z677⟩,⟨Z1815,(R (R (R Z7690 u34 34) u89 89) u98 98),Z1815,Z1815⟩,Z2749,Z4212⟩,⟨⟨Z1023,(R Z6932 u77 77),Z1023,Z1023⟩,⟨Z2028,Z7814,Z2028,Z2028⟩,(R u127 Z3030 127),Z5063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5122,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1127 85),(R (R Z7000 u34 34) u98 98),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2079,(R (R Z3104 u116 116) u128 128)⟩,⟨⟨Z272,Z5393,Z272,Z272⟩,⟨(R Z1358 u89 89),(R (R Z7217 u34 34) u98 98),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u112 Z2286 112),Z3394⟩,⟨⟨Z491,(R Z6294 u77 77),Z491,Z491⟩,⟨(R u96 Z1600 96),(R (R Z7522 u34 34) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2480 112),Z3758⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6799,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1920,(R (R Z7739 u34 34) u98 98),Z1920,Z1920⟩,(R u127 Z2827 127),Z4758⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5151,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1177 85),(R (R Z7076 u77 77) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2143,Z3165⟩,⟨⟨Z323,Z5658,Z323,Z323⟩,⟨(R u32 Z1426 32),(R (R Z7256 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2332,Z3460⟩,⟨⟨(R u75 Z562 75),(R (R Z6538 u34 34) u98 98),(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u32 Z1642 32),Z7545,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3832⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6845 u34 34) u98 98),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1974,(R (R (R Z7755 u34 34) u98 98) u116 116),Z1974,Z1974⟩,(R (R Z2891 u116 116) u128 128),Z4864⟩⟩,⟨⟨⟨Z164,Z5230,Z164,Z164⟩,⟨(R u32 Z1221 32),(R Z7126 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2189,(R u127 Z3250 127)⟩,⟨⟨Z354,Z5858,Z354,Z354⟩,⟨Z1473,Z7290,Z1473,Z1473⟩,(R u112 Z2375 112),Z3613⟩,⟨⟨Z622,Z6610,Z622,Z622⟩,⟨Z1770,(R (R Z7592 u34 34) u98 98),Z1770,Z1770⟩,(R u113 Z2712 113),Z3871⟩,⟨⟨(R Z988 u81 81),Z6879,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2014,Z7774,Z2014,Z2014⟩,Z2984,Z5029⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5272,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1312,(R Z7158 u116 116),Z1312,Z1312⟩,(R u75 Z2235 75),Z3324⟩,⟨⟨(R u1 Z415 1),(R Z6110 u77 77),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1535 32),(R (R (R Z7448 u34 34) u77 77) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u127 (R u112 Z2430 112) 127),Z3666⟩,⟨⟨Z697,Z6746,Z697,Z697⟩,⟨Z1828,(R (R (R Z7694 u34 34) u89 89) u98 98),Z1828,Z1828⟩,Z2780,Z4452⟩,⟨⟨(R Z1038 u116 116),(R Z6941 u77 77),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u48 Z2038 48),(R Z7820 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3034,Z5068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23893 ok23893)
