import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27823 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 6641539521041959993372) (lf 1126035154961088580) (lf 1155209)) (node (lf 130304007577741) (lf 1157509776561881108) (lf 130304007577741) (lf 130304007577741)) (node (lf 6040436811) (lf 1107960283043233800) (lf 6040436811) (lf 6040436811)) (node (lf 132507057627309) (lf 945838392502534166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898509) (lf 8855274911780210950174) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 891802896977936420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6040502355) (lf 97865930522636) (lf 6040502355) (lf 6040502355)) (node (lf 139105067032763) (lf 747687705479266340) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7969714099905612644488) (lf 9371846809433940754486) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622825) (lf 1157562555134066738) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 1125977980356034574) (lf 5973286937) (lf 5973286937)) (node (lf 3391789) (lf 9224137740059081523238) (lf 3391789) (lf 3391789))) (node (node (lf 1319071) (lf 747686057956655112) (lf 1319071) (lf 1319071)) (node (lf 12819325111) (lf 141303082762348) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 9002902902068126203924) (lf 6376087631) (lf 6376087631)) (node (lf 6198808649475800924176) (lf 1098971775352291370) (lf 6198808649475800924176) (lf 6198808649475800924176)))) (node (node (node (lf 10268844169) (lf 8043555121041219354652) (lf 13556891722) (lf 10268844169)) (node (lf 61026049777679) (lf 1125981279361122324) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989769868) (lf 9224434961141814099976) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389599349) (lf 7748371185964799000602) (lf 8389599349) (lf 8389599349))) (node (node (lf 7674638256168252833928) (lf 9372026940224896368670) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 1157522971909570598) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 111060070252556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445872513900345000124) (lf 8707664933691781955620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119857371906203) (lf 9371909862027747311674) (lf 119857371906203) (lf 119857371906203)) (node (lf 138001394393267) (lf 141303619682372) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978075) (lf 137448483930126) (lf 67626206978075) (lf 67626206978075)) (node (lf 3457359) (lf 909818391576526886) (lf 3457359) (lf 3457359))) (node (node (lf 29689901285415) (lf 1157509776025010188) (lf 29689901285415) (lf 29689901285415)) (node (lf 1564833) (lf 76974940848136) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 1098959680724385812) (lf 14966972575) (lf 14966972575)) (node (lf 7822176171160722800656) (lf 9224281861844227407922) (lf 7822176171160722800656) (lf 7822176171160722800656)))) (node (node (node (lf 24191134990349) (lf 9297996768450533867548) (lf 9076861049233799479378) (lf 24191134990349)) (node (lf 3288703017) (lf 1157560354231730198) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 81373255860236) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827109511223) (lf 765696606430642202) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295474325) (lf 9372080991117006307372) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841239) (lf 801734202965245994) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 8707529813608332689422) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056881) (lf 9076689887159191650340) (lf 1056881) (lf 1056881))) (node (node (lf 103914386186389) (lf 9372081008709192351820) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224218816401005428890) (lf 1157540566511796298) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003676356819) (lf 90169885884436) (lf 138003676356819) (lf 138003676356819)) (node (lf 3539301) (lf 801734199542693930) (lf 3539301) (lf 3539301))) (node (node (lf 101716168335525) (lf 88520082178060) (lf 101716168335525) (lf 101716168335525)) (node (lf 5704884293) (lf 693629113969360904) (lf 5704884293) (lf 5704884293)) (node (lf 1810593) (lf 738672809643114518) (lf 1810593) (lf 1810593)) (node (lf 9371783738148436525072) (lf 909835981346619460) (lf 9371783738148436525072) (lf 9371783738148436525072)))) (node (node (node (lf 43433863553039) (lf 9371720695450234617886) (lf 1126029657402884204) (lf 43433863553039)) (node (lf 32439284441139) (lf 10805788698) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 738667312084975628) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445950812216) (lf 111061009776666) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782210711) (lf 9298086850338686091310) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 1157560355573907498) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 7305658328797149446158) (lf 135804116164759) (lf 135804116164759)) (node (lf 3522833) (lf 135250937036836) (lf 3522833) (lf 3522833))) (node (node (lf 86441664234464075638292494) (lf 9372026971011221946454) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685058221) (lf 1062964971585765458) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 7453286327881157722132) (lf 6241820749) (lf 6241820749)) (node (lf 3473789) (lf 9076689890457726533674) (lf 3473789) (lf 3473789))) (node (node (lf 12550791339) (lf 141296774184974) (lf 12550791339) (lf 12550791339)) (node (lf 40136939708425) (lf 765686708007419912) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941675) (lf 9076599807470062682134) (lf 1941675) (lf 1941675)) (node (lf 7526983234382605828120) (lf 115456103563332) (lf 7526983234382605828120) (lf 7526983234382605828120))))) (node (node (node (node (lf 1351821) (lf 7600770212876601507868) (lf 115462009143366) (lf 1351821)) (node (lf 6936768500368374268044) (lf 801729254290505748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119860593524939) (lf 9002902895471056437256) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574767) (lf 134150485868566) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849072140) (lf 7600959365160463040542) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702591025331) (lf 17248321572) (lf 134702591025331) (lf 134702591025331)) (node (lf 14363033811) (lf 891789696731480076) (lf 14363033811) (lf 14363033811)) (node (lf 2072701) (lf 765702101170208804) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 9372026953419035902006) (lf 1269787) (lf 1269787)) (node (lf 33539064422427) (lf 115459526115396) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885015) (lf 891790798927478798) (lf 16711885015) (lf 16711885015)) (node (lf 3359031) (lf 9224173768856100552742) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 909815644542287880) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1126029660020228204) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 909808495971876884) (lf 8523604055) (lf 8523604055)) (node (lf 7379400270195359711248) (lf 891810587452407858) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 13490135177) (lf 7600842270470639566876) (lf 1062960570116702282) (lf 13490135177)) (node (lf 105015105904807) (lf 765700457405693974) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062970472298815628) (lf 639588117464072204) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 66528305913909) (lf 9076536759274302636058) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 9372080988917983051816) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 1157533967026012198) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785941) (lf 115458116829196) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827243729007) (lf 945846087204765732) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1286173) (lf 9371927876426256826426) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 1157536168196784198) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626341195803) (lf 82473304375316) (lf 67626341195803) (lf 67626341195803)) (node (lf 3424599) (lf 11140972582) (lf 3424599) (lf 3424599))) (node (node (lf 100617059377319) (lf 801729253753634828) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548449) (lf 9224002615577585745928) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 6051225692985136201750) (lf 761945) (lf 761945)) (node (lf 7600833256674315042832) (lf 129754318340146) (lf 7600833256674315042832) (lf 7600833256674315042832)))) (node (node (node (lf 10537279629) (lf 8043735265026314502172) (lf 15838593132) (lf 10537279629)) (node (lf 7583703081) (lf 747686059164614682) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 675616914483101708) (lf 122609439694991) (lf 122609439694991)) (node (lf 69277219209270) (lf 8707664928194223816730) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 1237015) (lf 7600878309163263246382) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 891806195512819754) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 82472901722126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105585) (lf 8707773020082839044132) (lf 2105585) (lf 2105585))) (node (node (lf 8117414157133615939732) (lf 9298140911126400680014) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124061) (lf 1062960571391770698) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 8707610881700160389140) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 945849385739649066) (lf 3482023) (lf 3482023))) (node (node (lf 6789194545579406164104) (lf 725160913396727822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47284235075655) (lf 7748371176069194350600) (lf 47284235075655) (lf 47284235075655)) (node (lf 2105553) (lf 91269531746326) (lf 2105553) (lf 2105553)) (node (lf 9371873810140984098832) (lf 1098987168514752580) (lf 9371873810140984098832) (lf 9371873810140984098832)))) (node (node (node (lf 42884040622095) (lf 8855220868584682405918) (lf 42884040622095) (lf 42884040622095)) (node (lf 102816619602099) (lf 88521021702170) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448525) (lf 6272640659568023879692) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315055288) (lf 134150754304026) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117659959230615) (lf 9371927869829187059758) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639541) (lf 141299190104114) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 765690006542303246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490073) (lf 9224434976534976888868) (lf 3490073) (lf 3490073))) (node (node (lf 122606218076303) (lf 9372063014101892137072) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091053) (lf 1126015366369067090) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 891794094777991188) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 9076707904856236048426) (lf 3383707) (lf 3383707))) (node (node (lf 24741897609229) (lf 945844441963970574) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 765686710825992200) (lf 48933166948361) (lf 48933166948361)) (node (lf 137454792818858) (lf 10066886678) (lf 137454792818858) (lf 137454792818858)) (node (lf 7600842268271616311320) (lf 901188) (lf 7600842268271616311320) (lf 7600842268271616311320))))) (node (node (node (node (lf 22541666230281) (lf 8855148809891132719132) (lf 134153707094086) (lf 22541666230281)) (node (lf 1433647) (lf 945844442366623764) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 9224281838754483224584) (lf 42336231399437) (lf 42336231399437)) (node (lf 69276749652014) (lf 9076861016248450646038) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 97316511015053) (lf 9298086841542593069086) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322573477) (lf 1157559255659610148) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 1062926485121695756) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792889672658288700) (lf 93469494558756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738740763) (lf 7896134307331279798330) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624193450027) (lf 129753177489476) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564368537) (lf 9224281842053018107918) (lf 14564368537) (lf 14564368537)) (node (lf 3408193) (lf 11140628518) (lf 3408193) (lf 3408193))) (node (node (lf 28590255439909) (lf 17248092168) (lf 28590255439909) (lf 28590255439909)) (node (lf 17114325167) (lf 141304022384750) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 129752305074196) (lf 14967070935) (lf 14967070935)) (node (lf 6198817656675055681552) (lf 1062947375842623538) (lf 6198817656675055681552) (lf 6198817656675055681552)))) (node (node (node (lf 110512261177481) (lf 8043600157037493141532) (lf 9076897073632771997770) (lf 110512261177481)) (node (lf 7010555477762724118670) (lf 1157533965952270358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104534087) (lf 8707502790911056789516) (lf 52232104534087) (lf 52232104534087)) (node (lf 136905641074869) (lf 747682205102555162) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46182978224149) (lf 8043618180232095678508) (lf 46182978224149) (lf 46182978224149)) (node (lf 93696104730989123407855638) (lf 1157540564095877158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109332) (lf 9396142092) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153061709118619870) (lf 1098968476817063972) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 33537051025421) (lf 9298086864632337252424) (lf 33537051025421) (lf 33537051025421)) (node (lf 102816351084699) (lf 17248600134) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626072629275) (lf 693635711039127572) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375457) (lf 1107976775717994534) (lf 3375457) (lf 3375457))) (node (node (lf 12215238823) (lf 945832893064945676) (lf 12215238823) (lf 12215238823)) (node (lf 2105529) (lf 8707502788712033533960) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 693636813369327638) (lf 1827037) (lf 1827037)) (node (lf 7527055287578597376016) (lf 137450899849266) (lf 7527055287578597376016) (lf 7527055287578597376016)))) (node (node (node (lf 11611119757) (lf 9298140883638609985564) (lf 16375513198) (lf 11611119757)) (node (lf 11879702673) (lf 801729254693158938) (lf 11879702673) (lf 11879702673)) (node (lf 936862535504150670) (lf 675616917301673996) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140204310192311) (lf 909811792090791962) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447049751) (lf 9371783754641110941742) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 1157540564364312618) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 693632412504244238) (lf 135804250415303) (lf 135804250415303)) (node (lf 3514795) (lf 9224281854147646013476) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 9372026966613175435342) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107765) (lf 1098989370558283850) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 7453250299084138692628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 1098971775351947306) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 1157509776159227918) (lf 1400875) (lf 1400875)) (node (lf 5772001351) (lf 6272640657369000624136) (lf 5772001351) (lf 5772001351)) (node (lf 892997) (lf 93468555034646) (lf 892997) (lf 892997)) (node (lf 6198808653873847435288) (lf 13556596804) (lf 6198808653873847435288) (lf 6198808653873847435288)))) (node (node (node (lf 95668115996815) (lf 6863008537417445982238) (lf 95668115996815) (lf 95668115996815)) (node (lf 12483739827) (lf 1125988427864424474) (lf 12483739827) (lf 12483739827)) (node (lf 14027432137) (lf 765688907030675468) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979451) (lf 9224434971037418749978) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 31337759285257) (lf 9371765743541136310324) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 945853789087875122) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 8707664921597154050062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440925) (lf 9076897052742051069988) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 88520619204628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 2105454) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 1062930883168206868) (lf 14832853149) (lf 14832853149)) (node (lf 5829855753602429288464) (lf 129753781469226) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 33538124849165) (lf 1062938032275816462) (lf 33538124849165) (lf 33538124849165)) (node (lf 114362699792520) (lf 7453286321284087955464) (lf 114362699792520) (lf 114362699792520)) (node (lf 68727060930637) (lf 1107967979624628246) (lf 68727060930637) (lf 68727060930637)) (node (lf 9371783742546483036184) (lf 129749754937412) (lf 9371783742546483036184) (lf 9371783742546483036184))))) (node (node (node (node (lf 21991843299337) (lf 7379454319987958022172) (lf 115462277578826) (lf 21991843299337)) (node (lf 25841409253391) (lf 88520619048980) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458639373) (lf 134149546344456) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663525040) (lf 6272631660065350516762) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 6493974569610265067656) (lf 8855419026968287068190) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702322458773) (lf 1157562554194542628) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158293) (lf 1125976880844406796) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067180221) (lf 801730898189238308) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 49481915809819) (lf 9371873833230728282170) (lf 49481915809819) (lf 49481915809819)) (node (lf 67623924883483) (lf 17247879236) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 129751902421006) (lf 1794139) (lf 1794139)) (node (lf 3522881) (lf 7453376409769309945894) (lf 3522881) (lf 3522881))) (node (node (lf 12148121765) (lf 725157614727577612) (lf 12148121765) (lf 12148121765)) (node (lf 96718788214909369626001440) (lf 5460866824533992112136) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 137448886583316) (lf 14967038159) (lf 14967038159)) (node (lf 7526983229984559317008) (lf 108863597101106) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 24740957921293) (lf 7822257242551085383708) (lf 134154512400466) (lf 24740957921293)) (node (lf 855780697969049742) (lf 10805755926) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197523471) (lf 5682263784414951669772) (lf 61028197523471) (lf 61028197523471)) (node (lf 136355885252788) (lf 9224119719063502241818) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 12147957909) (lf 9371900847131911159852) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669491) (lf 91270270533670) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 9224434963340837355532) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105473) (lf 7748524313849688014884) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280084) (lf 8043708269816829296716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 1107994370789785670) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439179) (lf 6125057704176870785044) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490145) (lf 7453286339975785627690) (lf 3490145) (lf 3490145))) (node (node (lf 31338833174537) (lf 10805673996) (lf 31338833174537) (lf 31338833174537)) (node (lf 9445588753034933305504) (lf 9224038644374604775432) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 7453223278585886048278) (lf 1826977) (lf 1826977)) (node (lf 9371729694952907980816) (lf 9224434984231558283314) (lf 9371729694952907980816) (lf 9371729694952907980816)))) (node (node (node (lf 918828892453732493) (lf 8043537107742221467678) (lf 137455329034356) (lf 918828892453732493)) (node (lf 11879653521) (lf 909815645750247450) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 6272631652368769122316) (lf 5436465229) (lf 5436465229)) (node (lf 136356019486902) (lf 1098962979258925082) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 47282624118807) (lf 7600977388355065577518) (lf 47282624118807) (lf 47282624118807)) (node (lf 9076626847213796245654) (lf 1157554858015686698) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068499) (lf 9224065669270903930894) (lf 135804653068499) (lf 135804653068499)) (node (lf 3408145) (lf 9224317882944665042980) (lf 3408145) (lf 3408145))) (node (node (lf 52228882915343) (lf 9372081013107238862932) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107381) (lf 1126010968322555978) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 765693307895758868) (lf 6241869909) (lf 6241869909)) (node (lf 3375485) (lf 108863060230186) (lf 3375485) (lf 3375485))) (node (node (lf 3892690987) (lf 765700456868823054) (lf 3892690987) (lf 3892690987)) (node (lf 14362935495) (lf 8707610875103090622472) (lf 14362935495) (lf 14362935495)) (node (lf 565285) (lf 801723201607843862) (lf 565285) (lf 565285)) (node (lf 8043483061248158040088) (lf 1107996566926999620) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 113261375897743) (lf 7600896314765679738910) (lf 113261375897743) (lf 113261375897743)) (node (lf 33538661834773) (lf 765702107411333156) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 765688909849247756) (lf 1728595) (lf 1728595)) (node (lf 68177976049722) (lf 6272640672762163413028) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 84628054252200188107194376) (lf 9372080995515052818484) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 1157559256599134258) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 1062927584633323534) (lf 5973401625) (lf 5973401625)) (node (lf 3490079) (lf 93469628776486) (lf 3490079) (lf 3490079))) (node (node (lf 270367) (lf 725157614459142152) (lf 270367) (lf 270367)) (node (lf 4228309023) (lf 16778535034) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 1125981278890917908) (lf 16980353229) (lf 16980353229)) (node (lf 7822104113566684741648) (lf 137450362978346) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 95119232770189) (lf 1157560353694859278) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9127362568) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 891795196973989910) (lf 16980484269) (lf 16980484269)) (node (lf 9372080980121890029592) (lf 134148204118084) (lf 9372080980121890029592) (lf 9372080980121890029592)))))) (node (node (node (node (node (lf 1220745) (lf 6715326497336932417564) (lf 7748542346939895201862) (lf 1220745)) (node (lf 130304812884133) (lf 747686058761961492) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893214411) (lf 1125974681821151240) (lf 13893214411) (lf 13893214411)) (node (lf 139104127393965) (lf 9224317875248083648534) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 9150422816960100646942) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593222676) (lf 909817295487451172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410953392339) (lf 801717706868277260) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204578660539) (lf 9076545771971115532324) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7969822190145161576596) (lf 9371864823832450269238) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 108856349327393) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 7453376396575170412558) (lf 8120901657) (lf 8120901657)) (node (lf 3457325) (lf 97867675353126) (lf 3457325) (lf 3457325))) (node (node (lf 1319069) (lf 765700456466169864) (lf 1319069) (lf 1319069)) (node (lf 12819325103) (lf 1157559260491448428) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 9224263830953043476500) (lf 8523604059) (lf 8523604059)) (node (lf 6420169578360718196752) (lf 1107978974741250090) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 11342585993) (lf 9297933718055750565916) (lf 134153975529546) (lf 11342585993)) (node (lf 97318524510375) (lf 1157509776696098838) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062963875027697804) (lf 1107960283043577864) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727597867093) (lf 90170288537626) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 9371765736944066543656) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 91270270189606) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 8707773006888699510796) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445872513899808129212) (lf 9224173767756588924964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 981886983952629915) (lf 8855419042361449857082) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399583387) (lf 141303753916484) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909905995) (lf 9076861011850404134926) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391829) (lf 9002920926362240368678) (lf 3391829) (lf 3391829))) (node (node (lf 3087335463) (lf 738678858970333196) (lf 3087335463) (lf 3087335463)) (node (lf 2105535) (lf 8707493781512778776584) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 1107966880113344532) (lf 17114587295) (lf 17114587295)) (node (lf 8043537100045640073232) (lf 115460666966066) (lf 8043537100045640073232) (lf 8043537100045640073232)))) (node (node (node (lf 41783321034765) (lf 9371783744745506291740) (lf 1108000964973805650) (lf 41783321034765)) (node (lf 3288702993) (lf 1125988427595989014) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 8707529812508821061644) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440148023) (lf 9076563780872066908186) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117110136348821) (lf 7822230230848925761582) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322675) (lf 1157522972178006058) (lf 135802505322675) (lf 135802505322675)) (node (lf 65426781003799) (lf 9224038647673139658766) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105599) (lf 9224263839749136498724) (lf 2105599) (lf 2105599))) (node (node (lf 121506572230805) (lf 8043744299713359953998) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 13557309514) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 738671710131486740) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408241) (lf 9076599818465178959914) (lf 3408241) (lf 3408241))) (node (node (lf 92919941079177) (lf 1157559254048997388) (lf 92919941079177) (lf 92919941079177)) (node (lf 46184589230149) (lf 84671522357256) (lf 46184589230149) (lf 46184589230149)) (node (lf 1777873) (lf 9224110709665224228886) (lf 1777873) (lf 1777873)) (node (lf 7600959357463881646096) (lf 945864778902454340) (lf 7600959357463881646096) (lf 7600959357463881646096)))) (node (node (node (lf 43433863667727) (lf 7379481342685233922078) (lf 1126034055449444462) (lf 43433863667727)) (node (lf 3624304691) (lf 17248239642) (lf 3624304691) (lf 3624304691)) (node (lf 7583965257) (lf 9002749775282748817420) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070710259286072) (lf 9224317877447106904090) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 100066162573463) (lf 9371873826633658515502) (lf 100066162573463) (lf 100066162573463)) (node (lf 8120639543) (lf 1125993376136511530) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 7453232281387094294542) (lf 135804653068487) (lf 135804653068487)) (node (lf 3408153) (lf 137449960325156) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614550798358) (lf 9372081014206750490710) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685058205) (lf 1157554860700041298) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 7748434233061047418900) (lf 8389369941) (lf 8389369941)) (node (lf 3506557) (lf 111062083518506) (lf 3506557) (lf 3506557))) (node (node (lf 102266259734699) (lf 891801246435426318) (lf 102266259734699) (lf 102266259734699)) (node (lf 44535120453641) (lf 7305676339897124077576) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056395) (lf 9224173760060007530518) (lf 2056395) (lf 2056395)) (node (lf 8043492068447412797464) (lf 1098993765584617540) (lf 8043492068447412797464) (lf 8043492068447412797464))))) (node (node (node (node (lf 1351829) (lf 7822131141761518780444) (lf 945864780781600838) (lf 1351829)) (node (lf 8707709976289488486564) (lf 88520618704916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 111059801817096) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 135249997512726) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907429036952849072136) (lf 8043681222930297585694) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103915996995749) (lf 1062939682818326564) (lf 103915996995749) (lf 103915996995749)) (node (lf 14631469267) (lf 909804095509397516) (lf 14631469267) (lf 14631469267)) (node (lf 68727732084845) (lf 7305676355290286866468) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437673631771) (lf 9372062982216054931510) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624059232283) (lf 557089) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384921) (lf 9224263827654508593166) (lf 14564384921) (lf 14564384921)) (node (lf 3408183) (lf 891803990382641190) (lf 3408183) (lf 3408183))) (node (node (lf 3020234789) (lf 945844441561317384) (lf 3020234789) (lf 3020234789)) (node (lf 12819292319) (lf 1157562559026380908) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 9224281845351552991252) (lf 6376054815) (lf 6376054815)) (node (lf 7600761199080276983824) (lf 909824986230325298) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 13490266249) (lf 6862999529118679597084) (lf 9076861044835752968266) (lf 13490266249)) (node (lf 96218744414351) (lf 801729254424723478) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 7305550241306580729868) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 9224110711864247484442) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 7527055302971760164908) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 909818394999078950) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 945832894944395276) (lf 134704470319253) (lf 134704470319253)) (node (lf 115457138711704186634616894) (lf 11006410788) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15944730714125) (lf 9372026955618059157562) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001528610995) (lf 945864784204152902) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694859) (lf 8707538824106122330132) (lf 67626072694859) (lf 67626072694859)) (node (lf 3359067) (lf 134151559610406) (lf 3359067) (lf 3359067))) (node (node (lf 100067236446375) (lf 88520081833996) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105533) (lf 639585918440816648) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 693636810550755350) (lf 1056857) (lf 1056857)) (node (lf 8043555114444149587984) (lf 11946278962) (lf 8043555114444149587984) (lf 8043555114444149587984)))) (node (node (node (lf 11611021453) (lf 9371900838335818137628) (lf 134156257230956) (lf 11611021453)) (node (lf 7583703057) (lf 1157516374034399258) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 7748308127873434304524) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672215) (lf 801725403449671706) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650343447) (lf 9371765740242601426990) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 909820594022334506) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 8707538820807587446798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3416479) (lf 909817292064899108) (lf 3416479) (lf 3416479))) (node (node (lf 8117414157133615939724) (lf 9371927887421373104206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107771) (lf 1157554860163170378) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 9224119715764967358484) (lf 138003407855771) (lf 138003407855771)) (node (lf 3506545) (lf 11409063978) (lf 3506545) (lf 3506545))) (node (node (lf 828759099802173604) (lf 725162012908371982) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 47284235075655) (lf 90169080578056) (lf 47284235075655) (lf 47284235075655)) (node (lf 1712289) (lf 747680008897871894) (lf 1712289) (lf 1712289)) (node (lf 9372026932528314974224) (lf 1107994367903711300) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 42884040736783) (lf 9371729702649489375262) (lf 42884040736783) (lf 42884040736783)) (node (lf 102266796671155) (lf 1098966830100152346) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448521) (lf 747674508521160716) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410180837560) (lf 135250265948186) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117659959279767) (lf 9150666020136072118318) (lf 117659959279767) (lf 117659959279767)) (node (lf 3825541145) (lf 891810593559330866) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 93468018163726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522841) (lf 1098968476817408036) (lf 3522841) (lf 3522841))) (node (node (lf 105014031999119) (lf 9372081028500401651824) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091037) (lf 1157562557281550418) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 909808493555908628) (lf 14832853205) (lf 14832853205)) (node (lf 3506559) (lf 115460130095146) (lf 3506559) (lf 3506559))) (node (node (lf 59926403964965) (lf 1157540562485264398) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 9076563770976462258184) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 1062931982679834646) (lf 1941613) (lf 1941613)) (node (lf 9371729699350954491928) (lf 16375513156) (lf 9371729699350954491928) (lf 9371729699350954491928))))) (node (node (node (node (lf 40133852274697) (lf 9150296715071022415900) (lf 135253218738246) (lf 40133852274697)) (node (lf 26941189349415) (lf 17248190484) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132458688525) (lf 115457848393736) (lf 51132458688525) (lf 51132458688525)) (node (lf 61580100878382) (lf 1107967979624972310) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 114908697059469) (lf 9371873817837565493278) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573461) (lf 1157560355171254308) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995625029) (lf 76973196476428) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 765702103988781092) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31887850700827) (lf 8043708259921224646714) (lf 31887850700827) (lf 31887850700827)) (node (lf 32439015923739) (lf 141303082745924) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 115458251046926) (lf 16711885001) (lf 16711885001)) (node (lf 3440961) (lf 91266847637542) (lf 3440961) (lf 3440961))) (node (node (lf 99517413531813) (lf 88519813742600) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 1157560360539963508) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 9933013012) (lf 14967070927) (lf 14967070927)) (node (lf 6346391609265000529936) (lf 97863917404210) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 110512261243017) (lf 9371765730346996776988) (lf 9224480033421971603530) (lf 110512261243017)) (node (lf 855780697969082534) (lf 909815645481811990) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 61028197556295) (lf 639588120282644492) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664330421) (lf 91269800181786) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46182978256917) (lf 9371783753541599313964) (lf 46182978256917) (lf 46182978256917)) (node (lf 93696104730989123407757334) (lf 11141390374) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 134149814779916) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445881521099733975230) (lf 1107975676206022692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51129237069837) (lf 9371873840927309676616) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001260109995) (lf 108862456578118) (lf 138001260109995) (lf 138001260109995)) (node (lf 104575551798932480008470554) (lf 84672327663636) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3408225) (lf 1125991174495911974) (lf 3408225) (lf 3408225))) (node (node (lf 1384489) (lf 945844441829752844) (lf 1384489) (lf 1384489)) (node (lf 1450145) (lf 7453151213295266594824) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 9002704744784033169430) (lf 1827033) (lf 1827033)) (node (lf 7600842263873569800208) (lf 1062947375977168946) (lf 7600842263873569800208) (lf 7600842263873569800208)))) (node (node (node (lf 13758603405) (lf 9371927859933582409756) (lf 16509747310) (lf 13758603405)) (node (lf 16174686383) (lf 1157522971104264218) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 693631312992616460) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139654621749462) (lf 945840589646626842) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 29688827412503) (lf 7600959373956556062766) (lf 29688827412503) (lf 29688827412503)) (node (lf 7010591510958326464662) (lf 11409825834) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 84671925010446) (lf 119311441649815) (lf 119311441649815)) (node (lf 3547567) (lf 115459727441956) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870935) (lf 9372062995410194464846) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094009373) (lf 1157559258209747018) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 7748398204264028389396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473785) (lf 1107978974740906026) (lf 3473785) (lf 3473785))) (node (node (lf 32438747504683) (lf 738678859104550926) (lf 32438747504683) (lf 32438747504683)) (node (lf 118211393167559) (lf 747672309497905160) (lf 118211393167559) (lf 118211393167559)) (node (lf 892965) (lf 8707628897198181531670) (lf 892965) (lf 892965)) (node (lf 6862891440528599253016) (lf 1062960569982206020) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 113260302041231) (lf 8043600158137004769310) (lf 113260302041231) (lf 113260302041231)) (node (lf 1482805) (lf 1157562553523453978) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 7305676342096147333132) (lf 16174948553) (lf 16174948553)) (node (lf 68727731871803) (lf 1098962979259269146) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 48929945329673) (lf 8043618184630142189620) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639145) (lf 1157540564901183538) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 909805195021025294) (lf 5973401685) (lf 5973401685)) (node (lf 3490077) (lf 9224480012531250675748) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627843104910) (lf 111061479989322) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 16375881844) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 81371242987540) (lf 14832804045) (lf 14832804045)) (node (lf 6198790635077291409424) (lf 11409408042) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 90673421238059478307602444) (lf 88520216395790) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118760746303624) (lf 97865662087176) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727060930605) (lf 1125982378402545686) (lf 68727060930605) (lf 68727060930605)) (node (lf 7600977376260437671960) (lf 1099008059235991620) (lf 7600977376260437671960) (lf 7600977376260437671960))))) (node (node (node (node (lf 39584029343753) (lf 8043537106642709839900) (lf 8707809069770579001418) (lf 39584029343753)) (node (lf 61026049810471) (lf 1157559254585868308) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 135249057988616) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663295664) (lf 738675005847797786) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7674566190327676371080) (lf 9150566932148176764958) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 6936804533563976614036) (lf 765703206922960934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 7748524300655548481548) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664527037) (lf 7453286336677250744356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120409073885339) (lf 8043735281518988918842) (lf 120409073885339) (lf 120409073885339)) (node (lf 94905178124558541550665770) (lf 134148203773985) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398278219) (lf 9530359822) (lf 51133398278219) (lf 51133398278219)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567))) (node (node (lf 98967590600869) (lf 1157506477490077708) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 6272523563778688778248) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 1062930883302752276) (lf 17114587351) (lf 17114587351)) (node (lf 7600770206279531741200) (lf 9224263847445717893170) (lf 7600770206279531741200) (lf 7600770206279531741200)))) (node (node (node (lf 42333143965709) (lf 8043618171436002656284) (lf 137453047332946) (lf 42333143965709)) (node (lf 855780147877691534) (lf 17248206870) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 6567707499954620760076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554908508340) (lf 765696603612069914) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 14295441557) (lf 8043744281021662281772) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 1157559255793827878) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 1098955282677874700) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056895) (lf 108862657576996) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736280076) (lf 9371927886321861476428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 1157560357452955718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139091) (lf 6567779561946705330196) (lf 138003542139091) (lf 138003542139091)) (node (lf 3514795) (lf 7748434245155675324458) (lf 3514795) (lf 3514795))) (node (node (lf 10920724719606218145800) (lf 17248124940) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 46734412161093) (lf 7453160220494521352200) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 7748371183765775745046) (lf 1810649) (lf 1810649)) (node (lf 9371765723749927010320) (lf 1107983372787761202) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 1171471) (lf 6862963501421172195358) (lf 137455463252086) (lf 1171471)) (node (lf 16174686377) (lf 1157536165243994138) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 738667309266403340) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371592886) (lf 1107970178647883802) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100615985504407) (lf 8043699246124900122670) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 93469293789226) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 90169483231246) (lf 122609976631447) (lf 122609976631447)) (node (lf 3440913) (lf 129753378816036) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431771) (lf 8855419057754612645974) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107373) (lf 1126010966175072330) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 9002776801278559600660) (lf 6241869901) (lf 6241869901)) (node (lf 3391869) (lf 8707755008982864412714) (lf 3391869) (lf 3391869))) (node (node (lf 102816082665643) (lf 1157518572252381198) (lf 102816082665643) (lf 102816082665643)) (node (lf 14362984647) (lf 747672312316477448) (lf 14362984647) (lf 14362984647)) (node (lf 1603345246266621988) (lf 97866601611286) (lf 1603345246266621988) (lf 1603345246266621988)) (node (lf 6198817661073102192664) (lf 1126010965704917060) (lf 6198817661073102192664) (lf 6198817661073102192664)))) (node (node (node (lf 1187857) (lf 7822257243650597011486) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1157518573728776228) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 9002776796880513089548) (lf 50033618231379) (lf 50033618231379)) (node (lf 69277487677498) (lf 747687702660694052) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 84122774184073) (lf 8043618185729653817398) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1157560356110778418) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 78072708104206) (lf 8120901717) (lf 8120901717)) (node (lf 3522847) (lf 8707628905994274553894) (lf 3522847) (lf 3522847))) (node (node (lf 270365) (lf 1157506477221642248) (lf 270365) (lf 270365)) (node (lf 8523341879) (lf 17249026170) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 108861583835156) (lf 14832738461) (lf 14832738461)) (node (lf 8043465042451602014224) (lf 1062942977930657834) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 130303739125925) (lf 1125988427059118094) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033081294923) (lf 1062924286098440200) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906480301) (lf 111060741341206) (lf 15906480301) (lf 15906480301)) (node (lf 6198817663272125448220) (lf 135247849963588) (lf 6198817663272125448220) (lf 6198817663272125448220)))))) (node (node (node (node (node (lf 1351817) (lf 6862900449926877265948) (lf 111063962566726) (lf 1351817)) (node (lf 130303739076749) (lf 765700457271476244) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698520779) (lf 108860778528776) (lf 14698520779) (lf 14698520779)) (node (lf 1135039063399170220) (lf 129752439291926) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 44531361898505) (lf 9297996769550045495326) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740197) (lf 945846092506480676) (lf 101716973740197) (lf 101716973740197)) (node (lf 119861130461395) (lf 9076599801972504543244) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846119099) (lf 9224119724561060380708) (lf 16846119099) (lf 16846119099))) (node (node (lf 7969822190145161576584) (lf 8855364996966898057270) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1531963) (lf 108862456250436) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 108861181181966) (lf 14564384981) (lf 14564384981)) (node (lf 3391797) (lf 801732000519438374) (lf 3391797) (lf 3391797))) (node (node (lf 1319065) (lf 801729253485199368) (lf 1319065) (lf 1319065)) (node (lf 12819325087) (lf 1108015258624950305) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 111060607123476) (lf 6376087583) (lf 6376087583)) (node (lf 6641530507245635469328) (lf 1125993373519167530) (lf 6641530507245635469328) (lf 6641530507245635469328)))) (node (node (node (lf 13490069641) (lf 9371720694350722990108) (lf 135253487173706) (lf 13490069641)) (node (lf 97318524510351) (lf 747686058896179222) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 5460875833932270125068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727597867061) (lf 738675008666370074) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 8043618178033072422952) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 141298384797734) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771155) (lf 909804097925365772) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445872510601273245884) (lf 891802890871013412) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 119859250954395) (lf 9150566947541339553850) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001394393243) (lf 137449758998596) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905947) (lf 9224434964440348983310) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424597) (lf 115459861659686) (lf 3424597) (lf 3424597))) (node (node (lf 3624206375) (lf 1157515273583230988) (lf 3624206375) (lf 3624206375)) (node (lf 1548473) (lf 630578722004631560) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 1125981278891261972) (lf 778329) (lf 778329)) (node (lf 6420241635954756255760) (lf 8707809056576439468082) (lf 6420241635954756255760) (lf 6420241635954756255760)))) (node (node (node (lf 41784394776589) (lf 8043699236229295472668) (lf 1126015363751723090) (lf 41784394776589)) (node (lf 7583703085) (lf 738678859909857306) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 9076464693983683182604) (lf 122609439695047) (lf 122609439695047)) (node (lf 69277286588502) (lf 801725400631099418) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 14295670933) (lf 9150395804158429397038) (lf 14295670933) (lf 14295670933)) (node (lf 100617327796375) (lf 93469293445162) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 6051207674188580175886) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105597) (lf 7748542328248197529636) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230797) (lf 9298122896727891165262) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124085) (lf 17248632906) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 747678906567671828) (lf 122610245001371) (lf 122610245001371)) (node (lf 3441009) (lf 891806189405896746) (lf 3441009) (lf 3441009))) (node (node (lf 97318121824393) (lf 1125988426924900364) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 693629116787933192) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 747680006079299606) (lf 2105561) (lf 2105561)) (node (lf 7600977371862391160848) (lf 13288128580) (lf 7600977371862391160848) (lf 7600977371862391160848)))) (node (node (node (lf 25290780835855) (lf 7600842271570151194654) (lf 1126035154961088622) (lf 25290780835855)) (node (lf 3892740147) (lf 1062938033081122842) (lf 3892740147) (lf 3892740147)) (node (lf 5436416017) (lf 9076536751577721241612) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070710125068344) (lf 129752707727386) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 117658348617879) (lf 9150539919346505515054) (lf 117658348617879) (lf 117658348617879)) (node (lf 3825639465) (lf 1157562554597195818) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 91268994875406) (lf 135804116066455) (lf 135804116066455)) (node (lf 3424537) (lf 1062939679395774500) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614550765582) (lf 9298239996915272777818) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091061) (lf 141301337931858) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 97866467393556) (lf 6241820701) (lf 6241820701)) (node (lf 3539325) (lf 909820590599782442) (lf 3539325) (lf 3539325))) (node (node (lf 1417261) (lf 909815644944941070) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 7453250292487068925960) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056363) (lf 891795194289618966) (lf 2056363) (lf 2056363)) (node (lf 9371657641756916432920) (lf 1126015363751493700) (lf 9371657641756916432920) (lf 9371657641756916432920))))) (node (node (node (node (lf 90169886736520) (lf 7895918118056491204636) (lf 129755660517446) (lf 90169886736520)) (node (lf 8707709976289488486540) (lf 891801246838079508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921869) (lf 8707773004689676255240) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438094895) (lf 137449020801046) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907429036952849055752) (lf 7600977379558972555294) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103915996995733) (lf 1157554857613033508) (lf 103915996995733) (lf 103915996995733)) (node (lf 14631485651) (lf 945832893065232396) (lf 14631485651) (lf 14631485651)) (node (lf 114852675792889672658419804) (lf 7453250307880231714852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50029859676187) (lf 9372080996614564446262) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576115755) (lf 1318980) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 111060204470286) (lf 14564368585) (lf 14564368585)) (node (lf 3359035) (lf 909818389160558630) (lf 3359035) (lf 3359035))) (node (node (lf 3557105701) (lf 10805641224) (lf 3557105701) (lf 3557105701)) (node (lf 17114325175) (lf 141303753916526) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 115458653700116) (lf 6375989279) (lf 6375989279)) (node (lf 8043483056850111528976) (lf 945853783786160178) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 92919001391241) (lf 8043591149838238384156) (lf 1098989367538335818) (lf 92919001391241)) (node (lf 105015105904783) (lf 1157522970835828758) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523139655) (lf 7748272099076415275020) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028053) (lf 6272640667264605274138) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 28589181566997) (lf 9371765739143089799212) (lf 28589181566997) (lf 28589181566997)) (node (lf 65424633258007) (lf 1157536166049300518) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269854716114) (lf 9076743917160580661260) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 115457138711704186097745982) (lf 1062939679261229092) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 33537051025429) (lf 9372080998813587701818) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911211163) (lf 1157540566243360838) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 675621315348185108) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391835) (lf 135251071254566) (lf 3391835) (lf 3391835))) (node (node (lf 11678318759) (lf 891801246301208588) (lf 11678318759) (lf 11678318759)) (node (lf 1515697) (lf 7453124191697502322696) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 84672461881366) (lf 729121) (lf 729121)) (node (lf 9371720687753653223440) (lf 134152364916786) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 13758505101) (lf 8855419025868775440412) (lf 135255768875116) (lf 13758505101)) (node (lf 11879702701) (lf 765700457674129434) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728646) (lf 82472767504396) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140204444672183) (lf 9076599809669085937690) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836387863) (lf 8043618181331607306286) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 1157536166317735978) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 675618016813301774) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 9002920925262728740900) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615890572) (lf 9150666037728258162766) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074925) (lf 111061479833674) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 765693305077186580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408249) (lf 1062942977796112426) (lf 3408249) (lf 3408249))) (node (node (lf 828759099802173576) (lf 1157507577135939598) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5235081287) (lf 738665113061720072) (lf 5235081287) (lf 5235081287)) (node (lf 9445732885817342951584) (lf 9224119716864478986262) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 9372080975723843518480) (lf 1126008766681628740) (lf 9372080975723843518480) (lf 9372080975723843518480)))) (node (node (node (lf 113810124972175) (lf 6862999530218191224862) (lf 113810124972175) (lf 113810124972175)) (node (lf 12215287987) (lf 1157559254988521498) (lf 12215287987) (lf 12215287987)) (node (lf 16174948559) (lf 91268860657676) (lf 16174948559) (lf 16174948559)) (node (lf 2056315) (lf 137449289236506) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 9372026949020989390894) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 909824992068845618) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 801718803561332750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375389) (lf 1107975676206366756) (lf 3375389) (lf 3375389))) (node (node (lf 7010483411371519295630) (lf 9372081032898448162936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298010295745849426076) (lf 17248911468) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853197) (lf 945837291111743508) (lf 14832853197) (lf 14832853197)) (node (lf 3539327) (lf 9002956957358282653738) (lf 3539327) (lf 3539327))) (node (node (lf 33538124898317) (lf 10805690382) (lf 33538124898317) (lf 33538124898317)) (node (lf 118761216090310) (lf 9224137723566407106568) (lf 118761216090310) (lf 118761216090310)) (node (lf 8389533805) (lf 82470754615318) (lf 8389533805) (lf 8389533805)) (node (lf 9371765728147973521432) (lf 16509747268) (lf 9371765728147973521432) (lf 9371765728147973521432))))) (node (node (node (node (lf 40134926016521) (lf 9297870667660967264284) (lf 137452242026566) (lf 40134926016521)) (node (lf 26941189316623) (lf 1062938032678469652) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710733) (lf 129751499767816) (lf 59928551710733) (lf 59928551710733)) (node (lf 69276682272814) (lf 1125982378402889750) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 97316511015049) (lf 8043735266125826129950) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025317) (lf 1125990074983677985) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 1098955282677530636) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792886373586534460) (lf 9076563786369625047076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 49480036745243) (lf 8855364999165921312826) (lf 49480036745243) (lf 49480036745243)) (node (lf 67623924949035) (lf 10805428292) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564270233) (lf 8707809036785230168078) (lf 14564270233) (lf 14564270233)) (node (lf 3473729) (lf 1107976775717650470) (lf 3473729) (lf 3473729))) (node (node (lf 11611218085) (lf 1157559253780561928) (lf 11611218085) (lf 11611218085)) (node (lf 516153) (lf 1126035157578367094) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 134150351650836) (lf 17114587355) (lf 17114587355)) (node (lf 6862900443329807499280) (lf 1107983372787417138) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 900812294652559497) (lf 7379535384781250838556) (lf 129756465823826) (lf 900812294652559497)) (node (lf 792729753094504590) (lf 1157536164975558678) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 43435743043599) (lf 9002650696090946486284) (lf 43435743043599) (lf 43435743043599)) (node (lf 138555110105300) (lf 747682207921127450) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 10537345173) (lf 7600977387255553949740) (lf 10537345173) (lf 10537345173)) (node (lf 101717107957927) (lf 17248337958) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854716052) (lf 137448349712396) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1153061709118423230) (lf 1125990074983940132) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 51131384569883) (lf 9372026963314640552008) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001260109979) (lf 141300532625478) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 693635713857699860) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440993) (lf 801734196724121642) (lf 3440993) (lf 3440993))) (node (node (lf 22542605918217) (lf 945832896219463692) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105521) (lf 81372987424776) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 738672806824542230) (lf 1827025) (lf 1827025)) (node (lf 8043564121643404345360) (lf 9003074055346641010738) (lf 8043564121643404345360) (lf 8043564121643404345360)))) (node (node (node (lf 13758734477) (lf 9372026939125384740892) (lf 16778215534) (lf 13758734477)) (node (lf 11879686313) (lf 88521021358106) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378695822) (lf 8707556834106585333772) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139654621749430) (lf 10335322138) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 47281013456919) (lf 8855337970971087274030) (lf 47281013456919) (lf 47281013456919)) (node (lf 9076653869361651925158) (lf 17248370730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 693632415322816526) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 8707809048879858073636) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915351) (lf 9372081009808703979598) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107757) (lf 1107996569813041226) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 93468420816916) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506553) (lf 1125993373518823466) (lf 3506553) (lf 3506553))) (node (node (lf 3087368235) (lf 747686058359308302) (lf 3087368235) (lf 3087368235)) (node (lf 117661570236615) (lf 7453232278088559411208) (lf 117661570236615) (lf 117661570236615)) (node (lf 958533) (lf 765694407407386646) (lf 958533) (lf 958533)) (node (lf 7379400274593406222360) (lf 111058056986692) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 113261375783055) (lf 9371765731446508404766) (lf 113261375783055) (lf 113261375783055)) (node (lf 31339638579237) (lf 747687708901818404) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 7453250294686092181516) (lf 14027399313) (lf 14027399313)) (node (lf 69827243499579) (lf 1107970178648227866) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107210772) (lf 9371864822732938641460) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 17248436274) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 945833992576860174) (lf 5973401673) (lf 5973401673)) (node (lf 3359007) (lf 6567806593440074252326) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140627843072142) (lf 141303619682337) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 17248977012) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 1098959680724041748) (lf 16980353237) (lf 16980353237)) (node (lf 6862873421732043227152) (lf 134151828045866) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 97318390292645) (lf 1157559254183215118) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882211819656) (lf 9224173752363426136072) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129722466349) (lf 108861718052886) (lf 62129722466349) (lf 62129722466349)) (node (lf 9371864807339775852568) (lf 1108015258624950340) (lf 9371864807339775852568) (lf 9371864807339775852568))))) (node (node (node (node (lf 39585103085577) (lf 6862963500321660567580) (lf 9224317903835385970762) (lf 39585103085577)) (node (lf 61026049810447) (lf 1125981278890631188) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 137448081276936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011597390000) (lf 7305649328194964455450) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252850316) (lf 9298140884738121613342) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759972) (lf 1157518573862993958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045589) (lf 108861046964236) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664395965) (lf 7748434241857140441124) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 120409073901723) (lf 8043744288718243676218) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648939) (lf 134151224066116) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626206978131) (lf 134149948997646) (lf 67626206978131) (lf 67626206978131)) (node (lf 3391821) (lf 891803993067012134) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 1157507577001721868) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 6567671468958578475016) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 9003074038853966594068) (lf 14967038111) (lf 14967038111)) (node (lf 8043492064049366286352) (lf 111062620389426) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 42334217707533) (lf 8855274910680699322396) (lf 1062964968163213394) (lf 42334217707533)) (node (lf 3288719405) (lf 1157559254720086038) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 666609715228344332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982617780) (lf 93468823470106) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117110136316053) (lf 9371927868729675431980) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 1157560355305472038) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470535) (lf 1107962482066833420) (lf 52232641470535) (lf 52232641470535)) (node (lf 1056893) (lf 891802893555384356) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736230924) (lf 9372026965513663807564) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 1126008769299300422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 7305649324896429572116) (lf 121510733439131) (lf 121510733439131)) (node (lf 3539297) (lf 97867943788586) (lf 3539297) (lf 3539297))) (node (node (lf 10920724719606218129416) (lf 1062938032141598732) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5167980613) (lf 82472499068936) (lf 5167980613) (lf 5167980613)) (node (lf 1810641) (lf 90170020102166) (lf 1810641) (lf 1810641)) (node (lf 7379535378184181071888) (lf 1125997771565678642) (lf 7379535378184181071888) (lf 7379535378184181071888)))) (node (node (node (lf 25840603766799) (lf 7527046288075924013086) (lf 1099008059236008044) (lf 25840603766799)) (node (lf 16174686353) (lf 945844442769276954) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 7748371178268217606156) (lf 7583965263) (lf 7583965263)) (node (lf 139654554370230) (lf 1125984577425801242) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 118208171548823) (lf 8043708253324154880046) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 1157559256062263338) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 9224110705267177717774) (lf 135804116164807) (lf 135804116164807)) (node (lf 3457297) (lf 11006754852) (lf 3457297) (lf 3457297))) (node (node (lf 52231030431767) (lf 9298140915524447191126) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685107357) (lf 1157562556744679498) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 9224137730163476873236) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 891806192090267690) (lf 3416479) (lf 3416479))) (node (node (lf 11745468587) (lf 801729253887852558) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 9224119709167897591816) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 8707664925995200561174) (lf 2056429) (lf 2056429)) (node (lf 6420178589958019465240) (lf 14093533252) (lf 6420178589958019465240) (lf 6420178589958019465240)))) (node (node (node (lf 9346855575561) (lf 7896044219945569435678) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 801730904430362660) (lf 64324987412501) (lf 64324987412501)) (node (lf 5772050515) (lf 9076563773175485513740) (lf 5772050515) (lf 5772050515)) (node (lf 17114833147) (lf 91270471270436) (lf 17114833147) (lf 17114833147))) (node (node (lf 119307280507017) (lf 9371783759039157452854) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622837) (lf 1125997774183022642) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 1098956382189158414) (lf 5973385241) (lf 5973385241)) (node (lf 3424553) (lf 765703203500408870) (lf 3424553) (lf 3424553))) (node (node (lf 270361) (lf 725164211529007112) (lf 270361) (lf 270361)) (node (lf 4228243487) (lf 129749754937377) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 8707754996888236507156) (lf 16980353181) (lf 16980353181)) (node (lf 9371630615761105649680) (lf 9076861027243566923818) (lf 9371630615761105649680) (lf 9371630615761105649680))) (node (node (lf 130303739125901) (lf 1157562552718147598) (lf 130303739125901) (lf 130303739125901)) (node (lf 5235114059) (lf 74774173220872) (lf 5235114059) (lf 5235114059)) (node (lf 139104396091597) (lf 115458787917846) (lf 139104396091597) (lf 139104396091597)) (node (lf 6346391615862070296604) (lf 137447141654596) (lf 6346391615862070296604) (lf 6346391615862070296604)))))) (node (node (node (node (node (lf 1220749) (lf 7526983236581629083676) (lf 8707773038774536716358) (lf 1220749)) (node (lf 130304812884109) (lf 1157518572655034388) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698537163) (lf 891787500392595464) (lf 14698537163) (lf 14698537163)) (node (lf 69826572574799) (lf 10067230742) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361882121) (lf 9371783745845017919518) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740181) (lf 11007172644) (lf 101716973740181) (lf 101716973740181)) (node (lf 119861130461395) (lf 9224173754562449391628) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144052860663316666) (lf 6567806592340562624548) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7969822190145161560200) (lf 9371900852629469298742) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33539064487979) (lf 111061479538756) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384969) (lf 8707754993589701623822) (lf 14564384969) (lf 14564384969)) (node (lf 3424565) (lf 9076599816266155704358) (lf 3424565) (lf 3424565))) (node (node (lf 1319057) (lf 891801246032773128) (lf 1319057) (lf 1319057)) (node (lf 17114325179) (lf 1108015259363229804) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 8707773011286746021908) (lf 6376054863) (lf 6376054863)) (node (lf 6862891436130552741904) (lf 9224480015829785559082) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 11342651529) (lf 7527055294175667142684) (lf 137452510462026) (lf 11342651529)) (node (lf 97318524477583) (lf 1157516373765963798) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097464460) (lf 6272532573176966791180) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121131093) (lf 9002749782979330211866) (lf 8121131093) (lf 8121131093))) (node (node (lf 46731190542357) (lf 9372026945722454507560) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680295) (lf 891803996489564198) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206611) (lf 9076707888363561631756) (lf 134705007206611) (lf 134705007206611)) (node (lf 2089087) (lf 909817289648930852) (lf 2089087) (lf 2089087))) (node (node (lf 119859250970779) (lf 9298140900131284402234) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015911276715) (lf 909835987185123398) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 1125977980356378638) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359063) (lf 129753513033766) (lf 3359063) (lf 3359063))) (node (node (lf 3624255527) (lf 765700456734605324) (lf 3624255527) (lf 3624255527)) (node (lf 1548465) (lf 9002641686692668473352) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 9224480003735157653524) (lf 778321) (lf 778321)) (node (lf 6862963493724590800912) (lf 945853785665323058) (lf 6862963493724590800912) (lf 6862963493724590800912)))) (node (node (node (lf 41784394874893) (lf 9371864809538799108124) (lf 9224480037820018114642) (lf 41784394874893)) (node (lf 3288670225) (lf 1157515274522755098) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 9224038646573628030988) (lf 113813078204559) (lf 113813078204559)) (node (lf 65978684325942) (lf 97866870046746) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 954862087519273109) (lf 9371756733043346669614) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 135801968418983) (lf 141298653233194) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 675618013994729486) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105593) (lf 111061680865316) (lf 2105593) (lf 2105593))) (node (node (lf 8117288054694580748428) (lf 9371909873022863589454) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124077) (lf 1062960573539254346) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 7453232284685629177876) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457393) (lf 909820588183814186) (lf 3457393) (lf 3457393))) (node (node (lf 101716168335497) (lf 1157562552583929868) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834058006599) (lf 9224065665972369047560) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 7453232285785140805654) (lf 1777825) (lf 1777825)) (node (lf 8043708236831480463376) (lf 1062958370958917700) (lf 8043708236831480463376) (lf 8043708236831480463376)))) (node (node (node (lf 42882966880271) (lf 8043564129339985739806) (lf 42882966880271) (lf 42882966880271)) (node (lf 3892756531) (lf 1157554856941944858) (lf 3892756531) (lf 3892756531)) (node (lf 7583965201) (lf 9224110704167666089996) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302812229816) (lf 10335666202) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419859607) (lf 9371909855430677545006) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825639449) (lf 97867339956274) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 747675610851360782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3473689) (lf 9076861023945032040484) (lf 3473689) (lf 3473689))) (node (node (lf 87421577519247) (lf 9372026973210245202010) (lf 87421577519247) (lf 87421577519247)) (node (lf 12684992669) (lf 1157560358258262098) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 9224173758960495902740) (lf 8389369933) (lf 8389369933)) (node (lf 3359103) (lf 9002920928561263624234) (lf 3359103) (lf 3359103))) (node (node (lf 26941055131661) (lf 1157536164438687758) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 93467615510536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1663147) (lf 909809593067536406) (lf 1663147) (lf 1663147)) (node (lf 6862963498122637312024) (lf 15838576708) (lf 6862963498122637312024) (lf 6862963498122637312024))))) (node (node (node (node (lf 1122313) (lf 8043492070646436053020) (lf 13288456262) (lf 1122313)) (node (lf 8707709976289488437388) (lf 909815645347594260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 9002920909869565952008) (lf 59928551710789) (lf 59928551710789)) (node (lf 69276749652046) (lf 1062931982814380054) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 79724190736521) (lf 8043708244528061857822) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460787) (lf 90170758905892) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 9395798028) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658419772) (lf 7748398213060121411620) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738724379) (lf 8043699252721969889338) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 2105412) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 9076707889463073259534) (lf 16711885013) (lf 16711885013)) (node (lf 3375425) (lf 945847186716393510) (lf 3375425) (lf 3375425))) (node (node (lf 3557138469) (lf 9127862280) (lf 3557138469) (lf 3557138469)) (node (lf 12819226783) (lf 137449758998638) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 8707809040083765051412) (lf 8523603999) (lf 8523603999)) (node (lf 9371648630159615164432) (lf 11945934898) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 110511187435657) (lf 6863008536317934354460) (lf 1107996566927294538) (lf 110511187435657)) (node (lf 105015105872015) (lf 88520752922646) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806735) (lf 78074720927756) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104933028021) (lf 6567788572444494970906) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46181367611413) (lf 7527109346167288709164) (lf 46181367611413) (lf 46181367611413)) (node (lf 65424633159703) (lf 945847192018108454) (lf 65424633159703) (lf 65424633159703)) (node (lf 990910679573217428) (lf 129751768203276) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 115457138711701987074490430) (lf 90167336009764) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 51129237069845) (lf 8855365006862502707272) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001528610971) (lf 13288874054) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694811) (lf 9224047658170929299476) (lf 67626072694811) (lf 67626072694811)) (node (lf 3539291) (lf 137450094542886) (lf 3539291) (lf 3539291))) (node (node (lf 12215189671) (lf 909815644810723340) (lf 12215189671) (lf 12215189671)) (node (lf 1515681) (lf 78074452492296) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 8707556839604143472662) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 7379481334988652527632) (lf 135251876560946) (lf 7379481334988652527632) (lf 7379481334988652527632)))) (node (node (node (lf 112711552868493) (lf 9150566931048665137180) (lf 137454792163436) (lf 112711552868493)) (node (lf 11879702697) (lf 1157518573057687578) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 8707538819708075819020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775308983) (lf 891797393312874522) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447000599) (lf 9297996778346138517550) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 945849391041364010) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 6272586617472006963214) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 9076707901557701165092) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 9298239990318203011150) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 141300801060938) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 7305676346494193844244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3424633) (lf 93465870893098) (lf 3424633) (lf 3424633))) (node (node (lf 828759099802157192) (lf 725164211931660302) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5771952199) (lf 9224110701968642834440) (lf 5771952199) (lf 5771952199)) (node (lf 958573) (lf 765694404588814358) (lf 958573) (lf 958573)) (node (lf 5829873772398985314328) (lf 945866977925742660) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 113811198828687) (lf 8043591150937750011934) (lf 113811198828687) (lf 113811198828687)) (node (lf 12483723443) (lf 1107974029354909722) (lf 12483723443) (lf 12483723443)) (node (lf 14027448465) (lf 8707610877302113878028) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979483) (lf 1062934181837635610) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 13745439023113) (lf 9372062977818008420398) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 1157536166854606898) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 97866064740366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3391773) (lf 1125990074984284196) (lf 3391773) (lf 3391773))) (node (node (lf 8191075032088930599054) (lf 88520216551438) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341815) (lf 1319022) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 9932668948) (lf 16980353243) (lf 16980353243)) (node (lf 5756068777307456864272) (lf 9224317886243199926314) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 59926403964941) (lf 17248141326) (lf 59926403964941) (lf 59926403964941)) (node (lf 972891882211819656) (lf 801715505026449416) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584194637) (lf 1098960780235669526) (lf 7584194637) (lf 7584194637)) (node (lf 8043618169236979400728) (lf 16778215492) (lf 8043618169236979400728) (lf 8043618169236979400728))))) (node (node (node (node (lf 40134926082057) (lf 9371657643955939688476) (lf 9224434995226674561094) (lf 40134926082057)) (node (lf 34637770743847) (lf 1157554856539291668) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 9127706632) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132188794928) (lf 9224480004834669281302) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 114910844559503) (lf 8043744273325080887326) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702859460773) (lf 1125990077601628196) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 1107962482066489356) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245757) (lf 9224137738959569895460) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 49481915793435) (lf 9298086856935755857978) (lf 49481915793435) (lf 49481915793435)) (node (lf 67623924949019) (lf 8657944644) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 9224317870850037137422) (lf 16711884953) (lf 16711884953)) (node (lf 3506497) (lf 1125991174495567910) (lf 3506497) (lf 3506497))) (node (node (lf 12148088997) (lf 1125988426656464904) (lf 12148088997) (lf 12148088997)) (node (lf 516145) (lf 1157562559697469558) (lf 516145) (lf 516145)) (node (lf 14967070879) (lf 135249863294996) (lf 14967070879) (lf 14967070879)) (node (lf 7379409277394614468624) (lf 1125997771565334578) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 1155085) (lf 7527109337371195686940) (lf 14093762642) (lf 1155085)) (node (lf 855780697969082510) (lf 1157540563022135318) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 61028197556239) (lf 5534689831825006821388) (lf 61028197556239) (lf 61028197556239)) (node (lf 138555110105268) (lf 9076545766473557393434) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 117108525703317) (lf 9371864818334892130348) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957911) (lf 1062940782329954342) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1062926485256241164) (lf 1761367) (lf 1761367)) (node (lf 1153061708849987774) (lf 7453376408669798318116) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 51129237020685) (lf 9372081006510169096264) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260044443) (lf 1157559257941311558) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584816600607743361050) (lf 9224065672569438814228) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3473761) (lf 7305712387385840779306) (lf 3473761) (lf 3473761))) (node (node (lf 26940786663433) (lf 1157540562351046668) (lf 26940786663433) (lf 26940786663433)) (node (lf 2105505) (lf 666607519023661064) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 7305649325995941199894) (lf 2105567) (lf 2105567)) (node (lf 8855220860888101011472) (lf 9076861031641613434930) (lf 8855220860888101011472) (lf 8855220860888101011472)))) (node (node (node (lf 112711552966797) (lf 9372080982320913285148) (lf 135256305746036) (lf 112711552966797)) (node (lf 11879686289) (lf 891801247240732698) (lf 11879686289) (lf 11879686289)) (node (lf 999912930287337614) (lf 693631315811188748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1144050661371592886) (lf 1062934181703090202) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 47282624069655) (lf 9371846805035894243374) (lf 47282624069655) (lf 47282624069655)) (node (lf 9076653869361651925142) (lf 1062942981353209898) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631495) (lf 9002704740385986658318) (lf 122609976631495) (lf 122609976631495)) (node (lf 3375377) (lf 945846089083928612) (lf 3375377) (lf 3375377))) (node (node (lf 34636696870927) (lf 9372026969911710318676) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107741) (lf 1157560357721391178) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956382669815962) (lf 8707628896098669903892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3539321) (lf 7453376411968333201450) (lf 3539321) (lf 3539321))) (node (node (lf 3892674603) (lf 1157516373229092878) (lf 3892674603) (lf 3892674603)) (node (lf 13826064583) (lf 91268592222216) (lf 13826064583) (lf 13826064583)) (node (lf 958501) (lf 9076563778673043652630) (lf 958501) (lf 958501)) (node (lf 7526974227183351070744) (lf 1098989367538040900) (lf 7526974227183351070744) (lf 7526974227183351070744)))) (node (node (node (lf 927837191354318991) (lf 7527109338470707314718) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339638579221) (lf 1157516374705487908) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855378520966094717072) (lf 93467883945996) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69277555056698) (lf 9224480007033692536858) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 84628054252200188107210760) (lf 9372026952319524274228) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 1062947379399721010) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 9530015758) (lf 8120901719) (lf 8120901719)) (node (lf 3408159) (lf 765703200681836582) (lf 3408159) (lf 3408159))) (node (node (lf 1318945) (lf 1157502079175065608) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 17248993398) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1107966880113000468) (lf 14832803997) (lf 14832803997)) (node (lf 7526956208386795044880) (lf 135251339690026) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 103915460059301) (lf 1107974028549603342) (lf 103915460059301) (lf 103915460059301)) (node (lf 118761216090248) (lf 909801896486141960) (lf 118761216090248) (lf 118761216090248)) (node (lf 68726792233005) (lf 8707754997987748134934) (lf 68726792233005) (lf 68726792233005)) (node (lf 9372026936926361485336) (lf 1126029657402867780) (lf 9372026936926361485336) (lf 9372026936926361485336))))) (node (node (node (node (lf 39585103151113) (lf 7527046286976412385308) (lf 129755928952906) (lf 39585103151113)) (node (lf 34637770711055) (lf 1125988427461771284) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472298815690) (lf 1062924286232985608) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 2007157) (lf 7453223280784909303834) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850312) (lf 9371927861033094037534) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9002857885867424645268) (lf 801732003941990438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 9002902897670079692812) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513900345131196) (lf 97867541135396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102265185861787) (lf 9298122885732774887482) (lf 102265185861787) (lf 102265185861787)) (node (lf 103916399648923) (lf 134149076582468) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398212635) (lf 135249460641806) (lf 51133398212635) (lf 51133398212635)) (node (lf 3359055) (lf 111061815083046) (lf 3359055) (lf 3359055))) (node (node (lf 30239724216359) (lf 725164211797442572) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564849) (lf 7453115184498247565320) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 9076861015148939018260) (lf 17114587343) (lf 17114587343)) (node (lf 6862945479326081286160) (lf 9076707909254282559538) (lf 6862945479326081286160) (lf 6862945479326081286160)))) (node (node (node (lf 42334217805837) (lf 9150422815860589019164) (lf 9003074072938827055186) (lf 42334217805837)) (node (lf 3288719377) (lf 1107974029086474262) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 7453151215494289850380) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 8707628899397204787226) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 9372026947921477763116) (lf 12147990677) (lf 12147990677)) (node (lf 105015642841255) (lf 1125991177113255974) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426781003847) (lf 666610814739972110) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056889) (lf 9002902910864219226148) (lf 1056889) (lf 1056889))) (node (node (lf 86322065875085) (lf 9372062994310682837068) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 945866983227408458) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066955) (lf 7453223277486374420500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391845) (lf 8707664936990316838954) (lf 3391845) (lf 3391845))) (node (node (lf 97318121824421) (lf 1157554856002420748) (lf 97318121824421) (lf 97318121824421)) (node (lf 5704851525) (lf 675614718278418440) (lf 5704851525) (lf 5704851525)) (node (lf 2105565) (lf 8707601875600417259542) (lf 2105565) (lf 2105565)) (node (lf 8043618164838932889616) (lf 9224480020227832070194) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 43432789811215) (lf 8043555122140730982430) (lf 1108015258624966764) (lf 43432789811215)) (node (lf 1466419) (lf 1157540563290570778) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 8707601870102859120652) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 9002902905366661087258) (lf 2039929) (lf 2039929))) (node (node (lf 118209782161559) (lf 9150512897748741242926) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 1107978977626996778) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 747675608032788494) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490065) (lf 134151425392676) (lf 3490065) (lf 3490065))) (node (node (lf 86440483642843358226989070) (lf 9371927891819419615318) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16980091067) (lf 17248698450) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 801722102096216084) (lf 6241869853) (lf 6241869853)) (node (lf 3441021) (lf 9002902914162754109482) (lf 3441021) (lf 3441021))) (node (node (lf 12550774955) (lf 88520216051726) (lf 12550774955) (lf 12550774955)) (node (lf 44535120453701) (lf 6567806576947399835656) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941707) (lf 801723204426416150) (lf 1941707) (lf 1941707)) (node (lf 6862900447727854010392) (lf 1062964968028782660) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 26939175854093) (lf 8043618172535514284062) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 90170758561828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6040485971) (lf 801717704049704972) (lf 6040485971) (lf 6040485971)) (node (lf 16980598971) (lf 8707610890496253411364) (lf 16980598971) (lf 16980598971))) (node (node (lf 6789122479188201341064) (lf 7822320307239519846454) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 1125997772035538994) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 1107963581578117134) (lf 8120901705) (lf 8120901705)) (node (lf 3457321) (lf 9076563787469136674854) (lf 3457321) (lf 3457321))) (node (node (lf 270353) (lf 1157509775756574728) (lf 270353) (lf 270353)) (node (lf 8523341855) (lf 129751030022252) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 891794097462362132) (lf 6376087639) (lf 6376087639)) (node (lf 5829873768000938803216) (lf 9224434979833511772202) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 130304007577765) (lf 725164212334313492) (lf 130304007577765) (lf 130304007577765)) (node (lf 6040420427) (lf 1098953083654275080) (lf 6040420427) (lf 6040420427)) (node (lf 139104396091565) (lf 8707809041183276679190) (lf 139104396091565) (lf 139104396091565)) (node (lf 6420178592157042720796) (lf 1126034055449444420) (lf 6420178592157042720796) (lf 6420178592157042720796)))))))
set_option maxRecDepth 524288 in
private def p27823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17cc02a88ac877717c41dd8b128293052400790ea90eb1b14361890d06ae15a4364890908ce092c0bf86c712161ae41db86650e9a1d3c36586cd0dde1b6c39a813b011216bc084815900b6439443a415d81921b14361890d0d7216dc1db83a30ad20d5c2d7813b07320574084817110e905260e486c30d8e242c36489090d8a24342e485bf21e617cc2f888ad1206437483d8429006e013c02b87bb106605fc125856906ae2be436c86cb0dde04ec09e81490a061fb485a8b36a1bb1b0c363890b0b8a0edc1d882ef05d243743f688f10172041a83dc9910d861b1c485890709f61b1448686230d7219943a986cf0dfe1d3c36686db0d92242487985f1120617cc45681c9076a0eac83d8af9041e06245ba81bd0c7a064c4514af9806e013c3dd817f15f143ce0e48b6ca1bb0bb417788a300661fb283dc2490496228c01887ba966f17141db83b120f52c8648185f116d9052608481c90d861b1c48586c912121b1448686b90b9217142df83b70756028c25a81490c3e20cc33288fd02561d3c2f985f10d9a22b448186db0852013c3dd824b15f3119c0464ad98a622d02548c24b08ce185a4cac3510d2923f61ab85690cca1a543a687618eba1d6a381c5c9076e0ed402780a08dd7064c54485d9161d188636986ea839318840e48ad907621b0c2e485c5076e0ed40008107039e0fdc4c889950fd9188636285e10392177c3648a9083931b0c363890b0d8a243431081c915b217742f08703211223f20e4c76115b2177c2f586c30d8e1b2448486c5121a1ae42e485bf076e0eac0a688330ad20d5c34a875b0d961d0c0e4863521ba1814481819308be228c12486168ec32b6436186c712161b1448688f10c6e18943b081c895b3002c56c48fd8d860e8c1d5833b11fa2bd456a831516f52b6600385df0bc22aee36486c5152317242df83b507560824210860493eb19cc53949959202005c4514761800e1c0e01b85eb0d861b1c48586c912121b1448686b90b8a16fc4ca8189040a22b4122835503e61c0c25a86cf120e1d8431185630d29265636186c712161b1448683b107560a7c47886251522286c13d826d15f125d656c89bf03d22a320e4c6c3075616fc1db814d1066286c0e490f51575072636185bf076e0ec41d581c9132a25d450d814d106643d4548829f21f125d659b86c30b9217144ba499583922cdc4e186c30b9217142df83b7075629b40a588330256286c4bac003132a2c841f783e1120107264ba8a6d13861b0c2df83ab076e052c419812b143617241da800321e602844fa87ed0f7602e401d8039120622b4210844700ea08ac0ed826b039125d636185bf076e0ec41d589751436053441990f515220a7c55d90f991e209ec57c833104d543d636185c5076e0ec48498005120e041c05387ec95772b744e186c3076a0eac55d8a9092eb042436186c912121b1448689750d720ed41d580a321ea20cc2b4835702721bcc36887630d2a17ac2f988ad21ef002c10750f58d8604fc05a87ed21e71b0c2e483b7076a0ec4001800b132a02843dd8011039e228a55dc20903d222b24fac9f50d8617241db83b5132a027c03e87ba83931b0c2e285bf076e0ec41d581c9000a002c8498009020e286c0a689070fda029c41941c995762be436183b507620eac548829d11e209ec50d8003132a07240da88a2a1e30cd413850ef866a047a876c167024143ae2e485c507ed43a62e485c500020fda873c2a9034d0dde295847e85bf0ddc16f839890470954861481d903a0d2c1a38822903b20741aa8840a1cb0e8c2db81728e0b1c1414150e3849e06a40e650e183060d741c083b8a1bf093410650dd8ae6108230ec6c90c392226388839890c72224030805f10c52226444805d11a5434e8698398a1b70c5413350d98da61cf286bc6cd0e9d43563ae87008e471d7439147398da21ce42d750d38e1e1d9e3b48766a1a33b642968ed0a19f1d7438250cd8a2619a2865c3171e6943262dd83f686570cac4d2c2bf04e1268e4d289a30771431e12a83610326082254cca9715320ee2862c185020a17141dc50c38326073a860c7510e0d42fe0c98361053942f61b08255077103fe0c280fe82db06040b650bb8a1a11c41fb4a9d95862b041dc4a0795362a741dc4a05940a281c1dc4105830a04127e1c4351f8542e60c0838502d91c363b4870c8d5f1aec35750b78d7a15a41cc813d0e221d74377495587321d1c3a487148e4f1da4393494f8d921b1436189550c12253a4edc21b0442276a85ac5c90b7e000421450b384320762858c14f023142be0028208a15b054408c50ab89be03aa854c52d0801429e25f8b5ea14b06cc0d250a3897e0f42850c2ab04cd241630686091209427e31a8b74a13b12fc240509b807a26fa84cc21b03a92e4e5c985d51645425e11081a6a12b1b1c36183b10746194c32a84e105a5424e2e285bf001612d2848c12b0165423e1548a40a11b04ac08b4b1996322e02845c40b07fd422636386c5052218da843c43308012c662e88b18a10b1b1c36184dd0ca5420e1898266a103023c03a507f87b641f62158400805317141db83b109be12241ec80e9005241ee05d8106a0f30a840d3507789be0f6a83ac4df091941ce5a985cf169541c621983d0a0df086c0ec506d8436069a835cad504362dc2834c2c70ca9419e5b2821b1561) (q (ReplayFast.packedGroup 6 0x1ae42df86230d2a17ac04280dd927e00ec2148050810b1b2436185c5076e0ec405180a70109036e36186c90b920ed41db90dd01421f2c362896b06ae15a40bd85c5076204f44bb80a30026021608387f681031b0c364817b21ba1b1c4b485c90b8a0edc1da86e301021fdc28182ef01ee003c05087cb0107004c1fb893481031b0c364808311ee1b1c36285c5076e0ec404081030ed202f431a8a3c81031d3486e86c30d8e1b244b486b90b920edc1da80dd12c213dc04087cb014203ec01688a705da26ec509866302560582040c6c30d8e1b244b480dd12c213dc39986f70d8a25ac2b4817b21ba1ae41cb839505da0b8c453804f02be036c07d88a10b1616bc0b28085010225da1cbc6c30d92020c47b80dd12c202e436186c90d721d34363896909ee17141db83b10756041c002829f0c3e19920afc3b707621714082c027020d037636186c9010623dc38886c512d60d5c0bd90dd0d8e25a435c85c9076e0ed406e80df1142013c17183790732041407d80a10f96091c12188a7121622fa082c6c30d921bdc0bd90dd0b9217141db83b50762041c08287cb013a016c50989bb0256057a082c6c90d86091c01388a681071c4437b86e30d8a1b0c364896b06ae05ec86e86c712d21ae42e483b7076a0ba487d87f721fa169427b84fb09fe25844ab8935072e037406f88a1009e0de41cc816500b602743e5810501050e5e2e283b7076202ec08141058d921b0c2e283b1072e091c03f88a702ca00cc45080dd0209020e36186c90d8e25a487e84ff126a13dc4b085a50dc643ec3fb82e90e221bdc362896b06ae05ec86e86b9133a037406f88a1009e0de41cc8165048e020c453803312ed058639986f70d8a1b0c364896b0ad205ec86e86c712d21ae42e483b7076a190c02780db1142162c2d7816100b6020404e87caa1fb1b0c36386c912d20ba4362896b0c4a1ae43a68664a1f70ba40bd8503014a03d24fac10d13e943e636386c320d11bfe3a486fea1eb137416b46e58ea21b9286ec009076a0ec400081cf00022e0c86e50f38e260e6286ed0e91145423e0be80f9011a41ee37287510db541ae2e485c5076a0ec40e683f511451da636286c30d9225ac36389690c4618944ab80bd11ed1c263b48708970717141db83b1000e00040834b378bd610a2590c73b0dd12bee8358ab495f32cc45a2843316e1265606f8104927f0d5c09e493d8c4a2652419c833161d243636386c50c69242e1da83b121851b7637a87308d9f1b3c36e46f58ed21bd2480c003120122b636386c30ca920ce45689908beb1b2436286c3106617d44b549098d8e1b141498636920f14ac240490381421f2a480c0511202240c05c86c70d8a02ec31e4903876a0ec443a800b039d21d62e485c507ee1b1436188a316da17c449b87f910ea22a2480c6c90d8a0ed41d586050dd6178414c8007041123d636286c30b9217141fb893700262642478c5af0cca435c39a45f58bea2302419c6c90d8620ca456c3e11661228e36486c30fee229c49a8875802e2642423cafb211e2af2419c5f10bee22fa370c6d30dc11eee00081ce8e8f0b54382c2ab009d014602886c30d9224f436289410bda2db2380c4f70cc90d5636286c906aa1812375c6c70d8a18da36cc6ef0eba1b8a1ddc6cf0e8d014636286c90c0a17ac36386c3127e250435c85c5076e0ec41d583bb00a2001c4238001020e1b643fa88f50a060bbc47e861f00120a7a36cc6c70d8624fc17486c5128218942f586b90b8a0edc1d883bb00a2001c423810711fa140c3fa43bb8bd61b1c361893f0d8a250435c85c50b7e0edc1d883ab06aa00140cc800b11ea041c0a6862505d21fd4423850311f90d561da83ab03931784104415d80560fda0a4c3b507560664000820e816f027c000809c80ab0ed41d881cb000a0732027c6c90d8e1b1436186b90b8a16fc486890912160524480846309fe015437580b70fda05f4177804f115a09142f986170e8a1b34372815d00ae03e20aec15d006e1b0c05b87ed029224042e483b7076a003c00980a10f75057636186c91212052448084630d8e242c362890d009e22b42f986b9048a185c3a386cf0e6e1c543a286cd0dca1d0c36587010dde1bac0e48b830c4a23c41aa80b70fda0bbc0be805509fe0ec41d581f303120a7c05180c301ea0574419404f8d861b2448481c90d8a24340278b2080af028c25a404f8d861b1c48580b70fda0bbc0be8149120213fc364890908c60eec382803700ae013c41987bb04962be436c86db0dba1b2c36686cf0dde1b9438a873702ba03da382c1c90e0717242df842887771b0c05b87ed0292240400780130e061eea05bc0550d861b1c4858149120213fc0e486c5121a1ae41da83ab0776228c48180a3017a02dc478883306a20ba433288750e9a083c36581890e09240e37580550b8a16fc25a48a38dd6015436186c712161b1448685c50b7e189447880bd09690eee36186c91212072436283bb121921d601b86c30d922424363890b0292240427f86c5121a1ae447e88750be21eec02789028dd7187c36186c912121b1c4858149120213fc0e486c5121a17242df8b6d0be617c44568903085200dc02780570f7620cc43a82ed05d2228c37588f0877722b42f98b6c80ab1b0c48385bf0b92072436186c5121a1b24484814912020eec481842916da) (ReplayFast.packedGroup 6 0x83a02bd0dd0d861b240bd86c512d615a41ab800f0106255c04380dd027600fc45f840b01b61fdc36389690a060bbc06780a511ee015c30f808101921ae41d883a30bd60d5434a908903261d6c365874d0cc218fc16b804f035e0ab41578aa080af1b1436186c912d615a41ab800f0106255c04380db0fee1b1c4b4850305de015c06740dd8d8a1b0c364896b0ad20d5c007808312ae021c06d87f70d8e25a428182ef019e028c2e285bf01ba187c25a40dd8dde1b2c3a686c30d92003c041895701b61fdc36389690a060bbc35c8664819f05ec06740db810e01b404080c90d8a1b0c364896b06ae15a40bd90dd0d8e25a435c85c90b8a16fc1db83b507620eac0818769017a028c47b81390de21bcc36686d10e0e1d8c06e8695031217ac107813c810f01b404080c90d921b0c2df85b7076e0e8c08481711142042c086892b12ce1a142a9408380da020406486c50d861b244b583570ad21b1c4b486b90b8a16fc2db83b707620e8c31184fb010604240b888a1021a259c2a9854f0cda11e4348875f0d9a1c9425080a3014e0e5a041c6c30d8e1b244b484fb0d8a25ac311806d010203241ab856902f6437435c85c90b8a16fc1db83b101b61fdc08180a302721bc437986cd0da21c943b184a30d2a108402889010836270a036c08101921b1436186c912d60d5c2b486c712d217141db83b102c20424041800f00da255c06d87f7010e040a06dc4fb02f60bbc05380cf81f21b6409c40878006020a036c1610d921b0c03689670a920424362896b06ae15a40bd90dd0d7217242e285bf095e12b4051861f120204e421486f30bd61b443b1869481071b2436181610106255c1da83a307560ec404080c9218a01b44b385490b8a16fc87588a3039e021600584ae81071b0c36386c912d20ed41d183ab0762020406490c50fee0bbc28185c9076e437405087cb02f6171405380850d961b8c04180f880db020406486c30d9217142db83b7076a0ec41d583a30a32021c2d285a70b0216142bf8951114225840ba805b00da01bc22387cb11da13a4277823f0c7e122c06790f901b60204064817b0d861b1c36489690d7217142df83b70762003c001808b020612d436d87f70c3e1b34177874f0cc1033e36486c3010e15fc4b08081019217142db858112a20e8c1db8585114205d422384e908f21b144b5856902c204241fc85a700b601b43e5806f11da08fc06786d50e5614dc3368519025204941d5858a819f020406486c50d861b244b583570ad205ec1da83b107560e8c36b86ed011604e400780ef218a1fda043c51902c204a4092851902c2042404080c90252437436486c30b8a16dc1db83b10746178c321812102ea14cc08180870fee029447b8269009e033c4b086c70d8617242e285bf0b6e177c32a84ef088e240e21484088a6705842f18643066204241fc86c50d861b244b583570ad205ec86e85c90b7e0ed41d580a302721bb437986d50da21cac3b1853308f2240c10688bf001610a417149038d8a1b0c364896b06ae15a436389690d7217142df85eb0d2a187c31184ad12ad190e1d583a30b17179c19d40878102032486e86c90d8617141db83b10206266c04387f6872f040c3fb416187f2020406490dd0d921b0c2db83b7074605c4450816112ce04342c289a1072e1fdc065804f010e029447b858b0bc629ca2c5c6c50d861b244b583ab074619b4339892b09ef09a419e40878d861b1c364896905de140c362896b06ae15a40bd90dd0d7217241db83b502721bbc36586e30e6603e42d7800f010e240a1cbc6c30d920e8c2db808101920edc0b888a10b0a0434362896b06ae15a40bd85c507620eac08180a30ed204e453686ed0daa1cac29a866d0ce624ac484833c82c3020406486c50d861b244b583570ad205ec86e86b90b9217142df83b7076205841cb87f70206028c3b4813914da1bcc48086d10ec62cdc34a439782c21b0c36483a30b6e020406483b702e22284362896b0d8e25a42df80cd01962584027839712ae120c2f18550872f0bbc28183570ad205ec36386c50d720ec41d1848f0c46029c5368139140218f414986ef072e0b5a0b0c6c30d920e8c2db808101920edc0b888a10216058449543978d9618fc3a6866085c70eac1da82090d921b1402886050bea25d20b0c3ab0746179c0afc5e3067d036e862906a81031b1436186c912d60d5c2b486c712d21ae41d883ab01021b2c3ad80db02be17ac49e869511ee187c311829f018a255a0afc15f21ba1c0a0afc0db21ba1b2436183b5075601440af820f117e17d401f89be82bf036c86e835481b7001406d413d884a17d402840dd8c4a0ba414140db81021b2c37786c50d861b244b5856902f6437436389690b920edc1da80a10f9602144ab80db0c3e189447b80dd127e00e445f819321d624d445180bd0279037636486c3010a255c02bc5c50b7e015a06dc6c90d86020436585c90eb61bbc362896b06ae15a435c85c50d2a17ac06e83f70d861b241db83b10b8a028c08387f7014a23dc2e483b521ba02843e589351146036c0c98039117d037636186c90b920ed41db90dd01421f2c362896b0ad205ec2df80dc827b1b0c36485c9076a0edc86e80a10f9617141d8810712f6004c3fb40858d861b242e483b5076e437405087cb0eb61bbc362896b06ae15a40bd86c712d2))) (q (q (ReplayFast.packedGroup 6 0x92c2338088805f027436286c3076e17142df83b1075600bc0a68033020e1fe402a89371322004c02487cc80ab0edc04e83ab0b7e00bc874814c80670eac04e85bf076e00bc000814c805f1b0c362813d11f202741db85c90b8a0ed41d8802f020e0fdc3fc8937048a2642017c00100661b1436186c712da00bc28182ef001e215c0bd861f0d7219943aa873b0dd203dc064874f0ea21cd404e8b0f142604f447c85c90b8a16dc1d883ab00da26ec1f68b31026e24dc1ef85af098a01544b181c309de41a414d40338d8a1b0c363896d0c3e00bc17785030d7219943a787510e8a2c3c02b85c90b8a16fc4548249000201b44dd83ed166224dc1ef86170bd6106c2148940805f003c36286c310ae05ec04e861f0d8e25b402b86b9076e17242e283b10ff2040c0a483ed005e00cc03687cd115200dc125846705da023406786df09be1cec4b187550e01052636186c5027a23e430f86c712da015c35c893708c613fc1aa88a904920bb4332874f0ea21d1430b85eb029217d485a894086ab1b0c36280270ff1033e36286c30b8a16fc25780cf12b1091600b88a9032e073a09ec2730dd5033e5098b0f092e2d7a04ec003010e1b1436185c90b8a0fd44198936810f001c036c06d019e2402036c13d00da1b2436286c30b9216fc1db83b50756053412280cf00a2181404380dd013a02840b386c301ba00841aa843b89be0392043c6c90d8a021c02842458b7e04f41d583b7029a091406783b7075616fc0a686c90d8a014430285f5137e0d562fa8b63142e1b0c2e285bf095e2c4c24b884b007e22e2122c13d00da1b2436285b7076e0e8c06780510c0a17d44df8b1308222d2c2a481210b1605d2067c5c9019d04f61da83ab027a0d54104413d876a0eac09e890100160912202c3f707a90d560cc86ea827b04f40fd835500a217141db83b1000a0654083887486ab07ec381413d87560ed409e82458bf6083a0f8c3b107560a6c375406d87560e8c036843b067e0cf484481f0847f1d8438841f18b7e0eac1db814b0c3e015c36486c50d861ae40ef83550c0a0144480845f0bea08fc4df8a8d10ae20940f88567048a101434a443b80da17242df843b0bc61774212443b8cda187c1d583a3120210ec09e908903be0ce221dc05700a2117c2df83ab076e052c36486c50d861ae430285f5047e215c41285670d1a0914202c75b0d961d0c30b43558b9216fc2f085e7084905860b088531086044440b416182c2221c086892880db01b42f283550b7e0eac1db814b0d8617242f085e7084a014448084050bea299c11f8b8b169614c4429440580da178436386c50c6e0eac1da8199041d0d5603685bf0b6e0b8e2f38552827317644d1406d8b7e0eac1db814b0d8e1b142e485b7076a01b4171843b0aa60e5c1aa8637000a066420280a1027110ee03685bf07560edc0a586c70d8a17242db83b50bc6177431a854f084a083421d42e380da16fc1d583b702961b1c36285c90b6e0ed4844820905c6178c2ee86350a9e109421dc48302720f6401280a085c70eac1da9089041216fc1db814b0d921b1436185b70aa609bc149840500a2181417185f5047e20921aac3ab076a082436188b3080a0b8a036c5bf07560edc0a586c30b8a16dc1d1835500da422421d85371252210c086888702e2243483a8909095d14de1d583b5211208242df83b702961b0c2e4853710a622f40b082e321ca162c210453787560ed410486c50d860ec41d1810f10ae20943398ae5138e07a454c443b87560ed410486c50d8626845278a73148e07a446088bd0ce622ca1aac6c50d861a1a036c5bf07560edc0a586c30b920ed429b8397125201b404e90e50f82221c08689a113a200e403e8355215e25fa036c6c3072e24a42df83ab076e052c29b85c50b6e0ec41d1843b14e6162c0368a5b0a56297c83a810302e2288c3f888870196033402790f51241162e2e485bf0b1510ee02d86c30d8a24b41ab85691252187c1e280570d7216dc1db83a3021a221c0b890750b4e2dac348852d0a4a1d645ae86d5088e1c7c48c845d0875169e2e485bf0a6214bc5a0858b888e14ce0418408872f0e5c299831706322b0a29bc6c50d86215c42988430ce60e5c299cae506262c0227dc6d30df50e5e5278a73062a294a1aac6c50d86230443088bd13ea22ca09cc6c90d8a014430285f5027108fe53389bf0256285a0e4c9550c2d0586087810b113d04f61da83ab06aa083a09dc31903ad04e636183b5075626fc10680dd81ba1e3c01f87ac81bb00ec01e882481b72ad45bb82ab15e901b62e485bf0842240202bc6c90d8616fc1db83ab21ba015c42a814d000601b42e490dd019f16fc21080838bbe10a2040c3ab0b7e0edc05a814c80db1b0c36485c9076a0edc86e80a10f9601b41d585bf00ae21540a6808100160722040c5bf21ba0eac1db86c30d92015c42a814d076a43da036c05121ba1b2436286c3117e18142fa909a80af437436286c30d9225ac36389690b920edc1da83b107560e8c04080c900ae028486287cb0fee01b4028803b12ee03bc008899b114e24044e1862511ee020c043c6050bea26fa041c3b50756064c86385e1041d01b62e490dd00da16fc210405780da43742e485bf00ae1084028405782f61b1436186c912d615a41ab808701ba04ec86e83b5075600fc45f8057000a) (ReplayFast.packedGroup 6 0x2040828653096e179c22684e9212a227c1db861707a10ede1db85c9076a0ec411581ad00ea008c0e78009014113a687c8ab483bf08ac03c410581021b1c36185c50b6e195432984e905a2162a062c4392145020604085e516f502062f385b7010217242268b7101b62ad4082861710a6158a040c0c501b62dc42e485b7089a2ad433683ab07460cf40ef86170c162dc406d80810b9216dc2268ab5018a19b41d583a3067a077c30b8b450bee1232062c0db01022dc42e485b7089a2ad433685c5018a09c416284ef020a185c2fa867316ed185e3da843313cd17d636286c3128a2444338894683bf0ec41d185a70bf60b5a082c3b70b920ed4115807503c606b40258023014103161db85c50b7e16dc1d883a30662154c245848d09de0b142d381af04da05cc062810501c5020633680db0b9217142df85b709ce02045b885e7089a15340ef87470be917ee11586428beb17242db844d0cda0eac1d1874f0c2e1ed422f8433067a279c5ab822b0d521b4a0efc5bf0b6e19b42a685c509ce1f3455684330e9d02062f381df0102162a0efc5bf0b6e19b42f3854d0bc2171427386c90d8a2d943db8b81169e185c29581df12b625742f988ba8b4f08ac0d840818b8a16dc273866d076e17242df844d0a9a169c37d82c5036203ac074822b21ca0cc404081248b4f16fc2db866d0a9a1b0c3a7861708660cc45ab87690d52257a2c5cab501b7179c0ce80db0b16425432d86c70d8617242db844d0b4e179432a865317220a8407081a70422088403c89fc8b4f2cc433685c90b6e11340ce80db0b16425432d86c70d860eac1d18b710b4e0cf40f086430ca612dc2fa822110ad17d64f3890713d5169e2df85b70cda15342e4844d0ac61ed42198aef13ce1bbc2df85b70cda1534361876914b61d6c18b86071251158e2b185fb0b4d162e2f28b7b0d8e036c36186550592194c2e285b709d217d4198889f0b92179c22685e10d8a2be45b688570dd2253c2c5868b0906427a2fac0db0bce17842f2889f166216fc2db85530b92113436386c30caa1b142fa863704d2298c5a28af90a62169a2fac5f510ae253c5b6868b16e917d621990728b4f1b1436185a681b7067436485c90b6e0ec41d185e50bce11342fa82d511422e445808b9701b60aac48281a6914322842fac5e10be922865b88b77033a1aa406d458b8bf6162a44fc5e11631221e03e80688cb71b1c36185c50b6e0ec41d182d309d2196a43ac2ab034d21a6297847e90c310ac1e848578d8e1b0c83c86548f93224c02e87c890ab0a841828270816f0edc2e483b5016d214e28c84011689212e05d80e4908f0c1485948438a3212023dcc7b900be21aa3dbc7b717191fc621c83d08f9b1fc455e47478e8e2cc23dac7cd0f6a2cd2412c33104e1205e10c81a68ff30edc2e283b1000a041c07247f783ca066a3f8caa9097e2ac23e6c43708722ca23e5c19904dd1f0615781a68f6f2cd425f8b648f6b10d45a746dd82ce039436e80708f63012c10747ad96ee1aa40278ab5055e28ea3b4c76915b2297a3b4c52f0a56296a3adc6c90d8a015c4b2867112450f7e36486c307bd1d3e36286c3128a251c33789428c2f1b1436186170bf62484337891e8e8f429c5bb47458bb22a4a388c5310801185e36286c30c2e247236ecb83076e17241da86dc81032e0c04047078a5e120237dc6fb0e222cea37dc7070df51b7e1db85c9076a059c07186df00e11d0e4a988df0c122532395c211034d1c7e0f481d68e232cb42618a308e0f12fc2638a368e070b14075470189820f4236bc6d7144e211c1568aa08df72d9c2608a408de71aa433d46f182ce03aa377c167024d1bb626383d08dd3117c36486c3122a182448c46e38542099a36fcb830dbb008405046d98632076236bc84705560abc51646d595c20ed41d183b10756281c3a38a9c8da72d5c59486c30b8a16dc3218a3509de131c47346d18d8a1b0c47188e10d9b19bc20046cb8d521852339c4c71475190e0b380788c530c140ec40db87620e8c16a80db009d185e4ae867112bd17d612f85f48c1712dc1e845fb8cea19cc01745f78a3210022facb6d15ea173c5ba85d321122a222d3c563129619c44a4458b88be1b0c4a786711295158e36286c31226246433789168a6f002410544ff8d8600bc474867311a1131630387b700be21a2231c1ef03ad117e306860b00ad0fce3d887c500c61e621f8c3f10f3a018c3da43f180be018443343df91a624cc304892e86d70544035435582f6029c17580f885db165435b42df858209c41c280e284930fc42e183f2848b0dac351423f8c6615d4350414d830605320dec3570d2505260bc845900c616bc36e8164827b0d4435e823d0bee0b7c11f80cf8d7a158c3158694815712ac24540898a16040a017c3ab076216fc2e283b70d861b14017813d029212d4067808912b2053442b80ab11f2001414f4149800604f2044c13d005e286c0028088827b1b0c36283b7005e1b1c4b685c5076204f43fc8107017223e405d89590c522dd209ec6c30d8a17241da83b7019e028447a87cc819f00040048007019d04de5b8821b1569033e01786c50d860edc2e285bf07620eac14f8107011212d447c87f9143602a44ac409d85da06f2044c02f0d8a1b0c363896d0b8a16fc1d883ab053e12d447c862912b1015639d86de8067)) (q (ReplayFast.packedGroup 6 0x574137404b80960134302415d835a0ed41d881970f762aea043c15d010e19b41ef85c90b7e16dc1d883a305b607c410d84ff0aa6153483b84df0dba114a0f8c3df010e19b42e485bf0b6e2a940f8907709be114c24685530bb2059c38e8a7683e32ab433686c30b7e16dc2a68ab109fe14ac46a89290dde0c64525415d810e00a433683df0d8e1b0c2df85b7210a194c163854d096e13fc10d9067120e2ab2043cac70052021c56e90890bb229ea043c5d5158d00a633683df07620eac1d1802903e2235c36a808703622b7416b8705053a05720f8c029159a0f7c36386c3210a194c56884b7120d00a60148b770e362d12014c3ab07be0ec431f86a9010e2dd40f8829d02ba06c402786d700520e5a0aec5c90b8a0ec41d182d505ae06b41cb84df02ba0f621cbc02f0cda0eac1d1833b0d8e1b0c2e485c50b7e16dc256854d0c46117c2b184530dde0e5a0f8c6a90c7e0f7c1d883a303e20b5416b87058cda0eac1d1833b0d8617242e285bf0b6e06b40e183f707b2038426f854d024e0e5e1cb8769125107c631f86a9010e2dd40d885d50e09021e1ef806d0012021c0f8471b87be22b436186c70ca612dc1509085120e436c579462b8e361b2436386c30e8504de56a8ab5026e069a311c62311862392311c6230c562312382caa507620e8c16a870515d1230e31288c291ab0ed41d883ab0746276c46a8a0691af2b943548ae091ab087410d89d68e53102c302471b88be1b2436386c311d6181c47743df9662177c5a283df0da317745bd43df8b8a17241f685b70bbe11345b883df0e3620cc04084330da204dc394821d038627bc8408aba8e5306b439443df8d921b0c1ef845f11aa181c46b496385ee19a20a5c35d029525862b5855280df01bc4ae495f81b608dc12781ae92bb0e3c0b9495393be27842e6490b8a96122a469c07900e61cde12880a0864b24542e883251caa1cdc39a47b584221ed239bc5d1096e12fc7e283db085642a2192c5d112163c4447e88a3064a3f14219895d07f90c962e8894f19ee18fc192821111a610ac1ed83d70a0e00141fb85b508ea08d42754325801635bc5878b0d036206b415082f3038606fc1928bf912a61cdc6f4490b8ba2228c4858e550a5a25741ff490b8ba223f449a894f19ee228c39f8f8f0556099c182895f07fe1464377890a92bf17444aec41512b70024647495987ee16d4275495788660ff2485c21b1216069a4aaca3b14720ee24a9c4c310ad2546108842b11a5253e21b821d11a52536071894b8a16041a4a4c6910ec2222248fcf93123e3fe24a3c54b09192516156826692870954106494186c209341dc493f936e26cc1dc493d94be29741dc493783de075249ac5d10b9e3faa497c2ab04c524b62e78c94925710542078c7e92430a2c190491f852209ba48cc0e30a16139a48bd0d70cc924562e88fdc922706cc488c2a1034924360a780d892170abc1558dda921312fc1e7490588da0f5a480d0d30d5923f62e88fe891f30a4413648f78ba233da47ac00507ed23b626188e6808b07bc02246e38dc606c2473c2ad10ad23861ed84b70c91234e1fe85ef0c250b760e781aa85b30b741ce82d891830c4c85044a98952122a45fc519096e123245ecf0f043233d245dc121030605142e648b9843a07521e4c43307911be637c83989167146437747378dde1cdc32147158e2a1b4a454c3050ddd229e182811e9147174c2e88eaa914308640ea46458c8e191435d837b0e821ab244fc43507f9215e07780d690a7002465847f982ce01c2190c32104dd0cbe17982d6864b0c9419783b88f9b06fc0d647b7897e130c6db47b5854206c23aec4b708560f6a3adc49908f91d4610881d48e9f01f40224749858a09c23a3c1b3042206b20a4c37d02911d0639c876a8e7f0a4439ec33504dd1cee20a83fc8e6f146483e47358a5a1202399c5d31e4d1cc621a83d08e5b0eec36944c58c1a1312394c08115f51c9635e88fc8e4305ec85b471d80161fe238dc08115a90d5627e8354837b1af40de47198d7e24f238bc2f92179199635f86648cc71afc33146ab8d761aaa356c6bb0d59198635f86608d1f1af4347408d82fe023207cc17d01f103d60be80f481ef05f407b46918d7a1a4234ac6bd0d291a3635e868c8d271af434946f98e761be238ac7490e411c4e3a887288e1f1d4439246e98eba1ba237ec75d0e591bee3ae871c8bb71d042ed46e98e7e176a2d7c73d0b5d1b4e39b85ae8d6f1cd42d746b58e6616ba359c7310b5d0e6638b83988d631c541cc416382f2058a045c17f011505960bc816485db1b0c176423f8d8a08fa352c6c72199091636282448113061404440cf86a2033a019c17f00651a8e3608a908d430be485f40a1830e028204dc187013502660c38098813f061c04f41478306051a0a5c183029505d60c0817482e306040b8461b8d92186a30cc6c90c31041e0c28106820306140804103830a040a34fc6c50d4919ae363866a8d171b0c35b46698d8e19a2333c6c70ccd05be0c0816e82e706040b946738d861ad232dc6c30d65185e36186b08bef1b1435145f58d8a1a822c5c6c50d3d06ee0dd83990e2613a63a886fc88af0e642d790d90e3111462e9901e876f1c3c1cc423b87321c6c38c423582ce01ca082c4570b6a114206dc235073e08ea040cb3101b61b1c36185c90b6e) (ReplayFast.packedGroup 6 0x20ec49383570b1e0dfc0c287ef0d7605dc1d08a1b047206740dd88a5035223ec06582e1076e1c2415941bb8496004417581ba9437061c3df85cb07661874491824b030620ec1ab81850fde060443f817700b608ac37c85ed034e2ada37cc0cb05c21be40b24a178302060c33a8671076919be0c081830cde0ec61d8888494270bc416d4a03863e09ba500c3f708e611c430245a393ce168a4fec17b02fe010205ec2fb017a27e6288810693eb08ac0d649ef81c216740b849eb85fa18c433549e787b211ac1ed49e1851609ba4edc2910c7508b62a4848c844b08b4112834293af09bc1788270880b16cc2da840493a3125c23f4537830e060c1d485cb0b820ecc20f8536939b0cdc08f49c7846601c24e1c5d9151d02de1d781810742061407180b701c9072e0e580348a6f14dc02c49bf898612024ddc4b701c926de2ec89d293671304240499b93362caa0e5c0050395268e0c3818100e526860c38181133b111c039499b8a92295a4c8c5d90ba22a2a4bfca7f0ba62c424bdc5d9150125de52a85d114c925d64ba89a692a7274c2e385b90b9617042ec895292eb002456285d914f125b653a85d9154510ee0c08185087525ae2ec8a8492d3061c0c0807092cf250452a49658dca43ca4aec3570d2125264dc8931801224c24a0c5d9148924ce13480e292632c34482c5d9150d23d602e89d291df10ac0394139875e0ea41d983a1027123ae17a81ae91d30be417881ae91cb0d0c18f82d691b3059c37788d7823e15c40a648d595560abc51944f184da0d6413840f785de140c07b907b011513b627885b309d9158623085610d6d234617990e2919f234413890b9070a05cc26d88ce91a30e2c36f8173119f165c24648c78a1a14141ec48c58b6216f422941ff840607fc1a148c3871a166c328868a847f0d9411f47438e86241430d48bb87ae0f6c28383f68d73094c35c874307ad22b616581b090d7130423e45a387ee0f620eec1dd03350e4e1c985a302e5217e2b785f6906711bc0504197832e06b23f5c471219210a23ddc22906851ee62ce895c8f6307c434847ad8aee05323b4c50509dd1d1603e801c8e8711cc30d47299f320f847c7471d89ca03a2213c46908a5108e21385bd08451c6e284866a8e33167c339471785fe038a382c0ef003d1bae29584008dc7151c24646df871603842ce81748dbb10dc200427fa19e09fa03dc42b00f601d236bc5310cf51b56524812b140501b60c0818500d91b460c081830662047a366c3330aa11b2611580708d8f06cc1ee80348d8b0cec08f46c38bb229f212ec6b908da186c226810504ba168403846b988da094c30d46618b3a05ba315c3cf003e069425b80ed054203a2311c5d91a81173620783fc8b930e142cb811d02e1095e12b87b08b8b0aa40d245bf8a1219a22dbc505090613aa081c4eb0956040a2d6c36106b60e941cd826f05ad15b62d485ab0b5a19c41ba89488a2f13842444301860219aa174c2e90c4a1982181c5170606041a2b1c4e507b513fe2b68573091512b6035875d01b1117e15e81ae805300a44a0445d805222ea1f6c0290e2d0f7e01490e0877300a42e6434380520ee21a0c34107360d0a1dec2a9212d0ed604f889c8763043442043ab919e234433788cc8747002410643978b1e0dfc22b429d8a960482040c081103d05763fe885f021e216a09bc2110dc500a60148b6d0ba22c3a06fc43711b102ee1548262816f139416a409f924e042c4284087817603a2040c10d10b901b616280e2809f14b423f404da1ae1ada025c04d014100a62ef8b45009600a4027842b161e015e1de83fc809f00a41ee83d680970ed404080290756012c4198001215d012e2ef86c90d8a17242df8605084200a40008832805f14ac1ff40298bc2012c014842b005e0f5a014c5df168a178456a802904221b2436281d5009e0ff2025c04b0bbe2be2025c5c50b920fb42ef8b450d8a1b0c2db85dd089a2dec49986cd126100be2ef806c8053177c2f086d116e200a401788ad058e0a8409b402f805e1aa4591804b00121d12027c1e50e51012e01786a900522aec8448b92805f17241da802f00962aec00280a080971b24362804a805f19b41d183ab010e0cfc1ef8029005e013c84285c50b7e01c40b3811d0916015c37584b52126001c55d405784d206c43d6404fa10a0e8c2e485b708a641dc0ba805704d206c402780b701be275c4fc82af1399015e2db83a302ea17241da83b104da0a8416d81ad07ae0f6c25b805701be00c404f40df8d86037c3dc88e281bf1b0c22f87c880af19244fc402f8cda0e8c1d58087067e00a40ae82690b7e16dc2a683df005e015c1ec806da1d217242e288f51575015e2df85b70a9a17241da83ab00ae038403881210092053400180a080af0a842e285b709d60b1c09b4051804a0282017c02f07be17ac36185c90b8a16fc2db84530c560f5c1ed805709d60b1c46a90e911d2231c471842100da189402883fb16a5015e315802f00ae1b0c35c82c501be038446a87eb10d623a446388e302fa140c2c6855d0e3211740f8c7610d6905762df866d0b6e15341d183ab010e0cfc1ef86c70d8617242e281b10caa057427586df08a623541eb88e911c643a4210805107f62d120aec02904da0f7c36486c50b9216fc1ec90e908422aec0cc8604810f00a41388029010e)))) (q (q (ReplayFast.packedGroup 6 0x16140c0809f02c21aec0c3878708ce17041d480f70d3e187c2fb85e30fa60bbc28181771686199428f804c81ef027c0458708813f060c04e810d0b960ecc04f861d1079027e04e810d0b72060c1d0868b0ce618fc04f87df01ee157433e884081ef02743e98187030604343c384670b0a05dc11c409f8742060c08687d3075e06041d483b3030a0dc407c882f01ce032c4aa409d813a172c1d986b1030a02743f7809f124a140c177820f030620ec0c387bf030221fc1d781770766092c23380f701ea0d3c1a9812d026223cc458908f001e004486188a481ef06143f781870f7e060443f815702a60df41bc80f7119a23ec007801111a2229207ac15508ce092c22b8399025e04cc02a8b210066054407a41558496056c0ac8155073201545908740813f083c04e81850fde060c0c387bf030221fc04585c7056206f417582e105ce229447d88f303760dc4491816108ce163c18081850fde060c41d818110fe05dc30f86310c5e246c04f856509fa1ec2107c09d0b960ecc36086b0837b027418d82b1037a06143f781831076061c3df818110fe022c2e383af02ee0e644448b210ec2091c452801106aa246c107866a848f027418d82b1037a061c3df808b0376091c23389228637060443f818306fe0de40b0837111f50ac60c1809d1076060443f83a90b820d3c1ab88f30dca027a123c1850fde060c41d818110fe171c0bb839911122c843b08301041e246c2b284fd014e115c0aa80f4841f187c316809f0ad21a420dec1870f7e092c0dd8922813b022c0c3818102ee060c1d582b102160d243ce809d0b4a16ac2d484fd09f2140c44a88971136028c07c8161037a083c18d823a841f171c0c082eb05ce21644378631060106f62e383af03021db43b286ab0c7e199c30f862d0d4103e62e383af0c9619a2051c18103060dbc1ba887306e2058204ec1810562042c0c3879d06920eac1d7817703060ea40de88590022091c175839502c206ec44c86c108ce19341b7887306e2226c07c908f011a028c05286db10de435c2748665013a187c0c4829e81f30bac12380110302060c1d483b3006e00e4095815d01f2083c37381890dfe0272326c2eb048e00441cc883f00aa220a1cac3ab05d6061c0c0810b0f3a091c008834902ee172c1d986bb06ea20fc1cc812b00aa0234233861d113106f60c082b10216061c3ce83ab011605dc0c183a90b82213c0de839505c20bbc1738873113621bc0dd889908ce0dc40b0864d0c7e193c44b85890d561dac39c86af0dcb18bc34f464d8b8e0ebc33443718b8e0ebc3268668837b0ac40858181030606f41b8836f06ea219c439816103521b922f6c5ed17111b962dc83b307421b92386c3a90b8219f42fb46e58ce6179411941bd8562042c0c381810f3a06f418dc24b103506f6158810b109e06041a4808b0b8e05dc11d8765063621bc0de889b0602187c31786af0d431a4444e41bd8562042c0c08177109e0d240dd8899076e1c3411d87650eae0ea42e081bd0d3e189630f8664863705dc158810b109e0d2487986e50756029438980f8837b0ac41a4810b011606040c183a907661abc44e81bd0d2218942f9861f10de0574350819304be082c0e8831a911703e4441c12b0119213e0c086c1103706ec44c47138562060408583ab030e1e74009888b001e171c2e583f685630eac1d78187030205dc0c183a90b820ecc0c2880f0f1a0dcc15888510d3e187c389862f0c5a20b40638849068a0b9c05484fd12e220fc40d81bb109a092c87986e5218203e4141800f0312073a41fc011048e259407c483182ee198a389c183030e1e341d985cb056221441d5884f05de140c30e884d04961afc2e083a90bee1a7c30f8181101e0dcc0bb85e515a60c24331c23b0eae1992158c1810306203c1b983ab06960ac4427868905de140c38986870d7a060c0c3878d0b7205dc2e583b307421874426824b04761d5c331863f0d151c4e0458b788ca309c4328848c85631a2404582b10e131a1c5bc42b18b720e84345834b0d7a06040c1880f06e6061c3c683ab011605dc2e583b3030a18fc326864b1062039c06582e1148618742f2884d1452092c18983b70e120ac2045c5b9074219b4339808a89931adc38984c88fc7061c0c08795049622023efc1810306220c086883e876306040c183b08fa706040c181850fa604343ef4741806604ac07a46f9909e042c44d46af821615a444e43ab8302060c0c287e302161f6211cc6bf05de140c0268662811717041d4866d0bee061c0c081830b960ecc0b08a170cde1efc045823904961ac211cc183107617041d4866d0bee249c2b48357030221fc2c7837f0d7605dc2e583b3047208ec3b686af0c7e0eac358c61d12450eae0bb81850fde061c3df85c7075e119c22b85030cd2249211cc18110fe163c1bf81850fde061c3df86bb0b8e0ebc0bb82e105de0b9c47d892511e606ec49184670cd227ac31f864f12361abc48e84f30e8106ee2e583b30c39022e2e083a90cda17dc0c0818302c2285c337883b124e0d5c43f858f06fe061c3df86bb0b960ecc30e89230c12092c23383ab037606143f781870f7e060443f817707660e84119823700b61be447d81a9114a0044175808b0d9e1ac20ddc5c1075219b42fb8a170cde172c1d9861d1246061c3df824b0c121aa40c0887f0306) (q (ReplayFast.packedGroup 6 0x61c3c387d305de140c35f817708c2156c478415b8302060c05288050b0a061c3c3809d0fa6028c3ef82ef0a061afc099861f02ee14840ad883708c223c20adc09d0a4206040c180a5100a16140c387870fa6028c3ef85030d7e04cc30f80330bd605dc0ad874d0eaa1d8439c8467107a17f430083b1103a1a520adc09d0fa6028c3ef82ef0a06189409940a5813a1f4c05187df05de140c35f80330bd6061c0c08177021a157c3ca80a50762056c2988529032621dc2fe888108ce1cb4351419388c200ec35a86fb0839056e0c081870f2a00cc09985dd0c3e02742f581830cca1d4c1dd86a3110217f42ff805910ee057401e89c4814b02743e980a30fbe0bbc28180330266187c2f58724814700cc09985dd0c3e02742f583af0302060c1d483b307420614051815b0fa6064c086855f02b2058410783b10cde0d5c346875f21821c3c052887b09fa029c50f84a3018e176414c8a98814b187c0c0863110da029417382830bb22c92107c1810306027401985dd02b6064c08687d3030a18b431780c710f6029c1074193813a056c3e980330bba187c2f58181030606140ac8161032618b431780c7107220ac054820f943e14c42ef8a0e832706040c1880506fe16142e383af076219bc2ae81930d19056e01985dd0c3e02742f585c7075e06040c1810f022205640b086750b060dd40ad881506961a3c0c9c7590ece1aac31f866882b706040c281830f9e18b431780c7101620040548a1e8147171c1d78669013a056c0c981bd0d820eac01981330bba187c0c3818102ee060c11c810b06921e74051824b02b205841238a17062e18b4317889510de029c173820e848f06040c1809d00661774085815902c2028c1a4863f0756187c2f58177048e055c35786950eb21d943b3823b0d560b842c488730c9e225a123c18103060614316862f018e22540538a1e847304cc04e815b032606f436080330bba061c0c1878d04962de40c08183013a00cc2ee815902c2203c1b983ab0c3e05dc1858a17062e18b43178849105a0b9c054820f9112433c14041bd8302060c426810b113106ee21983cc82b706040c1809d006617740ac81610326248c2ef815a8327172c1d9861a82b72de45b78b430c0e1c420acc5b9074219ca098c09d026224920abc09d0302060c1da4153897e1cd2099cb730baa2c32098c18103061be207cc181030a039207bc18703061eac01d8820813f061c0c0888f0f8e017446e409d8302060c0918a60811b1aa4324408b830e060402ac21100e1013621b83fc806700cc0c08183024625da019c183013a01340888181021e06ec408808b0752172c2e080330d3e205402a81610d0e2e245c785f10c0e201c4048403083d01560c1809d009a04440c0810f00aa20042e083a90d3e20541a5855d013e061c3bf81bb1022119c12586c1030a1f3c04585b902ee172c1d983a10ce603dc35a86d30bc617943b086cf0d2617c42f9880702ba109410580370326023400887fa80ab01340c0809d0222043c0c185c107521a7c40a834b0aba027c0c3877f03762044233824b0d8206143e785b902ee0e8417380550d1618fc07b86b708ae435c1b782e910060dc440940f7830606040c287cf09f2140c40680f91025015604e804d022206040c1810f0b820ea434f88150376204404586870bd900ce04f8183013a013408881870302043c3bf81bb1022119c12586c1030a1f3c04581770c3e00cc40a855d06961a443b1873909fa13e4281880b101a204c31880f910020584173856c8067027c0c1809d009a04440c38181021e1dfc0dd881108ce092c36081850f9e05dc1d485c10bee00cc31786331026202c2f282ef0a06156433e873902c20dd41cc830915a500ce2e083a90bee027c0c1809d009a04440c38181021e1dfc0dd881104961b040c287cf011605dc2e583b3074220041a282e70e1a05841ba85e30bca0e6411d80550eda1ab430487ff046e016c0198037084a0834403803d02b9027e04e804d0222060c0c0810f0b720e842bf85830a4e14942c0880d02c204cc404404d830e06042e583b3009a1e5409881bb013a1f4c04f87df0a0605dc0c08183009a20142af80f702a605842c187390e961d5417781870f2a220433285cf0d45054e04e87d3013e1f7c0c08183009a20142af85b902ee0e840a9868b0c7e08e20aac6210dc2222a0a9c09d030201342bf85270a4a160443e88790b720e84099c68b0ce6178c2dc85cb089a137459f409f81ee0604026809d030604cc0a9809f0afe160c43e80f902c103de0c0804d0b960ecc36080f682a706040268183100a02743e985c7075e13f427c887b10fa03e40b081bb0fc6054c334866b13d6193c316886d10e20ec41a880a505ce0dec39041538302061c3ca8183100a172c2e08037007610a443b41338302061c3ca85cb076604c623380f6813f02740c08183009a20142af81770e721ad43b18723013d03de30e8880813f02740c08183009a20142af87d30116171c1d7809f0c3e19aa04fc181030620141d485c1030a2574442869f0c5a18bc43d80c7014e128c2e88a14809b02743e98187030205dc0c183a90b82061408685850f0e027c0b086bb037620f423380f70bee1a7c30f85e3009a1f7c316862f107220ac063855909fa02a435a8a0f0e4614b4250404d8306027408681bb107a) (ReplayFast.packedGroup 6 0x42423c8805101a12dc3838e849023178c2f38810901b111c40283d709a2001440648118e121a5418b8f78901f3c6c38485e71eb1203632683f69017013c1e082b0900f065c0cd4805888e0f6a401c2ab102d20062ec8dbc8fff14644e847fb81da039a3f7c5d91d751f8e21990a28fbf17447ad47d9855e205a3e9c27304c51f3e0048c9c8f7f084c22b417d82f605f405747bb8bc23d023d8c5050cb11eae166822f03611e760bc817d01a51e1e0048c848d7b1aec35e86768edb10cc380476b90d60efc1cc4767801231f23b2c5d520211896247862504c91d8e2e88d7c8ebf174480646258c4a19e23acc5d11bed1d5e26186528eab16f430d4753886642a23a6c5d91c451d2e2ec8e9e8e8317442ea8fb48e7317447b8472d8ba23992393c59b0c2d1c96157808c8e4712dc24047218ba23ea238cc47507ed1c5e2ea8e088e2707940eb470f8baa40e2386c4c308f91c2618986948223130c156848101b204444a246ff89861c1a31ec69b0c791bee10e86d88df30aac84b46e78bba416a256c15109591b962e8904c8dc3174480f46db8baa3dd2369c5d51dbd1b3e2ec8e908d7f175481146b18baa3062357c5d11e4d1ab62e885d91db51a9e2e88c148d47174481a46a18bb23b4a34ac2a904cd1a4e18b8f7e8d2317546ca468f855241b2346c5d11c09132e39384ca8d0717446c8467d862a42ca123c3a10b820ea419e82468cdf14ac36e466b92c618e2332c4470ac5198e18c90b28ca7054406c45a98a5e0c5c85644938b52194a248c4930922115a326c5bd0b6a11c42a884088c970c5c133464989f61db231ac42b0ac50cb629883fe844b0d0c112832d03c518c615781a4805323a401445a58cb2194c2d283da85fb18ec31a82fd0b7d18be28985a28c4b1a24312462d86260c5c74b462584e618ea310c3131289187634489da8c1710dc2ff46098ce61972303c22100d5180e13e82628c03127c6a945ff843a0daa2fec4dd07b5112e22584430771138e271844b07b517ce2968735096e41fa2f8c129016517b623c83248b6f07ac45c45af84be19b418a81550682099c068887e8b570c4c83745a98cb216961c687188b130ab4046457d893211fa2b6c435080115a626087348acf0c540ec456582f605f4056456181a20462250c70f0941157e0f780468abb16840b845578856182a251c4a30cb9147e24b851e8aab125c24a8d9c8a4f125c24a8d948a3f12546ad436f84fa0dba281c21d03b11216252848489d312fc23e44b39eaa39741898f96896306c417981ac89471a9c30a44678626075a232c0ed016111861158132884b06b40d882f3039d107e1f083cc883b0b440d743bb84fa02c21dac49f207d0ec62d885bd08990eae1c78170873313041e7439787ba10ac1eb439589be0f621c3c5050969090e0bc824286fb170c2774379888a135c202437387c20f3a197c1b1065e06b21aac38106a90dc62de88c511750dbe189826486af0aec38b81ae86ab0e0c0d843538b6216cc25a43518b7a170c25a434f838e06ba1a5c489091a15ac25a4207889e164c2cc848c8403081c100834286930f845d7431b858a09b2185c2c704d90c2618c906e86030c1413742ef855a098a175c0ed003d0ba6267848885cf146424642b18a5a0ffa14cc33104dd0a0627283d8849712cc2dd84b0848f15440194245862e0992121c6bb072d08e61c088e48207142c081420f845206b20f8c5910b6d0726198812681470e1c05141bd871627ba0c9c50f13d505862be824482b706bc0d881c1037e1eea0acc5750bed055e14b819a82ab155c2d88554826b131c1e7413385a206c2098c56f0be903d60be82e7111102966828d1b08663432051c6830b2a19ca04ec01308ca05542d74033813a00cc0c3818102ee060c0c281330c3e177405180a502621afc0ad819310fe1fbc3df81590a0605842c780f506a60d3c09a812d06ae22c447989270c66180c48d890f0782158438784a281eb02940c0819310fe060c04e8033026617740ac816106fe028c09881850fde0bbc28181870f7e1afc30f817701ea22c4121866281eb02940c98177013a060443f81870f7e056c0c287ef014604c435f82ef030600cc09985dd02b205841bf850301ea248c2c7861f0bd617fc3008157121e15a434a846103e1064e0ad80a3014a04c401985dd013a17ac0c3818102ee060c2e583b30756042c1a482ef0f3a05640b083750326186c0de41938d7e092c23381c882b7028c05281310d7e00cc09985dd0c3e02740c3818102ee060c0c2883b0f1a1f64407850305de05640b0858f02b60d1c1a583451042214441686030c66211442489170ac1056e0c9818103060294407809d006604cc2ee815902c2163c41d8373014604c40c287d905de140c0c3878d0d7e187c2f58177041e090c125815b104206f40ab86010d1e21143b084610ace1ad2107c6bf1061064e0c08183013a00cc09985dd014a05640b0883b101e0dcc0518131030a1f6417785030d7e187c0bb830b142e198c0adc183030e1e3441d809d0066090c12588210bfe06f2052c0330bba02742dc818103060e84052815b0cea19cc0b0415b806617745bc40a5814600cc099861f013a17ac0c381830fa61f7c28182ef014a1e1c0ad8193106e19943a687530ec20eec351883d0bfa0ec42ae868c832706040c188050b0a))) (q (q (ReplayFast.packedGroup 6 0xe8c30d8783007e1e4c03187a48f07061c0c081830f06018c3bf461b8302060c01e805f00761ff21d1c61b00760e8a30dc18703061ea401f878a841706540d64205830e06040c182050c36131403981210856146420081810306081430d84c5023e0c140c38071042207645654205840a0ecc1d0820b046e06b2105c19504151ece21b821d0d951ebe4c480ef141d1b164e5897910ae2722345c9e30dba2cca1fac2c901c500462e383af030e060c2e583b3030a07341fa89870f121f5400888188a6f1ebc586445d8a6e2c9c22e8b328a6f10d421c8b4c87e306040c1811e874706040c1882900ba2022102c3a3041616e41d781870752172c1d983a1089a08cc4d18537040a0fc45658adb140e27644d3845d04421ecc03e800513050fc61058537040a16e42e583a3089a268c1d983a1046607940c381830d161b141f88b33157227cc4e0843504321fa21f8c6c507660e841198187030611741f889d51332086c3f4c82900761eca1f8c3f103a91b1644d89e3009a2cca345caab11422792262c5b9075217041d084c48a6f0ea41d9853704190e8e1d181e50d162b6c4508ab88d170e8c0c3818107660e84119807113e5199e0c0818307520e8414e86c4898b0cfc2a98032874707941d183b3074208cc0c3818100e2276484c89d487470ecc10583a907461312320c11f0a9d131626285b90b96016c22985fd074216e40c08183075217042a6803302420cfa30dc20b07520ecc1d1c5dd074513162e583b30c82186c26246418b72172c02d845307660e841198181030a10ec07180b7054219041378667013e1a2c19a909715562abc2958abe8d170fc40d38aab155e14b452446678b7217042a783350a9919060cc820a898b0e842dc868b07e2172c02d8453076608cc10585c7075e06040c282db098a1fa443288e31192032c51f8a250c820aac46f8a2b11f2199a1f8c3af07520ecc1d083f0898b0ebc1d082db030e060421b84c516aa235446543f1843a0884503409f830e06041f8809e88bb10cc21b89e2841724141d983a90412082c0f28ac50302060c2ee845d023e23ce18281d691e3175c58e445d8b7217042a9845c866f16e40c081830b82048408f83370a990b761d783b305b923962b68aea91bb07f44c848cd8666265a458c11f0aa1229610c81a2913f17545b9445d8066171c2dc81810752172c1d0845c8f5f26341f08b2e8f2f1ebc0318796913b16e40c381810b961134039445d88ba0cfa44dc89f12ae27ca44cc5110201225e0e081ae912b1664275488f84e20e7c1c182df105a03ec0e7488b90fe06c41c78342910b0a4431c482f870a20ba441c59509191a7e246848b0a0a1664277458b8b161a7c29d857509152206277834a8e3719a4185819305221c6c24446698cd216fc287848890ff06bc12781b090fb071411381ac90f7162c42f88670bed0bb634582ed0b36123243cc50b0a221222050c259014121de6718ce708663382439c5050aea0ee214dc38907060e741cd8271053521c61c580e902dd1bf61b285f48d6b0fec2ad86b50dfa14d2169c26f035a0b4a0fcc1f903c5030e134848b01860492437c363029921b61b187ac90cf129c245484d85ea213242cc2f51329214610d81a28f9b089c3e6484f8626119c0c7c18f04c91f5e09587d6909b142c4ca481d90ae0a84136827310392126424884d0a5a14bc7ed484d9fca14c47e748499cba394c2958e50908b21147158e210a56387a422d0d10a6214bc7624841857e0b140b847b78f6e1304760483f870e122a41ec2bf03550a1614282b904d920ee148819a9073138416480ea900f088c403483784e2284c137483185f6038a276c4ed09d6141c1eb482f871609c2403c1bf100d1576038855d00e9201e0fa8806905b0b140d5482b8662078a410c3270666196a129c38904a60d0a40ec0ef0161134e269881b820e038a408c41107fd203617882f70c6d04fe09f81208ed73d3c1108ef68c03125430046ff8a5e42b2360c21904423d02326c5d1202d18be2f185df0c5e17443478695062a4182317c5df0bce1ce20d0c1a10c2307940d9819a829316340a4417f88d6193204ec17f013916be36086bb0c2116a628c812682231dac08844e38bb23b82268c21921cd044626881111019124e2ea8d1c822317cc088402380461092088c49302223d8c31090248927124c2ee86e089270444408810908f203247b190270a5e16a43838d0d09c61eac0b885ae8223204424985e50192097c12b862f0b52044481942578456169c4fa82f30bc20b5c1cd83550716078c364819504ad18be68786ff1a21124e2f288110212032481385a91a1a138c4fa87ab02e21c1c0ef86c9096e124c011862f07b120464058810902b1784827481190223c7c3848f629023179478f9027101f0aa4325480d89a2202c80244d189a2203c40685a902221b9e2e886e72099203623c80c90212204422388050bc6177c1eb85070c9a13ac1fb85b10b22000448144d1901a203c26885a90ba2178c2ef904e89a311e4064810909a220462e885df1a311346223880509c61eac2f183d709a205c432683f7004a2672407c5d91d76002c00280091af6301464e849701de04ac057480d901a203c4084813800a2f5a408c1111e59203e40687090222179c7bb480d9022203c2ec85e3101a33942d48f2e901b) (ReplayFast.packedGroup 6 0x3cc03880e304220a8422781a7154d03ce02d8011001611740368181030a27544e981b500832444071401180b603e43688181030a004421d80e5096e010407989e9139e1204383851913f60906199803281e7113c00840418302061402d801101c60a8407284b707ea10ec07c86d10082297453789ff0902146423e86470066123c24c865f04d218e4535404181f2016c0c281810022039425b843b0082284424085190a5e00cc1998a1e808324c407c8181030a004407284b708760ebc1d483b30742010449f84810a5e17944e2404188ba06040c2805b01c603941fa843b01f21b442dc81870306170403e812b0efe1dbc3c480f101e60f4c3c5801d0082010c22c82410bce153c019878d104209a42ad878f0c820d34121401192620f2402d80f90da226b452b8a0d0256016c036845d001e0f24008445d879211744c383c9160a00144bd445d81f206040c2843b01ca12dc22e80050a6e179c30d453780b603e4199853712d62c2229bc0f900b61b444b38707164a176454b445d80b603e4368897d1316120428c852f119a00ca227c181087603e40c380711342078430d440d8bb223c21f7c00b14fd0f261e483ce85ab03e402d86d114c108c602d806d01f21b445248aaf0e0e2afa05bc3e110c9016e07c85e7129203e402d8187030208c44ee86c9016e2272118c2310a32016c57680f905aa29441f7833685ab08c428c805b15da16e42e0810907de153a118c05b15da06040c2882914a2039425b823108761cd45784247886e42a2118c1850302016c1188a9f01ca12dc0c380f90d922774576873115d508c602d882914a22bb42dc85cb033a02dc575889d13ba113c21a824700fa26140018230848f061c0c081830f161e6c08687c68463016c0ce882914a20e840198305075e06040c28a09211a14b457882d5091903e607c894882bf06d40d240f981f200cc1d483a110520ce4036824712da06040c2840d048e254c0af845d07660e8403682310b82172c01b8421040a16e422983a2848f03e4019818103060ea41d0853700da091a29bc0050302060c07c812102be08141d783b30a6e07340cd4537875203e401983a1067206040c2893289fb283409589ac82bf03e401983a1075206040c1812102bd117607c80330302060c1d483a1048f048419c40f9830e06041d983a1048e01b44e389ed09fa091c29b83c900da03e423c843b0a8e117432d854907420ea42a3833f04e20a840c38181030a0f3c1e881a7034a205c03180611306005c3b8465b8a6e0f2412384fd00da03e423c843b0a8e15241d083a9067e09c4150845d030e06140d286c7079d14de1e4824709fa01b407c84790876151c2a483a107520cfc22e89d51536292455f83190db2061c0c085370f2a018c1e8453780c20f4222ecac91336278c59e831908b913f60c081851376091c03684fd0a6e14642408ace8a6f06040c280e30542210c40b89e889fb14642408aae8747061c0c0818307460fcc21888ab0072209a218c05d00c2223207cc2470b7206040c185c101f2153c877854c81f32d0c21d8181030a03e4564843113b226ec398443187420ebc1d4824700da0ecc503841383020614206c0e30542081e0c381810e5601c207cc24700da03e41d983a1046625a207cc43b048e081403685cb07660e84103823101f210ec28c8187030610341ff840b074601644d6440d8a3215b207cc0f9087608141238519019205dc4f1896f139e277c2188999081a104a218c1870306422c02c44139392002c4db440d8a3204ac1ff8401211a0454209840d08620c14187816504de1bd413986b3212213f405640f9848e14dc3c282a1048e08140c087850306047c134843b13c601b44ea8187030a06940d980f9096e0f3c1ee803512f2066c0da89d28a6f060403685190306047c182843b0ada11768598aa687df016c21d88e4848f091c1e5c18103061a1408f43c9896e03e2123c05b048e2bc428c8181030a1c8c072424787520e8419c805b1582146421d8aeb126226a41238aed0ada22744ee424780b610ec5758a510b8e061c0c185cb0a8e2bf418c8ae7048e26141f783e10f7a20d401c813a848f016c00286c280b70f24123843b0302061440480e305a20a841e582a10a6e295c02d8b3908f216e40c381810b960e84414899b0a96113c59e865b1666117435487c90d9514de133805b060a0c5c0198b3d0a32151c3458b268797097c0c3818113c61b2456486672106295a1e4c2470876226c0c38181079222742038072879306040c2824701c60a8444d80f9096e10ec1e48549079614dc1e743cb800a000c3f443c9848e03e425b843b079614dc1e443cb800a1f544a943c9879627941e489f29193081402c489b87420ea412f803310520cf42f2833890cb12dc1e743cb88ba0f2a414c1810306048240ccb510bae2a0a342c3a907421a1419d4809848e097c1d781810742061407c82d581c6138416a47e984c6099c18280330a8e1fa413d8a1f062e27fa3f4c3af07520ecc1d08a99062e29123eac45d07a1072e1d78187076606140e547a9836a068a3d2c5e7066d1e160c0818501c51e0e28c8120848f06040c282470542038a320c187030601f40958784848f097c0c0818304ce0c1430d811f0bc616e4123461b8b7206040c185c10c8200ca1fac181030a0fd21d1c1870302)) (q (ReplayFast.packedGroup 6 0xfcc298843101be29a202fc8290a320154045805f0da200dc066408b80aa017c04586d115a5022e02a805f011626844d1842b014e00540c3818107520e84364833f159209c41e882c7098e2b7a053c08b134610ac065804114c226840798519022e029c36a8aa7079a0f840018980814f022c053820681e7179c07c40a780be0ea41d082a1014e09c2045c0550116179c526408b80aa032c00a83a90742179c19f89d900661464856404180aa032c02f8ac50da2022c4d585e714aa2c942dc81870302170458385530a6200cc020840107fe045c215803f00ee076c07b408b80aa2b140c3818300b207f4004897e80b714ac4df403b830e06040c1885d0ffa00ec3c9405580aa032c04589df03b2087458a40558196061c0c080f300b60434096805513c904be10881d8825b074409684c4821b016c0e8820501e6032c0ec8211074610ac5a180dd88220ff202dc0cb03b2084408680f3006e074406585b907520ecc1d0805b01ba177c33989f3041a27c40f7841b116a183445b40dd8e260e8a02dc211021a03cc065805f0022171c2dc85cb074219cc22a805b043a086c4fd89d503620a8416389f70d52037400580050d8a12dc2d140dd806e07440c3818307520ecc10489d301ba07a445b405b842227cc10c8ab9036206b416381b300b6264c00289c280b7005401b81d10022171c2dc818707520ecc1d0807d0032007407783dd14320f6400584eb04122a3c02d81e9067e1e9a086c0cb0115015602a81d881f30ea41d0803310520cfa079c0cb01f203cc4cc808b81160762079c187030603ca07cc0cb030e060c07981d9043a2702066cac5134e204456540cb80be0c1413781810306047c0658293001603342068a79152e0c6452240cd8b72170401981810306047c17140cb8b72170418280330302060c08f85530196295459283190bce2b12065c5b90b820c1401981810306047c2a985e712620c1402f80cb04e206040c1811f019a043416385b90b8200cc2a982a104de03e45388a6f025e057c25b808d14d1057e20383da825f00442e385b909de0d2c148894081f30c140658271058e06040c1811f0b721704019855304de09cc28c8015030e04bc18c8b95143e271409580f913f626840398b3d08561bb2097c015075e0ea41d983a1140a269c095812f134203e44ec412f8022171c2dc84ef0912123c848410d9536292418c8abe819b24c400a8305006606040c180cb023e00441d0819d106e09c4150826f04e614640868a71143e27140959091022a02b42478151019a12244fd84dd1346218459e410d833a061c0c083b3074208cc038810d0632273c84b8a68821b276484b8ada81f3054408a40cb806616e40c081830b8222c202fc181030603e44538b0d019603e40c08183021a20a408f812f00b62bb402f80150b72060c1d08185128a099c1328b55054209cc06384830c11017e00a8aed030e0604507869515561b244f2826704ca0a8413d85e102be2a0c5a389af000a106c3d7805e825f032c3d280f8821b032c07c812f161a043420781770462099c4d44231830e060c02c81cb801223720bbc0cb01f20fc400a818703060a840bb805903fa057c57b82a9156d05de2f089bc82bf061c0c18059001200040ed82dc80bf06140c3877703021f8436485b90b96017c22987f2825f03e4586812d882204361ff818103061e0a07cc3a107520cf407c80ca821700244c840f98b721704171803281970ea41d0833b0302060c08f80cb129103ce389805881970ea41d0833b006614640658afd1582294418c908d141204ec00581e914f9032e26280330a3200540c3818101962b8c5268317215a27644d08ac900e610ac133856107a1032e26280f30196295401b83a9076603e42ef820c81f303e42ef8a64819703cc262810b164a04342ef80ca821b079409d410b898a03cc2ef80330a3200dc1d483b3041a03e423381e9151642340058a1481f3106c0f788ae819700540c08185162207bc133885b01961f9a079c313062a29c2053c5e7067d01b60f481d480b715244144041802229544ef90ad145d005600883af07520ecc1d089548023016c00883dd00da072c4c6801500b601b45594013802602ba00ac2d5014e10ec020801101f2016c36885b9030e06040c185c1030a005400b876f0ee20434085877b0d9a1dd2053c01101f2016c36885b9030e06040c185c1030a03cc05380150372005c0db876f0ee20434085877b0eea0ccc2a8883910421df42c7837f025a2a04004800b09f904b635d801102ee0f841f283e3025a0fbc505412d825e04b422b40a7801e016c03683af07660734079815f150e16e42e080f900b61b440c381810f22060c3c0810b0f3e0ccc08687a30aa206143b980110012002c27e83e1034a0a8407384830f42029c505415f802206040c1818500261f443ed815f0012002c0d1841300ba266409589c882bf068c20988f481e706d4020c181030a0102008c011000e016c036845d0022002c1e480f302be26b455382431501057e22e8181030a016c07182a101ca12dc21d834d01f20044005806d07ea057c55784810a32090411843f5830a060402d80e5096e10ec07c8a8509021464297803306662a5a1a6c45d01e6016c008800b00da03e43688a49133e2914121c07d036a0072079c05b00da0f240c38181030a) (ReplayFast.packedGroup 6 0xc744f0456b86be15aa171c50d05c5166e32c859b0ca9171e35c81ac8b830b1407445b9882a00ba2cec31303b1106e20d80448ab3156467d45818a0e11d404e455b85560ab46e54559843633a2100c5810401154e75585d11db513d61d38232899717647f442cd8b0e0b32100c2010ab61c52185c30b1d05116e10c821d1e510e3628c9086870b175c818430b8bb23c5216ec27b04c50b3627a83c708b6132c35941738b2e0e1408e817283b715640ed42bd8b76170c21040a385921384051419386160b1c16e40a384da12342448193014505062c884ef0b76154a05cc2c502ce0d5c071814101720ca404583f3044e096403840b9817209aa0a0c141063e047a0a5c2cd057a022a08dc289051e022a063c54b12161cf419a90f10c661a1c1c6865105d902ae149826f067212ac05580c7000e046c2b8814a83770f840dd4389849e0e240d482328b1f03bc05643ab8a921024222843f0916123417a85050aee0272106c073075601d2068c7ed01a21f92103c20d040e3db2025c025009515ae340885e83fb3dc42e981fc8ac30b142aa40a384e2028c32b45578b26165c03c455584da0b7616e82708a6714fc2da85b10a65154629f85b50b6212342ef85991205153e47c896311090b7643f81b111d20b7208dc4830236031a2a3c4df0a6f016424442538d02094a235c46b08ea01ca290c3d9112a0f5a07dc0fb01c5147e87686ef06ba0532288c0e906061962280c29304d913f614984f7908e09ba279c1af0542420a143c28704d913163d5887f0115128618a81d6890f038c26a810688bb190c2ab86f0889f0b6c0df808a88970e7c15f81cc887b175482e443b99f233fc67985ed19e910c621c85fe88530ad444b406780fa019a209c14f096e03aa206c4dd080f1234202c48907b6279c2c9856b118e02721fac50f0f610fce11381aa87e3167411643ef88de02721f6c43701b90f9603882d500f10f2e45682cb071e038a17ac12105ea04921e4cfc319e90ee616281b08767096c179808a875f0d641c084f687531aec1a2867512010e8e2e1850907b211521d0c39b074e08da1bfd0df049a0e6c11b434d8b26114a1a1c2ab03490ce62558488866f3f3418a8f448667165c0b942f5870a05d2171c57308e20272170c4d909190b761ac838301150b5623780a0853b059c0714253890618ea121c72917e50906186858f06260c540b186490d5508e62ec8e94846321c40b942258bb23cd2106c6011e9212646a642078a3e3d42102cd710aaa363a100c45907f610f20ffc5d91ea907f62e88e8883b715fc23d84f309421ada0e5c58108b21ad20e3c54b21e2030c39e408785a213840438516830f164c202405981ca03ac2888058830b059c072418382420d7419d41818b2e1674246417785a21394015c3d9035e00ac2d185130cb1057e07d80e482b707140e3808a82730a8486d412d87c20e62014c519090d00460088028822f0044439410d8022094a085c011111503e6008822481ef004422540f38022080206fc01102b503360088238819700440ff409f80220fb204ec0110771022e0088342810305a4469407f886a0f3202fc1670de20176072805985ea041a02ac4330e2100460088b0d0b96170402a810b085101562ef80110b82172c4988420808300fc08b401180222c3201dc49708f9004600885e3008100ce837821b060a41e41384011830e060c00880330076267c02c81cb040900ee020803b006601040c38183040a01642e88054806701040198411083617745a3403b8302060c14e8336806700440208187030200cc2f2803b149a29641fe85dd085629940408076807717940c0818321de0f2c09040338082004402f807f0bba08140198acb168e07bc0ea804500ba00ea019c2050ba22b5c1fe83ff085614641d18033042218a2040c1ef0ea101fe020801114c206040c189cc80bf06040c189cf139a27944ec83ff0bba14644f88033002b07bc47940118082179400a8041113e1774008800b13210046102818300be00445078b470256106c0f7881e8023042400881870302060c1d483a1082220441fe85190a5a0204215803303d207bc182833915162d840ec848d11f2084425b82a1074601dc00286c480bf174456b4015830e060c02f808b040a01fc02c89af03b208440c3818300b201040c08015133201dc21585cd00a9005600a860b1381022e04580091371017e020805f0bca01fa045c187030604e446e805880bf0c1401980410a32061c0c181d1040a01644d783ff081e01562ee89bc8083010402f89b880830154020805f046225d203fc187030623244d3405f8116017c26280cb008201fc04e809f030e060447783fc813f0104045805f098a17842e88b46813b104420d85e1168d01fe2dc85c10aa6005403f841114b227940a8809f022604ac507800b0156206203fc3af07520ecc1d0807f013a2964538802f1279027604e809f802a027c59f80a716d1027e00a90ad0dfe14b45ac409d93ca0ac44f4407f8b7217042a98015030e06040c2848d091612dc247809f12e62d6452c89e502a242b432981130fc21e64294852105c201fc1e185010139029e29890ac813f16e42e08553098a00540c085cb074219cc229809f13f62e3c538843702a2223204fc03303c2027c4e789f30a6224ec49c860d11b5027e0c38181013e))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc000803504de1b14437811e806b0afc15a8269063e18e40ad8103006911ce15084b710b22452008c2bf0bd217d413786fd0c0a004404f81ac87d710342aa82a1080e133425b856103a20fe41eb83eb10b211cc48ac0ab0bb2238a488ce0b1b2e215c60d490f9c0e305c42b8d9291c737a42e6cbf910ae35ba239c2bf0bd20fdc2de847108e617d413786fd140200442e681ac87d7101c26b84cd0ac20fac04e853d11c6122a2fac2b5063e03342fa860504aa09340d646d38da63aaa482c5d11dd1240e4f3834d0919240673e88fb8bb23c42475c82311d639f447ac7bd1dc523ae41188eb0f7a23c62ec8fee91df17646f948eb90463394472cf2f08b6159a471c57705e9219e29e88669047208c74f40a78632029a46fc4110e9d010602081d691bb179474748db8bba235e7b885d11e951196270851701d2123c23248d58bb23fb2469c09500e1233665185d11915232e4d889b5111122ce2a5890b0a3f22cc28f48c980663fa2461c71909ae083245fc5d90ba617847f3405180a213b245bc5d91bd122d60008ca68e6b130c39a48b3818243b228fd0ed0aee147a458c5c5031a02ea028c16700a1139627286f08ae70c1445944af8ae612ba0c8c1e904c601b40cf8190836b06d42e248af8bae32ea456c4bf098237c22f6cbfb0bda3002455c5d31fe11ff62ec85dd0ff91cf60a785a88d33235c09341c79ba617446e740c7928e152c063873d21e20cd40e3836505e20a7c34c8320914f33b42e88cf08a8310cc3dc4333a0ea137c2a08489046201644fc839d0665229666385d11995227e7c985d11f6522762ee900c8f470aac3d18342913712dc2034895886a1ee2447c5d1207922362ec8fd89117175c81644138542104a439c5d3209121c62eb85d91fd521b62ec8fd090cb17647a3405380a643b2430c1ef2131217e6e783bd1e9d217610c806a8aa7177c2a9485b80663b72423c5d919ed20e62ec85d31bd520a62ec88278ba63e42073c14f01cd208e2ec8f8e904342647f4481f8ba6413240cc5d90bbe1ff2404c5d90ffb174c7f347f38bb23d2a3f4c5d719291f9e5f48beb0df22f7a3f2c6db1e95062e450818b11491f862ec85d31f8d1f7e2ec8fdc890b133424247db8bb23f123eac7df1e891f462ec85d71f911dde2ec8fe08d9310444ab438d871a122a0e7c647039d110e4fa85a7088602840de86c880df04cc16885630eee168403747c9896e0a8442b47c78bb239523dec31521b61ed40ec47b987a222fc20040238d9208ac4fa825900451ede34d833e895314ec254409789ae133404e8789044e025c03a47b1812608323d7cbc510ae34d23d4c21b0f511e9e10d856685bf0b7c19f47a5a132062c428439f873e073a3d1c18d04c51e863a68e54860309cc18047998f320f623cfc0e30f7203a2175c0e903660baa344c429019620ea2c5c32b0b1519de137826d0a1e0c1434486768f3712fc1b94681823609ba2b5c29111f209bc28783810ad61a0434d85e1067d1e663c483d6880b137c20290748f2b0d4c4b0444b852223e4287844b058a113c1af826e8f2714ec433475d88021d7424040a5814a1e4c8108435201d1e4e21c843720091e4618a82648b2b165432e478f9f3e13447b4478d97462fec2088c0c8307060c093435986b20cea3c5c0ef1a951e2626680f68f0b0c4c18a8e6c8d271744349459f8b3e185a3c1c59901391e0618a821919b11dfe2ec8f8a846308c4072477d8bb23a8a349c77d0efe1a4c71f477f862a0c4c738477d9e7e3ee418c8e488ef70fac04e410190f204023bbc4e501d511264028447090610220acc35f02b11106220844887571524204907507551dd628685070911017602e80ea8ee717c40924771905e05c229fc53f013a13fc20443ab888e0eaa3b7c20d0b020f5a3b5c21b0f811cae7cb86a91f25094618a850280a3190c039825100a11bb618c86ec8e53175479547238ba23a8238dc5d11bb91c562e88dd28dff174479f46d197f21b4478846ed8a5e19ea371c3190dfd18362e88d148a7f14fc30646d5922a3f7a259c4b30daa0c6418a8e448dab432c71d43b58ba2173c2e98eb0840b08141da8fdf09323fca1dac49707691b460da8eaa892b318c24a8c5a83d707bc0f58c5a8d9b17647f246c7837e070404546c5852609ba34bc6970c6d1b0e0d881e104e1044674d8e1f1d8a04446dc422384460c7404546bb8b3201ca35cc46908411ade24a870c8d0b12dc371458b82361a121b2c27111861a1a190c58b06ca0c8235ad0b310aa205a0e2c1c507e50a361468a028187122c138826f024a030c43646b38baa32ca0bdc17902f6045217cc1470ae2219a016c02d01c50bce17982f904d919261cf86488d57056c0d6468b88721bb22afc4150256157a342c32104da0ad4045466788720f32224c4490139197e75985d11dcd196e20a81ef0e9d195e0a880ef01a9194632380fe8c9309642ae416f8cc205bc2d083da8c8f0bfc47546418a5a14bc7d046298856185230dc39d039d00c610680310e31128e15084a2829708a404540df8296037a2acc61b0ab2337a30dc76b04320874789460d8a720272287c6370c76143c4b144d389a603aa289c2d101d50b06160888e8747144c1d1444f85e6113a040c5b50101182606487b688970e74225460188521c6a2e6c2f91045012e238804a8b97) (q (ReplayFast.packedGroup 6 0xaa40058005080e12dc42c40c7926a3462053c40d014e177406341739b6617546d540c782e6029c06382150f4600441f585e5038e0bba1f5c8cf09be41d40728489001614ec2b5833390f212d2177c5e50d6a37520e3c033038d085605385dd0429087e0198e42842b05cc05380110bca085400880a702e6179410f421590de00cc10a421f8bae085635a8f7b0ba23d3a0b9c0a70bba00440b982150f021e740268e11081e37c210ac7a300221e041de82151f2905ce05380110f4605cc10f82ef09be251c19c800506650bbe23686f91c0d087e05387a300220abc064909707d6171417787d9036609cc00280090336179463c81e510be237c3f34173843e00443d18173055614343ce889e8a1b0aac236421f80220abc0b987a2834317447224173a12e0fac21e8786814f10340d087a30022002c0538291000a09bc10f907502e6151a10fc8f9052209bc1c082a1033a0b6c1d282f3101a20ec43d81fb09ee374410f90971f05087e2eb8f72814f00443d181a100161434374821f0bde37c46f98ded014e17846e745ef8bde3fec21b82210066425c1b58f530542209472d45ef855e425c35a85e11e9d087e10f881711420abc21b82210bdd205e84b88a08a1b137c244834b0a1a0e52374c7170dd21eee2ea90568dd30abc2ea909720a1128e70485cf1c09068600881a10dd2101426e84a31c0d1e7684b86070542053c85547879ff63fe41558603001635ca374c4050dd1184e49a8fe68bdf184c02685ef1fe91ba60d080110dd237846f18ddf086e088436546e98dd206840088ded0df237c2374c1a100221ba42f087871c26385c3d38dd68f0f1be44018dd48dd3174470786f91c210d166b885cf1ae90b960058690843f37bc2e78dea8343103400887a303423e3c10ac215043e0abc7dd83ed0f0d087e84b88170f7508562e883eb055e3eda0d0c0110f46062415486950176425c13983450f3a207c30f81a10b8a439c0d982e5042a087c0cd80050012079458b8bfd192622243a784150dd1068605d82730552425c2e888a30bc206847b948a3817609cc34a83050552425c82f81a10f823dec00280090422078c60f8cb703ca237a40fc011017609cc15490970f46207c45085e103423d3a450cff90b9e3fc240fc2a9212e207c40b85d51f01207e2f082a9212e10f62e8843c834308640d088a0894710dc11084a3212d181e21b86068f4710343558011103e3b84451851920ea1e8a451c6dd1db91e8e3d18dbc903f17647f68fe90dba175c28c90751bd1197e40f865e90df3d4c2e88f7c8f470abc38dd0971db919fe45188091db5175e15790968adf17643d18fec895721c4369446d8e3637621f5d097113d0ed61da85d6802311b42b7840d080e155426682bf12c612ac00882910a9e00141378637089619fc344815880230fac2ee801087d711b400882e707d61e8242cc1030ba214566608857176112ae255800508da15bc255800b0aaa21642ee82e70542101c25b84050a2a238a255c8590bba11b42b7885905ce228c25543eb8ade11b420284ab07d615bc23683a90ba6336a42cc46d0ade15541508407096e1014008800b000a1cfe47185d50d22306442b8e088cd7201c2e5808a8a2b11b42b785d1095710147328d19075238121b2c9e10115031e1b280c685cf031c4a385dd05cd0a4e2558339099a1404149866a84631454118446d88da1cfc42c88f70bba3462030c73b082a24dc030804490b317742f288590ba23fa44a78f4a90b33f9c824843707fa104442ac009195d1ece49a904b0baa3f9a3c0cffb0ba2417a39fc5b708d91bf67d485d11f1d16de2db86ab908e336a2dbc5dd0bca1ab47558fe91fce16dc7a54649855a194a2ebd04b0bae3b6a236c40d08da15bc6778d210f7a33ac67b85e10c1f174468c45838b66114a236c58308da3e3a2c4ceb50f7a3a22236c5830ade3fbc3de8f4b0bc23f9c7f48437009a3fb4354846c8b0715bc00885d10b063ec47d78fa90bc23eac3d98f3c8b07174420285890bc2160c82a83ed0beb002465a45838f7a160c1f68f728b13413c8268e052092226c2c445ad8baa3eb22c1c00918ed00a624780288adf33944808f111e520fb4241c00918d90d964a382e78e7e152c19a832106c9029e05384b705ce1b72236c5ef0c1d0ea62038555096e0a84329437586261e02100c45904010d8e1ba83628583093c324422980160b0208bc5b1022d088e1148222874716cc1d141878b22061a1b1c583075100461b1801087d720046f4436387f2137c1f540118022208c23684dd06c612dc2418dbd1dc2162476e4483916e17647f685891fd111b61fc83eb92060f6a1b1c8f11dc5004600889010aaa0ad415084070dbe10342b084b7053e05843d083eb116e194c423429f8fe63a420b0c3310532072408f85e1090605841b180bf05fa0a7a008c8eb00222402213c49f1039029e04688550a0500462b084070aaa12dc15080110f42029c1f5cdbd0ca6336a126ce0d0ca63482053c0110f4215842ec8fef19ee029c6f4420986be143a0e8c1d109fe045c30241d18b5a03cc104824d0d55045e2b781170915040e6638cbf10ae2eaa01acbfd1ae6215c6f640118aaa0a8420384b7081a00447718ee1011a3b72008c3eb03a20fe420383d3099a155420689630dbe135c2b088c508a6109c237846d0022) (ReplayFast.packedGroup 6 0x3efc29880050db21004108842b07b60f5c0fdc075099a1c620f8c7bd20b506860b9862103423e740e3c6a906321b5a0d0c0a702e618847d841738202029c0b98f871ea63da429888110ecd05ce0538f3d02bb14347bc41018202051e2718fec8203029c080874b021212cc7cb8f8b0e561b5a080c621020208e47a94101820208947434101814e04042ec862d1289040608484b3128a3cd2053c0db0bba029c20380890202051c0ae82f5062604dc2ce415d8c421c820a3c0090bba051c7ec8d771fea157c64b4147801200142ee86130846042417c862117de3e2c7c88d5f18fe03bc49587d68203036c0538407000a12dc08081038bba1ce2080cbe11a9a3d4c4738f3481cb17741da40db8bba19fa053c109002212a420387890f32135c2c0820c8023124c008814707e2103405384df04620392053c27b014e036c0a3815d19aa36c472081010d6a38d2080c0db028e124c2038555096e0a8400580050f5d029e00885e70202036c0ae80a70206335c2ea8cd0820704040ae80a701b605cc0a3840d01b6040a053c40d014e051c00884930bbe043a081ce330bae087a080c0db028e124c203855508da12dc150800b000a36b469988571785036e2068011028e0fc4249810901b6137c072d07501ca1224005856b0a720cca06dc147081a036c0818493014e04046738ccd03f6071a081c0110bce040a0b7d08d1a59040e053840d0202036c0818dcb1c2a198c6ea4103814e103406d810102de040c7b9416fa0ca3ccc3ec8f848207116c36c4101881a036c0a38493080e155425b82a10016001448740db8022179c0a3810301b633ac0198ce481b700442f380a7028e040c06d8dd10df600cc6e640db8022040c06d80a7028e124c00583f102de04040d086fb1df2425c1578f76834305440d0821d00661f743c58bdc83433c042eb8f86820700440a38493080e155425b82a1001600140d08103199217442ef8514834300440a385e7080e178c2aa82a1096e0ea412686fb1ba1051e0a380110462137c0f88492828f051c2368cd3028e33bc00885e30342051c1848cc9028e0c5c4a28d1e861300442f18d2085eb17447db427b8bce00420a3c0110bce051a118c54920e9051e0a38231080a05746d64231828e0044249810904f608c46ed427b8212051c00884930462374418985031c0d08c626f81f193ce41dc1ca800507ee11141184147881a051a0b6c39302da0e2c32e41a189ba124c2fe83d90b4a279c00283a307ed051e064815d028e06840f88e371cea390c3478e4c83e3029c0a381a103e23eec7a18f0706123efa0f8c1f1101e0ef483241f19e6212d477f41a1814e051c064815d034207c471785d71c9507c60f890e70442086472041f19c720fac71641a1828e029c0d081f10d821f020f8cef51e0a1bec78441a1855a14344a283130dd23c020b7c00509250576008822d00220eac2a484cd09ae0bd42bd809d087e11c41eb4147814e11b40a3815d1c8639dc3de8e4c82bb0044236814702ba17442ef905f1f6e12d47be415d9ea63fec7ca84b51cb5051e203801109260024053846d04f6051c2ef815d034239220aec6931289051e25b84930192001437c8011014e11b413d816f068205441b586490ca610ac15083d7117606c41ee85bd0422051c03285830742177c1bf85f705fa123c0f883c302ba174401e8cae8df3002c24945838bbe1d02236c403002109ee259894504f63e4a053c5e3002300442c140479fa6173c7eb40118022011c2028dfa808f00442688011014e011c249846d081a1be47ec446d8022029c023840d0f1d011e00884d10022029c023849308da1be635f829109ee3d8a023c04700221342023c011014e011c7ce8f630cfa409a268c5e10bdd011e053863f0022134402385e51bf61f647b14047808e124a268c0111f3a134405380110f0e179437c4787918239844a384df1bf51be60088f6289a300447ce80a7002213442f28f62814f029c008840d2049029e00886f9014e3c7c008863f0926155415f8485069b10a433580050bd2112c34440a789260d3426f8005014d0d361a68786814f029c1ed47878022121635f8fd0869b1be42498011000a0d3425b8dfb1f3a0ab4813808d20410d361ed85a313ce0d3424246f9802217742f7c6e11fa10fc6467882f07e2152483a81748927124c2f785528dd3425c7c2461b8e4e220c30b45ef9032124e00884931d8d160e0088d0c8ab336d42e885df1b7d100e1d58549080e122c26b840305c60f5a2a3c5d90bce3d2a29dc5d91fb5143618b894484f73cd42598502848b09ec12244b58626140a249c5d908db00447e843eb855a436a1b5c6530f6a0daa1bac87f035e186c4af40898c8e022210ac48d0f2a1222053c9e70b06168a008c4050021011e26f894707d500460538cc90022085402385e5014e0dd210ac40d014e011c00887a303f608521bacd1b006633aa0fdc19d01920bbc47c829104de0c141c082db05e620ec0f281fb03ae33aa177c49319ed085600880a7033a1e8c02380c9038f031c087c8f9052209bc1c082db074a21ec4064047808e17740e34047838e004405387a319de00240ce85c521ce1a5405d81b304e617840cd855903ca011c619868f184d011e18284111022011c28c8129021e04941ba8cce838f004405387a3038e029c45341c78192))) (q (q (ReplayFast.packedGroup 6 0x371a10fc011088e087c1eb41f99a8e2f542138f2283e3101c0fc84b703e10c2601881d1038e002c16c83f9066612dc0f8810f046107c601881d10016155415082bf069a1cfa0e3c0110062074417a8231030f004401882f50ad6071c2464035806a07440c381f100160d9418483871bce0dfe1bf822c870f00c401a818705b207c40e8800b06ca0c241578387091a15247a380331fa90e1e25b837f17ee215c6b5437f89ae1334008844702ba14fc2a4835109150d962f384071bce3f6c7ea84b70e490c2616c803103a200240f8800b006a06740878083096e0c246f440838022123424482150a7211241a8808286130d946b7410f8522043c47c826f0a1e0e043db41f1830e178c7e841879bd200c40e8800b06120b640f884b7091a146429e818708020de4215834b0eea0f521bcc489091a004414884a504de03dc04e85c908d60f52184c031061207421b2c2af10ae0d921b5c5e1021d0d96601808d17f90cce246856b042907c60e882d9001607c401a430980160c2424685190ad60d2c185c77520fa0f52184c1d100160b6401a84b71bd207c615785cc838f00c400882e70bca0a4447c879304de0e040de878905b601e41d68232806b00c40e8803503e200140e3840703f2155425b8fdb1faa0a8404641f18022178c17a8f0c806b0744018803503e20b5e361824d88520afc33541f1806a17940e34035802200c40e8803505ce02b40e3cf1703a200c4118829103e219da056c4290aaa1f3406682bf06c900d616c803103a2002c01a8e311a622f041848daa806b37a40e8803105b20024126800b061602b401881d10016101c2aa84b705420b5c0e380348617300c6bc8f170613101c3e48554849b0044018800905ea371471880ad97a631ac0058d4501de04ac05780ad091e09cc244826d096e0a8412642f5924210a419582e38f9a022a16cc00503a3074413dc5e10cfd0956144826c843f0f4c10f4161866220dc4eb882f02c1008e008822b0d8627d40118425037a095441541d184f600c416c885b0bb2074216cc6cf03a309ec0e8819d0da218c46f442d79eaa02347a7427b84f639f406d827b03a21b4c01885550542101c25b829305ae2f2c40088570c450b5e757808d1d6909ee2ec8f1103a209ec0188555080e133423942578022133426b87890f62027210fc011099a230a0fdc227058206b204bc011012e101a0fcc01106f2111c2038403117616f43b740978f26025c2c541d183a207e42ec8e9110b600c20fcc1d11e96232401841d18cfe24040188011080e155443e8743043e135c15a82bf0b7a0742018c03103f2178437e41f983f607e412b8e0b001600141548407055b12dc4884257806217840fd865e83f307ec008803104ae07e4796425783f60044018825706150a7e4968c9083f700c40fd85e1034107ee01885e103f509ee4388eaa83f709ec15580110062095c16c81fb0cfe002c14f85d12092413c6c886a9000a3054077808d096e12242468899030e185c3f6415d855a057214fc2ab0016001420384b711c509ee01885e104f6004401886ad03f21aba13dc011006219fc78881f9845627d42d3800509620b5c1aa838b03f20f920fdc5e5006107c678986a91e2d029e393859f07b502263dd8fec806302246ed80891f5602240188f3d0ed63eba018c0311e0602260448e07011207c405340c1928e152c4858125018215dc1c341f19ba206842ee87a71c19029e04480311b9102260188089041a3dcc0fd90530ab6029c86d9054814f04240f885dd014d07ee8298f731e5223047334089811200c40fd868f04631ca478841fb8fca02260188089046209ec0fd868f053d0ab643380110a920eac10f87992176122a14fc2ad21b63cba13dc10903e217740fd82ad014d09365e988571a8908c61188f2d0b5639aa118c68f0c4238ca0fdc68f1e590226018808910ce0044203879909ae1e242c080750422439c77c41f190ce087a0aec011088e201426b876f0a72129c204857905f9022646d8f7702ba38f2018c089002200c422388050bbe100c1eb84d70ede14e420482e30af20bf40f8403181123eac04490530112381c018808903f608367f485d520a107ee156801110ce101c3c48799046212dc45d890d08d5029e0fd867e8063022470380110112029c7b9820d205e39d483284f30e2210ac1ed83d7099a135c018420d81123dcc3108e6683e310f430940a78bba3dcc3c088fd0c4239ba044c0891bb6022410680a70f7a3832053cdd1011307c410680a7049a002400580051f5e100c7ce8f8f002217545f98fb11aca32047d686a901de104443384070f121e643938089117611c43fa424d904607c6106824d0016001413d81f1055a0fac6cc8c1d1136215a13dcf77055a3de444d808c849b083414f8147049a17641f58ee2849b0fac7f7421f8462101a053c0a71c8e029c1068e6b1cda0fac71e420d841a087c2ee86fc843f029c10f85dd04731b947f6423189ae1334008877b0f31087e15685dd0cfe00140fdc173128e002c25b88e30ba2305442b8d9082e71cb472a40a782e6087c0538dd11bb60c4c0088dfb1bd238342ec87111b7a001421581d907b60f5c10881fa843f05cc053820d8bba06863468de882e704240088447100a133426b876f0b7a14fa080c5312119029e00880a7020205cc0d081f11f3e) (ReplayFast.packedGroup 6 0xe52016c493055e0e540168193046e21b407e88ef0a561ef425a8400805b0abc1ca802d016903f626089b30a5641c44358ffd092e369205ac86d116e13044d9852b20e24152016c0fd02ce0abc1ca80b5005a089c469402d82ce0d5c25483790de206bc01686ba816b059c15783ab05fa02d225ac4331bbd12a615083df0a32176425490db1f163e543f18f9289533f6c8438ffc894307a409d44938fbe0e52243c79b1fcd11ce3ed8412819b0ad4066447188561c0445b40fd858a059c07e832288b7033434042af88b6403c1ca845b099508de11b82ae88db0714045445b90320122224c2970c750f7e09383df02410bf617e854d0b66017a1d5c5b10b76139c02e404982fe01242f283aa8093036c02444458986036439e89be888308ac1dc43ab84f601220aac3310e9101267698e9100920eac0aa443f8cde370a024c049082603dc77143d387b6020427643759b860f4c6624049809205540c9829b0aa634fc6dc8ecf098600ec753429b858a0ee44af8355053609aa0fdc2c506ea0ee2024c41302aa01240dec19300963b447468ecf0f42211418c86f28097064c402844707ae155428382c5037a13ac0fd899d0b22012c20440499d8e00960c98805088e0f5c03985550a0e009416284eb0a8a05a40408049024110f62da817084b7171c12d874282ab036c0aa42af82ce0b442898357090d05fe1ca811082ab0e54157811180223aea037c7a1108a05541a0806f0be6044475340a787ae05fc45d406f8f420c5c03780a712521aa42f98ece855f09ec15741c7838e049a157c43f087a0abc2208e9d1a763a8c74c84438a562742220c0351dc63a441bb87a71a72125c73d443f9d3e23d4748443d855e0e5469e8ec31d720ddc24b8ea4884f3a441288cda88270e5475d4235846a190a15bc39d056d103641683570445102e2f38ec6813f08ac412829910560afc04f89f4880f0004270851702ce001c02c43ad8a86113215bc3ad056e046a202cecf07da3192201c5b30b32168402e43f78b7616cc2a641cf90fe073c3cf43f18a5e0c5c37942fd8b2215342dd84e6828b10cc37540879d523ad475982fd1c35014e0298144804f1384168841d004e021a174c4a505d10fae25b9070875700cc73e435d843621d205ac1670dde43b41d5835d067600341c080b501c50f560038c6687a71bec6d443cb89161da424643bf881610ac20443bd8a92122c246850509de16642994027804e03a21d5c1670dde43b41ae804906760e0c03841458a92147c245405382ce15240908053028a08b420484cf08810e561ca8edc8753104c08c4395855e0e4c755411b823609b207ec0e301d603f401086bb09cd08de1688133083a0e5443f80270796059c11b43a3897e24241df847c872b0b4420e802701c50e4e219805780ae0f321a5c34b0e910e1e25b82c50b8203b400f81b3035d0bae16882eb08390dfe18286c486f3059c48c86f086d70f940d6436592961bc21a6c5570ee201e2043c08706650106296804105610d2e182850286731384246433385a21384288432381720b140b386f106ae2532185c1ef09410c262318c6085fb1aa437642f78a5e427215ccef3063238a212ac2b904a902ae05583390a02000c42642db8542140216cc439083d08d639b8234855f154c76342ad8bca2052149c5dd1b21095e01a821f8eba14ac0fcc5d903f104f609e867883f320242ee8fee83a317645fc41c78646053409041878bba40ea0b0c16707c9057619181e2812f00144118005012e3b1c2ec80971fa1051e3998e7c822f0044654410f8a56204204bc005012e043c2ec80031a82125c06d83771dc5043e04b80051d56043c40488710bba3fbc29583150c4a0dda087c005021e09ec744410f901217847a540f78a561d72039c011046a0f6c039816909d902b624b8868812f001401a40838c6a37fa01ac03500221a8201ac0111fb900c620a804c80470a843784011880a10340088035011100460188293015a00442f284070106008c006816104ae16f4253811705f9020e01880110bca057404b836a802302b40ae8031052600d4008808300120a4447c826f05420e0404b810f05b6219c17b8885094a03dc04082ad06f1025e148826f11f20e0404b834c815b0014041c147006b07440418031015a06742f2803506d61c5c05680310106179420381d1001606741b584b7000a071a041c03503a2020c005837f030e1afc0c380350e2e074416c800b030e07e40e3c0ad055e00d42ea869110ae30620c3c03103a20044041886700120b6447c80ad033a0a44137838105b60bdc44284a501ee02041bc84b7075a08cc03c814f1406113c41d81e5060a0a8406c81d71ba1020e16c80ad033a00d40e88009021e002c0c38083043e1afc0ce810f038d061e01a81d1015a067408785e30d7e0744056819d021e00d438b81d105b200d400580ad033a043c0c381f9896e12341a585190615061e15780310db600cc487410f8062061c08741c780121acc20885d51cd20cb482c40ad806207440e38407015a17941b58230815b135c0088031000a002411586c3015a110c420807883e304ac2c741c783a200440e38031015a08c4008803103a2071c056829111f209bc5018381060a113c41d81e503ae3be20e3c0350062074400482d9038e002c18481f1021e020c25b821f03f2)) (q (ReplayFast.packedGroup 6 0xe8414d810b01f50d861898040806b00d41ca85d919ee208c1b08819006a225443643618bb222fc01a87f3099601ac7ee4317860a1c4a17ec4350dd50bde2ef905c825304a42c742dd8d0a0f3a062cf470a823d3a035c439043a140c06287010c2a09040354257983a0f847f740fd886a1c4206dc7310fe240ba01ac0fd082603f474f803501fa095a01ac2dd0006036c07e8035084e1ef4749403581b60bdc07b803485ef03f420540db81fa036c66e8c67179e3bbc17b8e97043a221c49b84371dd2177c76842f78bce3b441f68eb485bb03f405a42db81ee3bba16ac315031f063c0eb42b38a321dca07ec7db1046211c07e84cb04a207e2157c3170a5e1c1c1d4826681fb151c07e42758ba2401a12bc0070169087e208840f18bd07fe62d80611d5907a60248d4283bf1ee42198ffc825f1f6c06740a7825e029c1ca80250a82132a0e3c003009106f60088f58825f04bc06c8024825f044401240d980221f6a067c0491d79029e33f85df004a004443680a68173059c08f40a7872a3ada04fc7d11d75021e219873a804b19fc2ee802480df012476b406d80923aba016c0491ddd00960128035025e009601285d900da1e84012802d038e17842d382a1120a192c391402d805a01b43d085f300da00b404f80870f4207fc03787bd05f901be3d081ff1d2601bc743409f805a009403685df100a12dc2ec89050e0e1d3202ac22b0aba0b54050843d03bd012e6db85d5058a140475f402d804a1764209402580da00b402581c700aa001c01287a101b2027c2f98f470942322a04fc5f31fb5021e0de8eca80ab012c036802d010e02e43d081931092029c3ed81c70326027c0038054813f0b747a340558326015428082c51366027a053cfcd1fb63ff43f1900080ab064c05384a100aa22ba053c319070a14bc379888a810f012c0e3819300da00b400380a7010e395429780cf1ea642747a240cf8a5e0c6438f8c930de6325a043c0871d11029e75a85d30bbe3fda025c06d005a036406780a70f42095c02585e1043e209a025c7a1000e012c112813b03d23202025c7a100960c5c00385f305ed095e03680cf005a036405387a10be614ea053c4470006029a067c0d900da095c06787a10bc220a410fc5a70542192a067c02d00da036410f800704ae0abc3d0852f019e3d0479b90871e71033e16d8f471eb218fc18b852f033a15a413282670cf619e413a837b05661c2c2e98761019e11fa16dc3170a5e0b6c16e8f5d0de63d8216ecf4f0fc63d4a16dcf6507e23da2157c7a1109e3e2c7c484a100aa320a12bc02d00da036410f87a11fb63f343a98ffc843f179c003821f0bbe07f210fc4b3043e213c38f8c7e843f1c7c62940d980da02e406c82571d6907fe2f98ed081b3201425b8e1b0e0e3ad205cc3951d49021e03680871d5d01b603686a11fba01b60ff8193005a000c05c800700da0f4c215802501b2176406c8007043e1bac763421f98ce037476840d98172064c06680d901ee3f4206cc21f1fb503367538db51d66016c75a406d819a17640368ed2819b01b47ee409f9bce37b43f18df080db0abc01681ff0bb2001c05c819301b2084411380cd0fd2027c0368f4a819b1b14066850081b3000c00380b9032606c41b582a1029e0b6c7e58de50986036216dc003035a02e4212825908e201d2157c02d03fe02e40c983951d7a3b0c7528db71d8218242ea8ebf011b0b6c04641ff83fe00d40ff812e84f7177c7d241ff84f607fa12bc0f71d4d07fe0ff82af04ae0b743be85d905fb03dc74d42dd9f2e03dc7c5425783fe0abc016800704ae176400382571dc61ef462c810f1d19095e2c482dd04ae03dc7a34257862a095c17bc71f19150b762c482571fb50abe01681ff0006001c40284b7088e0f5c2ef88430fd610220ffc1ff104509162658394846f17641ca41ff84f6104c2ec87f302671ef47f7408f8b260202016c02d038e04cc7d58133005a023c2f38edd04ae07fc6c44133809200b404785e7026507fe016822b03620a8416e413384ae04ca0e3c441013e08ac2d389f509620afc160808b063a09bc1b081e2811f023c097c7df0825023e20984cb009200b404787a1025e17843a987e0825f179c436408f809200b409783f9011e17842e987e10eda3812097c049005a04bc099c5e108a1023e11585fb02ce0ec4038846f089a16cc2c98599038e023c02f412f8bce00b2069c0ef01a5012e12b8864805b00b402580b501fb176412b8fd08097206405a4025804a012a05ac0491db900b6239802d016a064c3d080fd025e3a3c6a98f6f048a3cea097c2af01fa00b405a87a1072a064c36690190a621ef48438fa681fb00b415780b50f42064c07e839503fe219409780551ab104be122822481fb0abc01680b5072a1e8407e8237109e064c2b48319215210cc6ef812f026508de0c9884f0efd03f629d8193109e1d4c7de40b5855e00b405a87a1072a406481d80550eed02d601682af016a03f43d0886502a63dda07ec0b5005a386474a82f71d2d02d6157802d072a02d407e82370f42054c82d80550942000465e42379cc208dc81984a1116908de29d852f06321bcc81040fd81fa1e840a98c1b0a5a42a42b4848108660f1c1c38e1281fb398444682f7204d02d605a87a1109e054c3a98fba816b39844278641213a3e7a016c02d0fe6) (ReplayFast.packedGroup 6 0x76c24b821f173e0ddc5d4421f892e21ac23e84b7043e3044208805780ae0f1c1e1421f8cfa0ddc86d8bad00462eea0edcbb31772043c5cc415f80c6125c0af8cb506ee32820afc3e1092e11f425e84b90212057c20f827904ee27441e1817d0822105c0fd8b5b0395018e00581db187e018c62341db87c2002c0c485d5083e0f3c07a8d8b14422874208842d07fe076c1e140f5862a436c35e826503b2075c15382a30426067c0f68283003e433c07a41f9801607e40ffc5df0d4d07ee18a90db0a3a076435e82a70f7d07e60fc81cf892e1ffc0e741f98bbe1a0a0f4cf6b18ee002c6aa849703d207e45f6837717c907e61f083c308223d8a0f4c00b1aaa125c4e8851917ce073e1f0841f077e0f0a0e4c1c9038e3e8a0e4c1c91aca125c0598e47025621a464341c98f0a09920e3c265062a40ea0b6c00b1b19057e24b8265060a0acc4e8415b984a19f46234155802237e20a1c619020a11da05cc5d1209d023e37781670172050c2a6859102be023a0a8c0111f8904fe3b28fc4823b00443b241198d461b5207ec70f1fb903ee2f38fd081cf174469140e59f9217542e78fc681b7084422e40cf8386112a066c0110a41032600883ca817f21cc76e40bd873a08a205ac0110d3d029e1ca80ce811b001401a406f872a3af2036c0a70069016e1fc8096804b009401a404b897e241a016ccdb02fe3b4c016804a809b16442a6402d872a3aec05a802d0bca02f42f1804d1d4e17442ee8ec8809b10dc12387a108021464303804d029e177409f805a805b02d4037840b02fe1b4c037802d00da088421b86eb07f2025c5e7888707a901b67778eaf00c714ac1ff83c106ed00b601680630092179c76540638a020a8438d402d80c601240168d430a562744036406387f21b14280830506620a843d088452152018c0d3406f8da601bc7718e910cfa208a037c06f00921ad4749406f89fa3a4202dc05b043e3a22033c4370432140c347880310ba090430a40658cc205b202dc21f03fd006e10c8435110d006625b82a100fa00641e3801d0036067c07680e700c90066150807d110e019c0cf814f0ff60062025ce7d006b07e401a805b0222016c1ca4035806a016c66d403580b63b7401a805b038d00d602d839500de3ae47608ebd019e3a9405f8e1d006a016c1ca80cf1d7a0234745804b0d6e140c1bf8ebe811b0cc404640bf80b600d41238eb70bce3a2c10e81d9060a02362ea86c51d7d01be02d80bf011a01bc76b8ea91d8a001c1f68c5c811b02fc02d808d1d960b6c05ec8fd0bba3b92046c0bf00b60124003808d080a3aca046c05b006a02f405f80c901b607ec066808d087e36e2046c04909861adc23e83c1009a3b440468ecc81b7012419a86c501c9032602483310bc21b141da40bf806a02f402d85e7019202fc0378ea917923a3c0038c5d00fa177c20d8ed4819307ec01a40bf8bce02fc6e08eed1d5e3a4c261847d0d6e125c77581e90bbe1b140038ee5060a0c2205fc5e7009202fc7598e950a06175418286c51de102fe2f38559009226fc28c8e91043a07641828445024a0a8405f826a817b016c01a80bd0f42032476b8ec501b615846dd40db886e1c4430588dd1db1032601a80c9058a0ee40e781ae8193016c05e87a1006a03246e08eed0e6a3b2a064c7a101b60dec06440db848e3b3a064c757048e36e205ec035017a055407d40bd80b600d405e8e25179a37047768ed71d5e130c35b86530cae3bac150850103d102f602d8049000e179c748821d017a38846dd8c5d1792054403e8064817b016c01a80bd0bc60dd205ec21d0092001c0ec88b9060a1b142f182b9137e1c342d7849503ce032405e8e1a81931c3445c8347043a17fc37184ad061e14942178eb5152a0a9424840bd8d6e389a02dc847070a00d402d80bd0192036c25b87f10995036e1628271091a047438140c9819222da05ec035032600d406480bd0f4203f4265834b0bb2036a07ec0fd017a00d402d80c909960cac176834b0bb20c846f340fd817a00d406485e309960d2c2ec8dab01b71bec6f940bd8996176401a805b070a032446780db017a373c38183eb1e8d02f601a805b070a032446780db116e0b1418d80e304e213c4206832702b602f41c6886c81b7032401a805b119e036c25b8703116d036e2ec83a10fe20e12064c03503261764064838500b6036c25b84c7091a146407e856d205d03f626386dd1fb1036e1c283790193176406d80c900b6004407e85490bbe0f2c0c08127060a140c45540fd81b60e1408c84c71cb610c47fd40db806a064c1c2803500b60ea41d580db0bb23d4c0e48fd881b7016c00883ab020a0ea41c28035119e1e8406d8f830a823da206dc5e501b612dc244848d0a32186c0a890ad060a09bc11f83b101fa40bc21c88930ce222421d8d0330dba41921d5c5d90752179c7a943a9870a016c44a83a8839320940e4856c8753176443683850d160e862f38f4e8393146424686df03910e1e00887e08643087436e81d90a320c14245826f0d0e18cc2ee8320870b036402d4223802240120aac2c507720554138879f0c8e088a1bdc2a10aa90de639887f11fa904663f885d30bbe3fc2031c06302310d3e69080f71a190a6e2cb817483f3064c01a405b806a064c40c88bf0fbe03ec0fc886d116e016c46a40fb806a07ec1dc82c5069e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c2d5851903b230c462788a918a900f601e803f0ba2002c02c82ab125e0d0c85081a7036e06e40e9821b13fa018c2ee902880c7104440883fd06c610ac47040598bba40ac6cf8b87170a417c2088811092e1a3c1fe83c30a360b3423e403f8bba17bc2e8800b0822204415883fd0a32148c28d842b0ac600fc10d868f03b2069c6958daf060a098409284970be100fe2e88d9b16fa2dfc707849705521a5405d85c510ae12ec1e1830d060e09dc0db83e708ad00f600885d102da004401e803f0556069c10d85dd207900fe00885dd208100f600885dd203640f41fe868f010500a600b801f0ba22272011c2bd095d005e00f8029002e32040058c9d007a008c623815b0c5e0c542238c370ac642846224023996a00fc31784970cfa0c540ec847d043612dc86d886918ae30cc0118c50807f19f418a8011185a32ac223868f189642842b18cac807b002c6208189196a004418a803d20de329201ec31521b609940eb81d9054e0a8c2e88279047a07cc86a84431195005e014801f00c6005c7cc8011001600f46b18d67021e358201ecfb100223e8c24b83771f39005e01e80170016175401f8da51b16086c34785ab00ce20440ec8d2f1a6e15cc661403f80160c5406d8148802f004401f8059092e005c10d905480b34074822881104361a3c2d580670a3207647018e631152345a01fc011015205ba00bc1d90346069c0ea8261016202cc00b803f078500f6005803d202a0c5402c90a1201202b4809406380c63e640058d651f621744008815f0436076413d849713a211f425b86750c520f6a031c06301ea1744008815502de058c823835d2089058e24b847d096e201482d82ab1006058c0d3416f862a01640ec90a10436410a0aac011015240ec317849713a211f425b88051c1a05540ec90b302c7086c693415586260c3425b88050afe0fe42b1828108560f741e184190a6a1cbc27d816310ba177c69240a980220c5405480590d2a07641ee821b0502380207ac00b01ea052418a8da506ba369a0a4c1d92142086c6d140f5801617546cc80db8016062418a80f50d2a07641ee821b050234b2031c06301b617440a485df202d052618a90a12025036e80a80ad80160c5486d869504ca075c0ec82a104e6079410d819b02aa138428b80e905fe27e2031d009001600f480a805993a2125c23e857f02fa0c5486d80a90a3a09940eb86bd054e0a8c1f383e904f2079c22b403d9b060c540ec821b1afd00a663b801f037a05247b5800b0052125c7b183771ef100a66ae810f1aa1007e0148ba10052007c031803d0bc62fcc0058059015a16ac2a08e60815b2edc5e183130e1204ac233859d04ca42cc846811303da079c10b827702f216140b286f5131e0eda02cc947096e305c34785410fe22eec4598bac807b2f9c014c01f0052178c65081bb196100a600f806300b200a42f1803c8053178c1f0800b00520f3c25b89471cc20c4c384859d0b56099c0cf848d0c5614640b74059803e018c1f080ad00b100a620883cf096e00a2056c3e105b9007e031801f015a036c5cd8b9d17521e9c5d240db97ce2fcc06d8c0b082230741968bc281b7036c1c988110a32307418a869521422efc19c8c2281b7304418a867d21b61a540ec8bad0542036c5dd40ad803e02b46508393196102b60bd801f00c602b401ec3e1079e12dc01e8f9c815b0f841e784b7007a02b40549026815b002c0c480ad1b1505ee00f806307c201661e784b71ec600f62088029902200a41e1401f8292007c5f985d10bbe30843d38c1e803f0524031801f190200f42e885df196e16ac62a403d8ba2177c65c8cb70cfa1a3c6188053189d007e00580630292007c1f083cf096e08b46b28e47025600f4263848d0912146484681150632053c02c8de282bf177c7d9403d8256107c2c384b707c211e424684890a32123c846817b078602bc18c8417083203bc27c8aff0991007e1f0800b02be0c4c23387090b3a16ac1328267033e007c315801d007a34b20afc3e1079e12dc116815f015239b20afc00b031202b469b41498ba2177c7b840638292304c0a480630bc6002c5da84970ba211f42ee8c0d0f1a015a0a4c0630292057a0b6c4112031057e2ee86a28293002c031816d038e05240af83e1187635842e88411079e073c1e1414987c2072424b85d10292107c4e883c307f61774651414987c2125c23e84b9073219b420f89d1078605f41fd841903b6072c189859d0256052408941db8bba2d220e4c3e10ba2107c1e781cf08fe0f0c1fd81c8839f11ec1e083ff039317746c341c78016073c2e8829282db3dac0318be700160f842e885e302da125c20f89d107860fec7b1416d8bba355a031c0631f46018c0f4816d038e304a054c315015209920e3cca907c2071c81d80a9862a436c0ec81d7033e007c00e803d815200f41e140ad87c2175407a406380c6002c6b280ad02be27445fa852b17e1057e24b83e1083e27441e183fb1f3902b60e78bf280c7057c0f4800b0392018c24b827904ee02b44e8817d03b607e41bb88691cc107e65e3880b1821076e23e84bd09720f8420f83c307f6116473081fb062641bc5ad90b3040102b603181cf178602b460e4063801607e403181da83f3002c3178bb503f230e462382af186d07e61f0800b0312175407a8d9882bf07a40fc800b02be) (ReplayFast.packedGroup 6 0x123c24684b70022039400887590ec60044019881d180d02ee00f80110bd23d6400980bb052209bc19480050086002400884f701b60adc065808b1076093c0b080331a11036e148801304de0ca4182804311f2036c22787131075036e009829104de0ca447c82a1050a040205dc11d02a1007e009804300120044005801f0a92122c2a887ad0242011c05d83bc808f1524245848d0022014c07088f9008e0d4427f8455081102ee00980430bbe21ec2a4848d01b6028e47c82910c9e18da00fc0bb0152007c7ba88f905220a8428785e90bf2028a00fc009015202ec0098285003e03d447c82a10bd2040606580a281eb3d447b38c7b0822255c7c040ed862e20ea054c0830151036e2ef87b28177187c06d87e4815300cc10640678c3e1eca021c28b1405004e02180130bc205ca021c0130bca010c0098067015202ec2f3822281770044208832d202902a600480111939019e05d80090022002c6448d691f923f34148826f060a04042f38fc08087004c2f280050086004c054806705ca23e414882a104de17842e5832710f62034057c08b03ea028e852883a80cf002405788f9052209bc2f085cb060a0c9c43d880d0c6e143c04580a30c9e07d4246883b0a320b048468066815f02bc07883e1183102be0048cb28153002c6b7895b04be03ec05784b71fde41c40808305123d019e61790ad1899010e2ea800b002603ec2f283f90c3e085425b861f07a210cc1064013800a02a471e80a900ce0024005801101da31cc6a78f4517c604ac2ea8f5f052202bc2f1826f04a63d5c2458411091e010c00983c281db02a40338009001603b407a83e1020603c46ac86c90bc63542078c0f1079d040e63c85e30a8231d207acbe90bc615045f240f1896e02ba076cf4f0a82178c7a340a9815203b40418e6881db02a42ea8e54815302a40088033201d02a600580db015203b41f080f10066364a078c009079e020c25b80af196503b60418c18815302a406dc5d5119103060058d6e815f04ac244848d091e146405983012119019e03387e511f20a44150826f034a0e0419f81b306b6055a033c011033a019c0578e4f0baa036c72f40af80ce02ec00890150022002c0ce80c1015e036c6c040af8632097c0c481d903ae085c10c81e501da04ac84681ed02261464294848d091612dc247881d015e02cc0b280f104fe1bda076c0090022327c47c89131075030600880db181102ee2ea815080cf019c05d85d50066067406d8e7281773954033c0670176030206dc8f9052209bc1c0833f074e0e941ad81cd02ad030600580830d2102ee2ea8009001600cc04180c120b20c6405d8373096e123429b851921610306019800901061ad483183190db2084405d841f06e610ac25b848d0a320d348468c3481770c645d3810108c60bdc607406780ce02a2056c209067d02a60198ff9010723e414882a104de069418281b30fee075a033c00b1ade019c004808304e609bc13682a10702069419f81b306b6066a041c08317f215940198c8f02564244247849b093a189c24584890a3212dc8468115079e0f4418c858d07c61914800408385921192033c009001600cc033827304de09b418282a103ae18440d240678c3e37a40338bfd03e2324a00fc2c3003d01ee02c801102820852033cd730baa368202cc48b06a60322027c0111101011e41f848c807f02941e8401f865209c200dc005002d00662ea9058802f006400b8bf8803300fc00d8019002e3d2c2f185df00b1006e00c801f002e002c00d80111a9a3d44103827d0176098c4978dcf05423d4c1dd80ed0e39006e03d801b0bba011c063829f00ce01847f8401b80f6006c2ee80468037002c008801b053e0d140228ff31fbe0814301875b07760a8415484b701da03a4251401b8bba01ea00cc03f0106007c00b85e30016013c00d8f471a9a3d447a28c7119d209f43018731017600646e7401b80160674054801b04fa0dbc30180bb04ca0c1407a80ad0182036a07ace6118a636ac7278cd100321cc200dcd6b187a35a400d8cbe815b09f405640db917a33d4646888707923f3a056c57d09320aca054cc9519fa3f5c00d8fc8809f002c0548f471a9a3d4413e80bb04c624bc6e782a11ea611941038f49009e02b471d40a98152002c06d810301ea35ba081cfd71f9215047fc40db81b603d46b58c3d1ada0d8469840f586de395206dcc951fae3f8c1b08e588153002c6b780a91fd609f405d8de88153002c0b38feb04fa180c13282a1060a1bc407188d90a1602a2058c4e10a6d020e041803e815b059c1318265125e0a841828f530de2038c46c84d501530e9408340838106005c7a54083803e005c03dc20d0f4e3fba031c437110d016602c8c9919260c5433e868f214230a46248665192d007e00f80171e963f9c64781ef1041016602c8ff710c23ff202cc3150616076410d8ff0808b24dc20a873b042201ec022401f803e00fe00b8f8e807b086c84c885103b207b40f385db03720c4411d401f8bba005c7a585eb0c3e002c0c48d6f1fde176c585831521b6076435e8265054e0a8c10982790475005e00f80170ba2177460a401f802e07fc00f8017180a2e840088c13183a00a60878c0a802f00a408180168053005c01485d10bba3ea2014c0170052178c01e800b0ba2045c2ee88cd188632dc4e8821b00ce)) (q (ReplayFast.packedGroup 6 0x18dc253887b02b20e6c0f1822b0352050c0f9809d01ce136c0744031834600c40cc80a481cf07a401f81a1098e08e2052c1a3028e07040ee84b0809f16d42e1804e8063051c0d185e10382066c14a87b2802f00c42f080168063051c16b81a2802f179407c80170346002405280e71fd2028c0188cf6814b051c11580f9014a084c0d180050012201c08c86fd025a11840af80fb0472054c0b9412d828e08ac0d1800500120684476823901be1eac4fa815d00a903ee0a3822b0346201c00b80050012179c0af81e71f8903e600b80fa81cf33e47ef8ff70cde3fc2052c017034600ee0028bf8802f00ec00b81a2807717940a381a3000a002401d822b035a06c40cb819501f2078c1c0833d00aa0d7c23082068077051c0d180050012201c2f3809901ce00ec10a810508460294051812d00fa17443e28411203d04b609681c88077084c0d180050bce06dc4f384b70076046210bc1b70b860332073c213028e068c0028009041e179c0738118842b183410a82d9111d08568018c9b07da402a073c9d1092e11f425b821501ce085c13a852b0c99085e1f084e905b201fc175902e81cf07241f084e905d6039a0e4cd0b1a0e0724681421587b6279c20184528427083c6b78683041f002c0d141f38b3619cc32a4143884602641248142834701b40a340f9900e08ac0ae81a301f1058e0f98c6a828f17840a3818902c63c940088f1b1e52179c2a08f1e841b31ac8468d448413129431c8509091107de0ca81f7041e022a103c50f0f6508162e882018bbe3c9a04bc09701fd023e003808e82f705ec43b41ff8cfa040a085c39d021507ee00987a083f31a3c081417d80263c7a046c17d011907d600580ab004905960b2843a82c73c4473e81630bce3c7a0b1c00918da104401785e51e5d020e0b1808283e7174463741f180223e620f6c0111e3507a600880ae81bf201c06f41e782e617bc2f986d482eb0a5c34b415d83ee05720a6c8630f2e1f0a098c23f0262122a040c1750b620532039c7171bd10146008807301020f5c1ed847500a1076e1fe84110d65042e1cd838b0215074e081822483a3206c27741cf9cf61c7c635416984ca3e22059c4970165049e2a18169024d018e10e8062824b049414d811e82f705ec78c84371e3905ee21c84351e41031e1c184f50675023668980c71a0a073c0468baf02f60e620e7c035039e05b417741cf828a2292063c035028a073c06340cd8b46256406641cf832610a414881cb110a18dc46385750109072e2df86a507b107262dc8c2a828b05140bc8034836f0dc445d84530b661e0c2d14145828a17742ef81b6828b34142ee8144838f064c0dc41458bbe344c0468d0d038e34040a28cfa838f0d241e684331a3506e647c80cf057e1a22096cbaf19ee344c0968cc8836f00441a78d1283470704474819a833f125c274417d833e3394177803502fa093447c419f80261aaa0bec25f02ca05f4672810319d505f601a816f11f20a4430082bf04de18dc31c833f0d3605620bdc3e119ed05e60088d0502f233dc2e88d191a36177c0dd8d0c82f300145d7416f91f20a4450182c7057e011c067868882db0b1447c40f187c203c20b2c165002234120b5c009006905960b28035000a178c00880a519ee0d241e6416599ca004c2db40eb802637043178eae8107038c075894b05f6020a0b1c8d107c90586178883082bf190c41987f882b701247404155804a39e20a8c0130fdd05260098e908283004c771412184be040a08ec0131d4a1ff47e641178bb23c4a08ac18900da2402081c1030f4a132a081c01302063a7a089c049017d040e009885a8203004c75d40fd8bb203d6009839481cb13c413880eb0de205ac19f40db89961ea40e84097820e0c0c26a8658803f004c33f401b9f463e645f9812d1bb5004e0048012802f001435340138026179c00f40138012007c2f0801300163644009800b0ba235ba009c0130bc2036c2f740138012006c0098097002d036e00480da81c3383418a8dd081b7036c009801b012e178400b40db8012036c00d40a3814632ba06dc01f0bca004408c80db01ee0ab206dc5d1191e16e47f740af8ebe3f1200dc00900363f1400f80578bc21d7a00dc0570026134400d40578026015c2f0801a80af02bc06d84970ba2015c65740db815e004c00d8c8f01b63fc40a285e51fed036e2dc841512ae17947fe40af815e40d465780bb01871044060c957209102ee2a08ff0815f028c2e880a9882a255c7f440a38ba2323a041c2ff0335015e208805708f9007e00d80138026177400985e5003d00f647987ca802700f400982910bc223e413782a1064e0c740238255015d011e148826f11f2143c0ac85f70b76153a01ec013006717843d940138026177c00fc0a911ad006611a816708d60f5a009c0191ec600640058d55003e004c00c84431ef1004e00c80131ed5007e00c8f550fca3d1c14880131e9214ac1378305003e0dda00cc0830031007e247861d0cf100660048019204617547e88019803e00cc2ea8019021e32ca019c01f018200cc0028fff192a2c6c58f818917fe16e401e8ff8806712641bb8fee803f03f4009c009002600cc00f82990bc20a443d94033866a152c061401f8026010c00480110016007c05d85490bbe1234245855110f61eb40908047077a001405187d50916) (ReplayFast.packedGroup 6 0x2b601081ed00ca000403d80a7057e064c2ee8055075e02b2053c0350042177402a826d09e209c414480f5067e0e7c0d5409f8042064c2ee805500220c6c162810501ca0ba415b828f04e20744417833e80f7004403280070286029a032c02103da02a41fc80c900ca01ec04f81f50189027e05483f901920084136826f0bba015415f833f06be0c6c0c9850f00ed01ee010831b0326002c0dc807680cb00840088065051e0a2c04f406583da00840c9801100ca06e40fa812e80cb015403290c701f2015486380210852032c4d28383107901960108193019202a41fc80650016158403bc5dd00f5019601a85dd004204c42b0855511d203e415f80f50766022c032860504b201dc27f86b881f300d40d688e901e9032601080c9056a1552064c02101520fe4027809514060a3c062c011013d0256010804f006a02ec02c8193011603d4062826f018e01c404a836a818f06042e480c8818b06b4010804f006a03140c98269024e02ec02c80550022431c1d9825900ea113404ec5dd002202742348489047e1812062c0bb032609c40e283f304b20f9403a85c9016902ee02c831b058a0c8c0b3816109e211b2027c02100b21584027405986522692027c5dd004205bc021800b0852064c06586c7033604c402c804f0a7a10843028555021a06b2054c5df0445009e2ec80fa8043009c010801101b200840088fc5004200443f7402780aa00440108f59004e00840f840838016065404140278022177401080a5062a4052010c0a9004202ec01385dd0265030602a8f4a817701547a58027804201b401380050bbe01547b98f6303762f9a013c0a9004201b43de80050bba415460e81bb0bbe409a010c0a9004e0154010802d0026339477c80130bba2392054cfab0bbe02a2058c12b106902a67ce8f8f004e0e5400486c91901009e02a811503a6045402a87f3004e1774054818b1a4102a601381ff108d02762da837c80a71ac41f08764804300840138f108043009c02a806f00a63c7c01085d11df23ca47968f270bba10cc7978711062a04447194053840a009e00983950ade0086054805300260e543fe80210f8e01542d587f2804301bc01384e10a2e097c02a840702ce1bc40c2884b01620b3c0108071018e08cc1d388d880a70274054806f004e031406080f9006e38cc02988b31e3e3cbc18a80ba81f301bc0138c6d080e38ca062c06f004e04b2060c06f004e03046368009046d030618980a900de009c05d8f1f0ba201bc0138200817706ec38f88130729027603780270672146402a8ef7017638c406080551dee002404e839481830c4c0e7800b041902ee02a806f004e3bdc270840711661bc409c8f2e815301bc05480271e5102a60098244813b01bc78985411e3e014c4278e3080df01bc036800900de027405480c100aa177c2ee80bb0f7a031205dc1df1fb502a6060810100aa02a405d80f91e96051e18585e31fdd03e606080a91fa102ee7e980551e9a01bc2f187bd1fed02a60608101013a02a405d40c1828e03e408086e1013a10442e880c0828f03e4080814700de027403685dd000a1ef460e9027037641520a3c09d00aa3d8c20889571ee503e60a385df00de17442f180f8828f177c08ec05511ad0406080805518ed04060808cb50bba028a080c7bd00dd03d6113822f011502760f485dd00aa06f403787bd00224052037c147013a040407a811d00dd050e00887d0823b177c1c3406f802601540088e8b03f201ba07ac101028e22c407a4101825a02742ef8101013a05340b1831503ae07bc7934101801207b41ca809d0bbe1cca04ec101013a07b2080c143013a051c15481010bb2004486d811c8203004404e81008287050c04ec05502a6052c0ac8bd102ba001404e415d82a604dc0acc153029301543f9814882a7054c0098147072a07e426541539e3e052c2a08f1317b6176400283948297051c0a581530a823ca20a9c013036a0e520a5c17d1e3e051c02a83950bb23d1c0fc8fd4828f052c6fd80551ba2178c70687bd028e054c6e28013072a177c41c4153828e03f46e4414d8bc63cba0a5c14b000a381c6f4814703762ef20a5c055029605346e7414b8296053611b8146829736d43fe82d51be5051e0088df4822310cc28186cb19ca08440888230828701540de413780aa04da088c86705d2190c3fc811107dd04de2ec8ef6825b015477c411189b6150c24641058302136c29b40fb80aa00447a281211e1503e63de904e81cf004c78840df80aa1fca06cc0131e35029609b81d8813b01540a48e78813307f42ec85d1020639fa032c18102e1015602a809900ca17642e985e10175026600b801302fd01962f384d080ab036400b8013022100fe2f0801f002d00ce008821680630aec165808a802f00cc018803f002d00c601881470346201c0fb403f8062051c0d18807032e0a5c0a54017802e068c0a380310bc200440028009041e201c2f3819b04920294334833301be0e6c04e815d03c606c402a806502f20c143278099020a05342468519002202bc008803f078e1ee473090ad1bf502760d18147002e00c4052866901be08240cd85e100220014004820f100e179c11581e10352050c073809d10ce1a7417c836c81cf0b8426c8594814b00c40d18005041e005c1048107028e201c2f0819b0bca004400485e70c72))) (q (q (ReplayFast.packedGroup 6 0x394c6b6908d1919009601f80110966009463f80411c890096009803f001a00442598fe51cba010464c401980320d5401f80110bba00b400c830500120d6419d82030336015c0a2805900ba02947cb4019801600b42ee800500120fe401e804904e600940a2804d001a00441398fef00aa0062026c16700990126008802d0bba001400480490406066c02b814500b201746018c9900c63ff202ec2fd009d016600680590021013601f800d0306047c1fb8571009a017202bc00500ae059c04140578022003402b80599f1a1ef47f240579fde01566f4852b1366013e07b803480930024005803d0d8e066c0f281ad00871d44008403d8736042c34c402d801200b402b8009005a10a4065819b00861b1a016c42900160a2c02c808b10fe0b1413487cd0d32020409240258022003401280351fde0bf400c4025804a3e5c6018c9904c60a8401040258022003407b80198f223e32009c7bd0021001e00180e70006004c2e880071e4e004c78f8013003210442414019801a3c940178068800f000c00982048007003400180251cf9000e0068ed30022040c01e80031d4e178c75a831520de3aba001c011020600b402780550c5e017c0018395006a174405f8dbf0092001c00c400380be000c089405f8bbe015601e8ec6809f07ec0088103009e178c02a85ab01d501560088103062641bc1578eee809f00440818313007a41bc765403d8022040c01e8315009e05042ee80be809f00441fc8103007a0c4c0fd8315060a0e5401a81f9009201542ee80110092001c0fc821b0206069c84c82a10556013c2e881ea80ab0034016808f1b85013e0168dbf09ca197a01ec011007a086c76e403d83b2004601f8f4b0022003401e8f4b0fe605540048c770ba23dc42ef8f630bba10440178f78807b00347b54019888e006201ac00d007a00d40128f1a806b1f3c006900900be00d40278411005e01540378f9a80ab015406c404f809e401202fc0131e1600d47cc805580aa04fa01ac05f04be013c80280af0bba01c42088fcd0a560ddc20880351f320cdc03281d908223f347cc806521b6104401a8f99066e01940eb80351f320cdc7e68b03027a019a038c071005e3f32038c10f202901be2ee80ae80d317747974067806a3e2419b816880cb00d47ac405f801a402202bc2bf065209aa023c29104de064c0e380cf10760d6c2f1804680ab071c057404f8bbe02ba01ec0130fb60544752403580ae3f12013c07d07b20f6c1ee842b0e8a1d1c0344017833a005c67487bd02ca3402010c1af036606c41088887072e1d1200fc0e11bb5004600986ce801b004400681e8802b002405140118022007c00a802100da00240068fef0bc6028c7f380871fa10056008800d1fce005400686fd004e007c0368009001a0c2c0514015806a002401e800d0022009c7f38c8f002a09bc1488fea807b0034033401f8022003400f8f1080433fa4008c5d1006a004400688548023003433f8021001a1bf4008800d02e6003401e82e702de1eca01ec5d1001a03f47934021804200f401ac00d0cfd0086036804f0ba2004400680b902e600d44a384b70041013e03785d10022003402a803511ae05cc3d98315000a140c00582e90d4e346405b805e807b17440324035801a4122010c06f006e00343f88d19209e22cc73240118ba2004401085e3001a030c2f74021801a02e2008c5d1007a0084008825f006a0674027403d8042004409085d1006b00342ea8035058a19fc47c904a806b097c0068055006a0262008c5d1002200343904011804e0c6408480550cda0d0401b800d002200f43d9800500160be460a82491b220f84058406580260034793403d804e213c1ca4021801a015403780210dfe01bc006813b03de3ea2010c02100de00f4027c00d00aa02642e880131df500f6037800d00aa048404c85d1006b002c6a4800501e22f62010c021004e0c642ec8463072a064c006800b000a00d41f080f1026a367a01ac00d1829009e006811c80430034251819300aa003438a84a102760e540f280cf10750036006803d006a009c010819303720e542ef804f0a8221b2027c00d007a00d40138021032606e4122403d801a02ac01040358042013c010800d11f201542ef803d10760e241798005006a048400881cd04b20194215807502f5019601085df004e00d409087b91e3d00f601a802103ca00f401a80210242177c0ad80350042048478f80270a82045a027c03502422402006c021001a064c032400d801a0014255400d80e2177c01a8021024201dc1188021009e00341468095056a0a1a03bc5df006a0084090823100f201dc00584aa80f300842ee8055058a0c6c03c84f104e221e417d833f017a041a03cc0210bba015416284f105be09c2038c071001201b2038c02100cb00d40908230806b03042ea814900aa00d477e802700aa052477b81371cfa002463486c90bbe3c7a01ac027006a037c1ca40358042064c02a81b91ee9009e01a80130022015401081211d16067401340358152019400483f903da01940108193006a01ec04f80590176024418f80c700e2089c07a82b5023501c6008807100f2024c1d680b48123008405d80590326004413789d7024e1a040798091044e01d4226825d0139027e03d81ed00ca00d400380010042027c05382bf015a1a0404882270ab9) (ReplayFast.packedGroup 6 0x40e2010c017007a004400687bd030d007e0068c12802f005c00ec1450c1d005e0068005002e00740c982c5038e002406685c3117610ac00f85d503b6408a00fc5df002d007600b85df0022007400b801f092e00242ee847d096e0f6c21587bd204e037465a401d802e007c002801c803f17740058d6500221ef46cc401d8012125c23e8bf3190212dc01340178012005c00885d10f66412402385e30a061bf418a904e802f002c00286a70146009c25b847d092e361400b8d90802b004c0078003000e001400e801502d6183c3538021014500560d7801d0c1e06cc01a80050d4e0f843a28014803b225c0d7801d11f200140058023006a1774008803f001a06c4108814512be0e3c1c884d301fe00940ec8029003e2fcc6b28fa31f6203bc4e884970cea034423e40298022094460e80210be900960088fab0f7a4152011c1b3003a23e40a280050046305c1f0874510a5008e0068011078a199c16c824300d6304a00ec1af0366051400280090baa1ac465987450042014a00cc00b0031004e0038003001e00740068031001600140098c13176a125c011802b096e11f2011c00d006200140098c1300122e8401681b101ea072c01d86a7183a177c0144013802200b401881b101ea084400480390396004c2ea803b196632d447c85671901004e018802d0072072c01981b101ea08bc108825b0012002c002803b0046366434888f900263592011c5d50086177c0118411005e0ac40124043802202e436c810f02e617bc2238050807717740ba87b2804b416482d8e6d11f200947d888ed1c19008e00686bf0bde0a5c0658022807300440bb8193006600b401881b101ea06bc0d987cd0012002c2ea80390bba011482c87bd1f5900e62e880551b221c1424b83dd009211f2019c00d005a00c40d880f50f9a002400580330e1e01143514033801a1c3c008800d006200b40e581b101ea23e40ba8fa30f7a40ea011c69b0c7a008c302401d801a000c0078009006a007481b8ca90ba21b2481a85df203100760078003000e002c002801d006a00cc60d819f176900ce1d190530dca06ec2ef9024804b0d9414e401d802200c40d88211035e06cc01684c50f9a064c01a800900160014019801d008a025c02186a6803b00c40d88211035e06cc0c980090016001435883e10d6600440068025003a07642d686910e1e00e413080b2806700340188035000a0924005803b04961ac41f0803311fd00ee01d80110016002401887cd005a13140228005012e06c410881af0366064c01a804387c21bf42ce8042808b0034101869b0bbe112401183f50c0a1d5404240438ba205cc6c8829d0e0a015201dc00b000a013a018c02d006200ec14b80f5032d00ee018802d00760afc14582e2807700ec2d6403d801a3e8a01dc03105421f4a019c00d0a4e1c3a018c0430f9a00c401d82d1058a0a8401e80450dfa00cc0b940458d36143a01ec03b00860b1415085d50b5a00cc734403b808600ec004800502ce00f2021c03b0542002401680050016010c0a7838b033606fc0d48045009a064c22d804a809b010c002814f0542002c027804d00ab00340d08dfd1a5217742ef84971c1a0ddc6fd404f801a1a9c6098bb50bba177c24b8c1d06ee302a026c0110ba2034c6b28d9121b617746cc404b8d6201cc0698690808b05c42ae85b50141010e01d8009000a00f60cd81a907c900ee016803b019608bc105403b80760da401e82d1040d01060068ca8807b0794021803b06b60e6c016819505a500ee01f8009128600b407a81ac805b070422f8897057610a41ce802d04220cba016c89703820bc40164033a1060042016c19b03ca00960ea80108033003401a870f0112149c274400f8006002c00740178cb60042007c00d00321b546b780110006001c00c803b005a0114019800f002e00d40128239083a0b4405281c1012e0c4c07180e902e6059c25b873119ed0096008800d001e121c25f8909064a241c12b40178066011401d85f30026010401e8011008a00cc01d817707f200246488025002e018c7f84025807617cc72b80090066003c3e6816702be0d5c26981a907be009428c857d1fe500f6006801102ee003c01d83f9064a396c0048c9703de10543a781650f9a014401e8ffa808300440bb800f00760fe472e8ff7001232640f784150e9e005c3e680511ffa00f64a8815e80670114019803b007a00d402d801302ee010201ec03d083a070c5fc403d8076001401e8c010096300a016c003000e0064016804580661bf2016c02d0006001c00c8011034203bc0528305062605cc02281af03661c141ee80490902215c06a851904c2053c0948122809312dc26083d90069011601d80ef0542035c06984c1029e00d42d4875c8083300c01ec5ed002100ce020803d000a00cc01f803b07f20bd42f44033832600ec0468045006a064c01d83f900650116456873080830034008803b1fbe00246468061008a023201ec16d0f6500ee2f7803b008e1eca01dc6fd0bde00240088fe7028e323a012c0f502ce055c1b3835b023d0066001800700320092016c03b0005009601281c70bbe1212012c0110bbe3e2c2ee87bd1fb5006600180070bba003400c8025038e3f747f78e55001a00441fc88490db208440d882c5009e26cc03940258032002c004803f001a12cc1fc8849004a)) (q (ReplayFast.packedGroup 3 0x1c00281910005001e00281030021001600288fb0005001603681890007000c003800f00260054004800b003a00341508017006a01fc0028fa30022003486d90190bc640ea002c011006a0a841cc83a3000a436c37382d11bf6177c0d04005800a3ebc00682d10035005e0068035000a0f846098005006a0f84121801100d6305a005c00b03260062005c01103260a4406780ed04dd00260018007001e004c00a800b002e0024020400b801a005c08c800d0016005c6c6800d0016001400b801f028a01f401b82a10042187c24f824b0c0600f40068193058a194406685c301361de40778dfc8043003400b8021038e) (ReplayFast.packedGroup 1 0x2800100061764647800700110016008800501b6000a003c011000e000c002818f04c206340d240098022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27823 : (runProg 6 (evenMask 217) (s27823,get4 s27823 0) p27823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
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
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [15] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [63] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h98 h116 h117 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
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
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s27823 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5060,(R Z7768 u98 98),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1137,Z6176,Z1137,Z1137⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6846 u98 98),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2776,(R Z7379 u119 119),Z2776,Z2776⟩⟩,⟨⟨Z357,Z5264,Z357,Z357⟩,⟨Z1330,Z6366,Z1330,Z1330⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6986 u52 52) u116 116),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3141,(R Z7497 u119 119),Z3141,Z3141⟩⟩,⟨⟨Z613,Z5671,Z613,Z613⟩,⟨(R u96 Z1457 96),Z6532,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),(R Z7136 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3528,Z7577,Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5978,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1599 96),(R Z6676 u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z7262,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z4752,(R Z7682 u119 119),Z4752,Z4752⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z5097,(R (R (R Z7804 u52 52) u116 116) u119 119),(R u66 Z178 66)⟩,⟨Z1167,Z6231,Z1167,Z1167⟩,⟨(R Z1972 u98 98),Z6877,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u50 Z2957 50),Z7404,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z405,Z5309,Z405,Z405⟩,⟨Z1360,Z6408,Z1360,Z1360⟩,⟨Z2159,(R (R Z7010 u52 52) u116 116),Z2159,Z2159⟩,⟨Z3207,Z7517,Z3207,Z3207⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5742,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1499,(R Z6560 u98 98),Z1499,Z1499⟩,⟨Z2305,(R (R Z7162 u52 52) u116 116),Z2305,Z2305⟩,⟨Z3684,(R Z7608 u119 119),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6044,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1646 96),(R (R Z6725 u52 52) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),(R Z7287 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4792,Z7711,Z4792,Z4792⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5146,Z7825,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1212 32),Z6288,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,(R (R Z6911 u52 52) u116 116),Z2007,Z2007⟩,⟨Z3006,(R Z7430 u119 119),Z3006,Z3006⟩⟩,⟨⟨(R u66 Z503 66),Z5508,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1398,Z6450,Z1398,Z1398⟩,⟨Z2204,Z7048,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7537,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z703,Z5816,Z703,Z703⟩,⟨Z1517,Z6604,Z1517,Z1517⟩,⟨Z2333,(R (R Z7209 u52 52) u116 116),Z2333,Z2333⟩,⟨Z3783,(R Z7639 u119 119),Z3783,Z3783⟩⟩,⟨⟨Z1017,(R Z6086 u119 119),Z1017,Z1017⟩,⟨(R u50 Z1729 50),(R Z6783 u98 98),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2480 112),(R Z7316 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4858,(R Z7733 u98 98),Z4858,Z4858⟩⟩⟩,⟨⟨⟨Z310,Z5221,(R Z7845 u119 119),Z310⟩,⟨Z1255,(R (R Z6326 u52 52) u116 116),Z1255,Z1255⟩,⟨(R u48 Z2045 48),(R Z6955 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3075,(R (R Z7462 u52 52) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z557,Z5564,Z557,Z557⟩,⟨(R u32 Z1419 32),Z6488,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,Z7098,Z2231,Z2231⟩,⟨Z3399,(R (R Z7555 u52 52) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z746,Z5859,Z746,Z746⟩,⟨(R u96 Z1556 96),Z6634,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),Z7240,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3877,Z7658,Z3877,Z3877⟩⟩,⟨⟨(R u117 Z1083 117),(R Z6132 u98 98),(R u117 Z1083 117),(R u117 Z1083 117)⟩,⟨Z1822,(R Z6819 u98 98),Z1822,Z1822⟩,⟨(R u117 (R u113 Z2714 113) 117),Z7351,(R u117 (R u113 Z2714 113) 117),(R u117 (R u113 Z2714 113) 117)⟩,⟨Z4928,(R (R Z7750 u98 98) u119 119),Z4928,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5065,(R (R Z7776 u52 52) u116 116),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1142,Z6190,Z1142,Z1142⟩,⟨(R (R Z1919 u69 69) u97 97),Z6853,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2796,(R (R Z7385 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨Z377,Z5269,Z377,Z377⟩,⟨Z1337,(R (R Z6380 u52 52) u116 116),Z1337,Z1337⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6992 u98 98),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3158,(R Z7502 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z618,Z5704,Z618,Z618⟩,⟨Z1474,(R Z6542 u98 98),Z1474,Z1474⟩,⟨(R u112 Z2274 112),(R Z7141 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3572,Z7587,Z3572,Z3572⟩⟩,⟨⟨Z883,Z5998,Z883,Z883⟩,⟨(R u96 Z1603 96),Z6686,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R Z7268 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z4758,(R Z7688 u98 98),Z4758,Z4758⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5107,(R Z7808 u119 119),(R u66 Z182 66)⟩,⟨Z1185,Z6246,Z1185,Z1185⟩,⟨(R Z1976 u98 98),(R Z6891 u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2962,Z7409,Z2962,Z2962⟩⟩,⟨⟨Z475,Z5417,Z475,Z475⟩,⟨Z1374,Z6416,Z1374,Z1374⟩,⟨Z2169,(R (R Z7016 u52 52) u116 116),Z2169,Z2169⟩,⟨Z3222,(R Z7524 u98 98),Z3222,Z3222⟩⟩,⟨⟨Z671,Z5746,Z671,Z671⟩,⟨Z1504,Z6572,Z1504,Z1504⟩,⟨Z2311,(R (R Z7182 u52 52) u116 116),Z2311,Z2311⟩,⟨Z3719,(R (R (R Z7619 u52 52) u116 116) u119 119),Z3719,Z3719⟩⟩,⟨⟨Z967,Z6058,Z967,Z967⟩,⟨(R u96 Z1650 96),Z6730,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),Z7293,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z4805,(R (R Z7718 u52 52) u116 116),Z4805,Z4805⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5173,(R (R (R Z7833 u52 52) u116 116) u119 119),(R u66 Z284 66)⟩,⟨(R u32 Z1219 32),Z6298,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,(R Z6922 u98 98),Z2018,Z2018⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7439,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z512,Z5524,Z512,Z512⟩,⟨Z1402,Z6458,Z1402,Z1402⟩,⟨Z2212,(R (R Z7062 u52 52) u116 116),Z2212,Z2212⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7541,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z720,Z5830,Z720,Z720⟩,⟨(R u32 Z1522 32),Z6611,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,Z7222,Z2339,Z2339⟩,⟨Z3830,(R Z7645 u98 98),Z3830,Z3830⟩⟩,⟨⟨Z1036,Z6102,Z1036,Z1036⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6799,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2484 112),(R (R Z7326 u52 52) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4882,(R Z7738 u98 98),Z4882,Z4882⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5231,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1281,(R Z6334 u119 119),Z1281,Z1281⟩,⟨(R u112 Z2058 112),Z6959,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3103 u116 116),(R (R Z7476 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5580,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),(R Z6496 u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2237,(R Z7108 u98 98),Z2237,Z2237⟩,⟨Z3437,Z7560,Z3437,Z3437⟩⟩,⟨⟨Z765,Z5870,Z765,Z765⟩,⟨(R u96 Z1560 96),Z6650,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),(R Z7248 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3881,Z7665,Z3881,Z3881⟩⟩,⟨⟨Z1101,Z6142,Z1101,Z1101⟩,⟨Z1833,(R Z6825 u119 119),Z1833,Z1833⟩,⟨(R (R u117 Z2731 117) u119 119),(R (R (R Z7356 u52 52) u98 98) u116 116),(R (R u117 Z2731 117) u119 119),(R (R u117 Z2731 117) u119 119)⟩,⟨Z4971,(R (R (R (R Z7755 u52 52) u98 98) u116 116) u119 119),Z4971,Z4971⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z5069,(R (R Z7784 u52 52) u116 116),Z158⟩,⟨Z1148,Z6206,Z1148,Z1148⟩,⟨Z1931,Z6862,Z1931,Z1931⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7390,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z382,Z5290,Z382,Z382⟩,⟨Z1342,Z6392,Z1342,Z1342⟩,⟨Z2138,(R Z6996 u98 98),Z2138,Z2138⟩,⟨Z3181,(R (R Z7506 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z634,Z5726,Z634,Z634⟩,⟨Z1481,(R Z6550 u98 98),Z1481,Z1481⟩,⟨(R u112 Z2281 112),Z7151,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3615,(R (R (R Z7591 u52 52) u98 98) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R (R Z6008 u52 52) u116 116),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u96 Z1607 96),(R Z6700 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R (R Z7278 u52 52) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4768,(R Z7692 u98 98),Z4768,Z4768⟩⟩⟩,⟨⟨⟨Z186,Z5133,Z7815,Z186⟩,⟨Z1195,Z6260,Z1195,Z1195⟩,⟨Z1988,Z6896,Z1988,Z1988⟩,⟨Z2988,(R Z7413 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5459,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1383,Z6424,Z1383,Z1383⟩,⟨(R Z2186 u98 98),(R (R (R Z7023 u52 52) u116 116) u119 119),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3258 u119 119),(R Z7528 u98 98),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z679,Z5766,Z679,Z679⟩,⟨Z1509,(R (R Z6580 u52 52) u116 116),Z1509,Z1509⟩,⟨Z2315,(R Z7192 u98 98),Z2315,Z2315⟩,⟨Z3758,(R Z7628 u119 119),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6073,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z6743,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R Z7303 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4817,(R (R Z7722 u52 52) u116 116),Z4817,Z4817⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5185,(R (R (R Z7837 u52 52) u116 116) u119 119),(R u66 Z290 66)⟩,⟨(R u96 Z1235 96),Z6306,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2026 u119 119),(R Z6928 u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3044,(R Z7445 u98 98),Z3044,Z3044⟩⟩,⟨⟨Z531,Z5541,Z531,Z531⟩,⟨Z1406,Z6468,Z1406,Z1406⟩,⟨Z2223,(R Z7072 u98 98),Z2223,Z2223⟩,⟨Z3337,Z7545,Z3337,Z3337⟩⟩,⟨⟨Z735,Z5834,Z735,Z735⟩,⟨(R u32 Z1532 32),Z6618,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,Z7230,Z2344,Z2344⟩,⟨Z3861,(R Z7649 u98 98),Z3861,Z3861⟩⟩,⟨⟨Z1042,Z6112,Z1042,Z1042⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6806,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7337 u52 52) u116 116),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z4905,(R (R (R Z7742 u52 52) u98 98) u116 116),Z4905,Z4905⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5247,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z6346,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2067 112),(R Z6972 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3109,Z7482,Z3109,Z3109⟩⟩,⟨⟨Z579,Z5597,Z579,Z579⟩,⟨(R u96 Z1440 96),Z6506,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2241,Z7123,Z2241,Z2241⟩,⟨Z3454,Z7564,Z3454,Z3454⟩⟩,⟨⟨Z773,Z5887,Z773,Z773⟩,⟨(R u32 Z1574 32),(R (R (R Z6660 u52 52) u116 116) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),(R Z7252 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z4734,(R (R Z7673 u52 52) u116 116),Z4734,Z4734⟩⟩,⟨⟨Z1112,Z6150,Z1112,Z1112⟩,⟨(R (R Z1867 u98 98) u116 116),Z6831,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2748,(R Z7360 u98 98),Z2748,Z2748⟩,⟨Z5011,(R (R Z7759 u98 98) u119 119),Z5011,Z5011⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5078,(R (R Z7797 u52 52) u116 116),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1160,(R Z6218 u119 119),Z1160,Z1160⟩,⟨Z1942,(R (R Z6871 u52 52) u116 116),Z1942,Z1942⟩,⟨(R (R Z2888 u116 116) u119 119),Z7399,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z400,Z5303,Z400,Z400⟩,⟨Z1353,Z6400,Z1353,Z1353⟩,⟨Z2146,(R Z7000 u98 98),Z2146,Z2146⟩,⟨Z3193,(R Z7512 u98 98),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5731,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1486,(R (R Z6556 u98 98) u119 119),Z1486,Z1486⟩,⟨Z2295,(R (R Z7158 u52 52) u116 116),Z2295,Z2295⟩,⟨Z3619,Z7597,Z3619,Z3619⟩⟩,⟨⟨(R u66 Z926 66),Z6030,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u32 Z1642 32),Z6714,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),(R (R Z7282 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4775,(R (R Z7699 u52 52) u116 116),Z4775,Z4775⟩⟩⟩,⟨⟨⟨Z261,Z5141,(R (R Z7820 u52 52) u116 116),Z261⟩,⟨(R Z1199 u119 119),(R (R Z6270 u52 52) u116 116),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1996,Z6902,Z1996,Z1996⟩,⟨(R (R Z2996 u114 114) u121 121),Z7422,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u66 Z499 66),Z5493,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1390,(R Z6434 u119 119),Z1390,Z1390⟩,⟨Z2191,Z7030,Z2191,Z2191⟩,⟨Z3264,Z7532,Z3264,Z3264⟩⟩,⟨⟨Z694,Z5791,Z694,Z694⟩,⟨Z1513,Z6594,Z1513,Z1513⟩,⟨Z2326,Z7202,Z2326,Z2326⟩,⟨Z3762,Z7635,Z3762,Z3762⟩⟩,⟨⟨Z997,(R (R Z6078 u52 52) u116 116),Z997,Z997⟩,⟨(R u96 Z1658 96),Z6763,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),Z7312,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4825,Z7726,Z4825,Z4825⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5203,(R (R Z7841 u52 52) u116 116),(R Z297 u69 69)⟩,⟨(R u96 Z1244 96),Z6318,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z6947,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7450 u98 98),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5551,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1410,Z6476,Z1410,Z1410⟩,⟨Z2227,Z7081,Z2227,Z2227⟩,⟨Z3393,Z7551,Z3393,Z3393⟩⟩,⟨⟨Z739,Z5852,Z739,Z739⟩,⟨(R u96 Z1546 96),Z6626,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R Z7234 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3873,(R (R Z7654 u52 52) u116 116),Z3873,Z3873⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6122,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6813,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7343 u98 98),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z4916,(R Z7746 u98 98),Z4916,Z4916⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5260,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1313,Z6354,Z1313,Z1313⟩,⟨Z2083,(R Z6978 u119 119),Z2083,Z2083⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7489,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z591,Z5652,Z591,Z591⟩,⟨(R u96 Z1450 96),Z6524,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R Z7132 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3465,(R (R Z7572 u52 52) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5958,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),(R (R Z6670 u52 52) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R Z7256 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z4744,(R (R Z7677 u52 52) u116 116),Z4744,Z4744⟩⟩,⟨⟨Z1127,Z6164,Z1127,Z1127⟩,⟨Z1871,(R (R (R Z6842 u52 52) u98 98) u116 116),Z1871,Z1871⟩,⟨(R u117 Z2769 117),(R Z7366 u119 119),(R u117 Z2769 117),(R u117 Z2769 117)⟩,⟨Z5056,(R (R Z7763 u98 98) u119 119),Z5056,Z5056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5061,Z7769,(R u66 (R u65 Z63 65) 66)⟩,⟨Z1139,Z6182,Z1139,Z1139⟩,⟨(R u117 Z1900 117),(R Z6847 u98 98),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2780,Z7382,Z2780,Z2780⟩⟩,⟨⟨Z359,Z5265,Z359,Z359⟩,⟨Z1333,Z6370,Z1333,Z1333⟩,⟨Z2110,(R Z6988 u119 119),Z2110,Z2110⟩,⟨Z3147,Z7499,Z3147,Z3147⟩⟩,⟨⟨Z614,Z5679,Z614,Z614⟩,⟨(R u96 Z1458 96),(R Z6533 u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z7137,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3531,(R (R Z7582 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5982,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1600 96),Z6680,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z7264,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z4754,(R Z7683 u119 119),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5100,(R (R Z7805 u52 52) u116 116),(R u66 Z179 66)⟩,⟨Z1175,Z6236,Z1175,Z1175⟩,⟨(R Z1973 u98 98),(R Z6879 u119 119),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2958,(R (R Z7405 u52 52) u116 116),Z2958,Z2958⟩⟩,⟨⟨Z459,Z5362,Z459,Z459⟩,⟨Z1362,(R Z6410 u98 98),Z1362,Z1362⟩,⟨Z2162,Z7011,Z2162,Z2162⟩,⟨Z3208,Z7521,Z3208,Z3208⟩⟩,⟨⟨(R Z668 u69 69),Z5743,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1500,(R Z6564 u98 98),Z1500,Z1500⟩,⟨Z2306,Z7165,Z2306,Z2306⟩,⟨Z3708,Z7609,Z3708,Z3708⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6046,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1647 96),Z6726,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),(R Z7288 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4794,(R (R Z7712 u52 52) u116 116),Z4794,Z4794⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5147,(R Z7828 u119 119),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1215 32),Z6290,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z6912,Z2010,Z2010⟩,⟨Z3009,Z7432,Z3009,Z3009⟩⟩,⟨⟨Z504,Z5514,Z504,Z504⟩,⟨Z1399,Z6452,Z1399,Z1399⟩,⟨Z2205,Z7052,Z2205,Z2205⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7538,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z704,Z5823,Z704,Z704⟩,⟨Z1518,(R (R Z6606 u52 52) u116 116),Z1518,Z1518⟩,⟨Z2334,(R Z7211 u119 119),Z2334,Z2334⟩,⟨Z3827,Z7641,Z3827,Z3827⟩⟩,⟨⟨Z1018,Z6092,Z1018,Z1018⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R Z6787 u52 52) u116 116),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2481 112),Z7319,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4860,(R Z7734 u98 98),Z4860,Z4860⟩⟩⟩,⟨⟨⟨Z320,Z5225,(R Z7850 u119 119),Z320⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6328 u52 52) u116 116),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2047 48),Z6956,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3077 u52 52),Z7473,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5565,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1420 32),Z6490,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,Z7099,Z2232,Z2232⟩,⟨Z3433,(R (R Z7556 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z747,Z5862,Z747,Z747⟩,⟨(R u96 Z1557 96),Z6636,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),Z7241,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3878,(R (R Z7661 u52 52) u116 116),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6134,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1825,Z6820,Z1825,Z1825⟩,⟨(R u117 (R u113 Z2724 113) 117),Z7352,(R u117 (R u113 Z2724 113) 117),(R u117 (R u113 Z2724 113) 117)⟩,⟨Z4932,(R Z7751 u98 98),Z4932,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5066,(R Z7778 u119 119),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1143,(R Z6194 u98 98),Z1143,Z1143⟩,⟨Z1924,(R (R Z6857 u52 52) u116 116),Z1924,Z1924⟩,⟨Z2797,(R (R Z7386 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z378,Z5272,Z378,Z378⟩,⟨Z1338,Z6382,Z1338,Z1338⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6993 u98 98),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3163,Z7503,Z3163,Z3163⟩⟩,⟨⟨Z621,Z5706,Z621,Z621⟩,⟨Z1476,(R (R (R Z6545 u52 52) u98 98) u116 116),Z1476,Z1476⟩,⟨(R u112 Z2275 112),Z7144,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3574,(R Z7588 u98 98),Z3574,Z3574⟩⟩,⟨⟨(R u50 Z896 50),Z6002,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1604 96),Z6688,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),Z7271,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z4760,(R Z7689 u98 98),Z4760,Z4760⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5116,Z7810,(R u66 Z183 66)⟩,⟨Z1186,Z6250,Z1186,Z1186⟩,⟨Z1977,Z6892,Z1977,Z1977⟩,⟨Z2965,Z7410,Z2965,Z2965⟩⟩,⟨⟨Z478,Z5422,Z478,Z478⟩,⟨Z1375,Z6418,Z1375,Z1375⟩,⟨Z2172,(R Z7018 u119 119),Z2172,Z2172⟩,⟨Z3234,(R (R (R Z7525 u52 52) u98 98) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z676,Z5749,Z676,Z676⟩,⟨Z1505,Z6574,Z1505,Z1505⟩,⟨Z2312,Z7183,Z2312,Z2312⟩,⟨Z3733,(R (R Z7620 u52 52) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6062 u98 98),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1651 96),(R Z6738 u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R Z7297 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z4808,(R (R (R Z7719 u52 52) u116 116) u119 119),Z4808,Z4808⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5177,(R (R Z7834 u52 52) u116 116),(R u66 Z285 66)⟩,⟨(R u32 Z1221 32),Z6300,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,Z6925,Z2021,Z2021⟩,⟨Z3031,(R Z7440 u119 119),Z3031,Z3031⟩⟩,⟨⟨Z518,Z5531,Z518,Z518⟩,⟨Z1403,Z6462,Z1403,Z1403⟩,⟨Z2214,Z7063,Z2214,Z2214⟩,⟨Z3331,(R Z7542 u119 119),Z3331,Z3331⟩⟩,⟨⟨Z721,Z5831,Z721,Z721⟩,⟨(R u32 Z1523 32),Z6612,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,Z7226,Z2340,Z2340⟩,⟨Z3831,(R (R (R Z7646 u52 52) u98 98) u116 116),Z3831,Z3831⟩⟩,⟨⟨(R Z1037 u116 116),Z6106,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R Z6800 u52 52) u116 116),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2485 112),(R Z7328 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4900,(R Z7739 u98 98),Z4900,Z4900⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5234,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6338,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),(R Z6961 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3104 u116 116),(R (R Z7477 u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5581,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z6498,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,(R (R Z7112 u52 52) u116 116),Z2238,Z2238⟩,⟨Z3439,(R Z7561 u119 119),Z3439,Z3439⟩⟩,⟨⟨Z767,Z5871,Z767,Z767⟩,⟨(R u96 Z1561 96),Z6652,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),(R Z7249 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3885,(R (R Z7667 u52 52) u116 116),Z3885,Z3885⟩⟩,⟨⟨Z1102,Z6144,Z1102,Z1102⟩,⟨Z1851,Z6827,Z1851,Z1851⟩,⟨Z2734,(R Z7357 u98 98),Z2734,Z2734⟩,⟨Z4978,(R (R (R Z7756 u52 52) u98 98) u116 116),Z4978,Z4978⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z5070,(R (R Z7785 u52 52) u116 116),Z159⟩,⟨Z1149,(R (R Z6212 u52 52) u116 116),Z1149,Z1149⟩,⟨Z1933,(R (R Z6863 u52 52) u116 116),Z1933,Z1933⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7393 u119 119),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z383,Z5291,Z383,Z383⟩,⟨Z1343,Z6396,Z1343,Z1343⟩,⟨Z2141,(R (R Z6997 u98 98) u119 119),Z2141,Z2141⟩,⟨Z3182,(R Z7508 u119 119),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5727,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1483,(R Z6552 u98 98),Z1483,Z1483⟩,⟨(R u112 Z2285 112),(R (R Z7152 u52 52) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3616,(R (R Z7593 u98 98) u119 119),Z3616,Z3616⟩⟩,⟨⟨Z920,(R Z6014 u119 119),Z920,Z920⟩,⟨(R u96 Z1608 96),Z6704,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7279 u52 52) u116 116) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4769,(R (R Z7693 u98 98) u119 119),Z4769,Z4769⟩⟩⟩,⟨⟨⟨Z187,Z5137,Z7817,Z187⟩,⟨(R Z1196 u119 119),Z6262,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1989,(R Z6897 u119 119),Z1989,Z1989⟩,⟨Z2991,(R (R Z7417 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5463,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1385,(R (R Z6426 u52 52) u116 116),Z1385,Z1385⟩,⟨(R Z2187 u98 98),(R (R Z7024 u52 52) u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3260,(R Z7529 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z680,Z5767,Z680,Z680⟩,⟨Z1510,(R Z6586 u119 119),Z1510,Z1510⟩,⟨Z2317,(R (R Z7196 u52 52) u116 116),Z2317,Z2317⟩,⟨Z3759,(R Z7629 u119 119),Z3759,Z3759⟩⟩,⟨⟨Z989,Z6074,Z989,Z989⟩,⟨(R u96 Z1655 96),Z6756,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),Z7304,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4818,(R Z7723 u119 119),Z4818,Z4818⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5186,(R (R (R Z7838 u52 52) u116 116) u119 119),(R u66 Z291 66)⟩,⟨(R u96 Z1236 96),Z6308,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2027 u119 119),(R Z6936 u98 98),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7446 u98 98),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5543,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1407,(R (R Z6470 u52 52) u116 116),Z1407,Z1407⟩,⟨Z2224,(R (R Z7076 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3339,(R (R Z7546 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z736,Z5836,Z736,Z736⟩,⟨(R u32 Z1533 32),Z6620,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,Z7231,Z2345,Z2345⟩,⟨Z3862,(R Z7650 u98 98),Z3862,Z3862⟩⟩,⟨⟨Z1044,Z6114,Z1044,Z1044⟩,⟨Z1796,(R Z6808 u98 98),Z1796,Z1796⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7338,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z4910,(R Z7743 u98 98),Z4910,Z4910⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5253,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1307,Z6348,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z6973,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3115,(R Z7483 u119 119),Z3115,Z3115⟩⟩,⟨⟨Z580,Z5603,Z580,Z580⟩,⟨(R u96 Z1444 96),Z6508,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R Z7129 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3456,Z7566,Z3456,Z3456⟩⟩,⟨⟨Z774,Z5923,Z774,Z774⟩,⟨(R u32 Z1575 32),(R (R Z6662 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),(R (R Z7253 u98 98) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z4735,(R (R (R Z7674 u52 52) u116 116) u119 119),Z4735,Z4735⟩⟩,⟨⟨Z1121,(R Z6154 u119 119),Z1121,Z1121⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z6833 u52 52) u116 116),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2749,(R Z7361 u98 98),Z2749,Z2749⟩,⟨Z5021,(R Z7760 u98 98),Z5021,Z5021⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5083,Z7798,(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1161,Z6224,Z1161,Z1161⟩,⟨Z1943,(R (R Z6872 u52 52) u116 116),Z1943,Z1943⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7401 u98 98),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z401,Z5304,Z401,Z401⟩,⟨Z1354,Z6402,Z1354,Z1354⟩,⟨Z2152,Z7002,Z2152,Z2152⟩,⟨Z3202,Z7514,Z3202,Z3202⟩⟩,⟨⟨Z654,Z5733,Z654,Z654⟩,⟨Z1488,(R Z6557 u98 98),Z1488,Z1488⟩,⟨Z2300,(R (R (R Z7159 u52 52) u116 116) u119 119),Z2300,Z2300⟩,⟨Z3620,(R (R Z7599 u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6036,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z6719,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),(R Z7283 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4776,Z7704,Z4776,Z4776⟩⟩⟩,⟨⟨⟨Z262,Z5143,(R (R Z7822 u52 52) u116 116),Z262⟩,⟨(R Z1200 u119 119),(R (R Z6272 u52 52) u116 116),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1999,Z6906,Z1999,Z1999⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7424 u98 98),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u66 Z500 66),Z5494,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1394,Z6440,Z1394,Z1394⟩,⟨Z2193,(R Z7031 u119 119),Z2193,Z2193⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7533 u52 52) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z695,Z5810,Z695,Z695⟩,⟨Z1514,Z6596,Z1514,Z1514⟩,⟨Z2327,Z7204,Z2327,Z2327⟩,⟨Z3763,Z7636,Z3763,Z3763⟩⟩,⟨⟨(R Z1014 u52 52),(R (R Z6080 u52 52) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1723,Z6771,Z1723,Z1723⟩,⟨(R u112 Z2477 112),Z7313,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4848,(R Z7728 u119 119),Z4848,Z4848⟩⟩⟩,⟨⟨⟨Z300,Z5211,(R (R Z7842 u52 52) u116 116),Z300⟩,⟨(R u96 Z1245 96),Z6320,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),(R Z6949 u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3050 u115 115),(R Z7451 u98 98),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z544,Z5554,Z544,Z544⟩,⟨Z1411,(R Z6478 u119 119),Z1411,Z1411⟩,⟨Z2228,(R (R Z7089 u52 52) u116 116),Z2228,Z2228⟩,⟨Z3394,(R (R Z7552 u52 52) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z740,Z5853,Z740,Z740⟩,⟨(R u96 Z1547 96),Z6627,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),Z7235,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3874,Z7655,Z3874,Z3874⟩⟩,⟨⟨Z1070,Z6124,Z1070,Z1070⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6814 u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R u50 Z2548 50) u52 52),(R (R Z7347 u52 52) u116 116),(R (R u50 Z2548 50) u52 52),(R (R u50 Z2548 50) u52 52)⟩,⟨Z4921,(R Z7747 u98 98),Z4921,Z4921⟩⟩⟩,⟨⟨⟨Z353,Z5261,Z353,Z353⟩,⟨Z1315,Z6356,Z1315,Z1315⟩,⟨Z2084,Z6979,Z2084,Z2084⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7491 u98 98),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z593,Z5658,Z593,Z593⟩,⟨(R u96 Z1451 96),Z6528,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R (R Z7133 u98 98) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3467,Z7573,Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5964,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),(R (R Z6672 u52 52) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),(R (R Z7259 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z4746,(R Z7678 u119 119),Z4746,Z4746⟩⟩,⟨⟨Z1128,Z6166,Z1128,Z1128⟩,⟨Z1873,(R Z6843 u98 98),Z1873,Z1873⟩,⟨(R u117 Z2770 117),(R (R Z7371 u52 52) u116 116),(R u117 Z2770 117),(R u117 Z2770 117)⟩,⟨Z5057,(R (R Z7764 u98 98) u119 119),Z5057,Z5057⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5062,(R (R Z7770 u52 52) u116 116),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1140,Z6186,Z1140,Z1140⟩,⟨(R u117 Z1905 117),(R (R Z6850 u52 52) u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2786 u114 114),(R (R Z7383 u52 52) u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z360,Z5266,Z360,Z360⟩,⟨Z1335,Z6374,Z1335,Z1335⟩,⟨(R (R Z2130 u97 97) u121 121),Z6990,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u117 Z3151 117),Z7500,(R u117 Z3151 117),(R u117 Z3151 117)⟩⟩,⟨⟨Z616,Z5683,Z616,Z616⟩,⟨Z1466,(R Z6534 u98 98),Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R (R Z7139 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3564,(R Z7584 u119 119),Z3564,Z3564⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5986,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1601 96),Z6681,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R Z7266 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z4755,(R Z7684 u119 119),Z4755,Z4755⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5101,(R (R Z7806 u52 52) u116 116),(R u66 Z180 66)⟩,⟨Z1177,Z6242,Z1177,Z1177⟩,⟨Z1974,Z6884,Z1974,Z1974⟩,⟨Z2959,(R Z7407 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z471,Z5368,Z471,Z471⟩,⟨Z1370,(R Z6412 u98 98),Z1370,Z1370⟩,⟨Z2165,(R Z7012 u119 119),Z2165,Z2165⟩,⟨Z3210,(R Z7522 u98 98),Z3210,Z3210⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5744,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1502,(R Z6566 u98 98),Z1502,Z1502⟩,⟨Z2308,Z7166,Z2308,Z2308⟩,⟨Z3710,(R (R Z7612 u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6048,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1648 96),(R Z6727 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R Z7289 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4799,Z7713,Z4799,Z4799⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5160,(R Z7829 u119 119),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1216 32),Z6294,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z6915,Z2014,Z2014⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7434 u98 98),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u66 Z505 66),Z5518,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1400,(R Z6454 u98 98),Z1400,Z1400⟩,⟨Z2207,Z7054,Z2207,Z2207⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7539,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z706,Z5826,Z706,Z706⟩,⟨(R u32 Z1520 32),(R (R Z6608 u52 52) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2336,(R Z7217 u98 98),Z2336,Z2336⟩,⟨Z3828,(R Z7643 u98 98),Z3828,Z3828⟩⟩,⟨⟨Z1021,Z6098,Z1021,Z1021⟩,⟨Z1765,(R Z6789 u119 119),Z1765,Z1765⟩,⟨(R u112 Z2482 112),(R Z7322 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4868,(R (R (R Z7735 u52 52) u98 98) u116 116),Z4868,Z4868⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5227,(R Z7851 u119 119),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6330,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),Z6957,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3078 u52 52),(R (R Z7474 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5569,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1424 32),Z6492,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2235,(R (R Z7101 u52 52) u116 116),Z2235,Z2235⟩,⟨Z3434,(R Z7557 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z749,Z5864,Z749,Z749⟩,⟨(R u96 Z1558 96),(R Z6640 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R (R Z7242 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3879,(R Z7663 u119 119),Z3879,Z3879⟩⟩,⟨⟨Z1095,Z6138,Z1095,Z1095⟩,⟨Z1827,Z6821,Z1827,Z1827⟩,⟨(R u117 (R u113 Z2725 113) 117),(R Z7353 u98 98),(R u117 (R u113 Z2725 113) 117),(R u117 (R u113 Z2725 113) 117)⟩,⟨Z4936,(R Z7753 u98 98),Z4936,Z4936⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z5067,(R (R Z7782 u52 52) u116 116),(R (R u66 Z87 66) u98 98)⟩,⟨Z1145,Z6198,Z1145,Z1145⟩,⟨Z1928,Z6858,Z1928,Z1928⟩,⟨Z2807,(R (R Z7387 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z379,Z5277,Z379,Z379⟩,⟨Z1339,Z6384,Z1339,Z1339⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6994 u98 98),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3179,Z7504,Z3179,Z3179⟩⟩,⟨⟨Z622,Z5707,Z622,Z622⟩,⟨Z1477,(R (R (R Z6546 u52 52) u98 98) u116 116),Z1477,Z1477⟩,⟨(R u112 Z2279 112),(R (R Z7146 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3589,(R Z7589 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u50 Z898 50),(R (R Z6006 u52 52) u116 116),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1605 96),(R Z6696 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R (R Z7272 u52 52) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z4763,(R Z7690 u98 98),Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z184,Z5122,(R Z7812 u119 119),Z184⟩,⟨Z1188,Z6252,Z1188,Z1188⟩,⟨Z1978,Z6894,Z1978,Z1978⟩,⟨Z2984,Z7411,Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5453,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1376,Z6420,Z1376,Z1376⟩,⟨(R Z2183 u98 98),Z7020,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3235,(R Z7526 u98 98),Z3235,Z3235⟩⟩,⟨⟨Z677,Z5752,Z677,Z677⟩,⟨Z1506,Z6576,Z1506,Z1506⟩,⟨Z2313,(R Z7184 u119 119),Z2313,Z2313⟩,⟨Z3735,(R (R Z7621 u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6066,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z6740,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),(R (R Z7301 u52 52) u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z4812,(R (R Z7720 u52 52) u116 116),Z4812,Z4812⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5183,(R (R Z7835 u52 52) u116 116),(R u66 Z286 66)⟩,⟨(R u96 Z1229 96),Z6302,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u119 119),(R (R Z6926 u52 52) u116 116),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3032,Z7442,Z3032,Z3032⟩⟩,⟨⟨Z519,Z5537,Z519,Z519⟩,⟨Z1404,Z6464,Z1404,Z1404⟩,⟨Z2217,(R Z7064 u119 119),Z2217,Z2217⟩,⟨Z3333,Z7543,Z3333,Z3333⟩⟩,⟨⟨Z723,Z5832,Z723,Z723⟩,⟨(R u32 Z1530 32),(R Z6614 u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2342,(R Z7228 u98 98),Z2342,Z2342⟩,⟨Z3859,(R Z7647 u98 98),Z3859,Z3859⟩⟩,⟨⟨(R Z1040 u116 116),Z6108,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6802 u119 119),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2487 112),Z7331,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4903,(R Z7740 u98 98),Z4903,Z4903⟩⟩⟩,⟨⟨⟨Z335,Z5236,Z335,Z335⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z6340,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2064 112),(R (R Z6965 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3105,(R (R Z7478 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z565,Z5583,Z565,Z565⟩,⟨(R u32 Z1431 32),Z6502,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2239,(R Z7118 u98 98),Z2239,Z2239⟩,⟨Z3451,(R Z7562 u119 119),Z3451,Z3451⟩⟩,⟨⟨Z771,Z5872,Z771,Z771⟩,⟨Z1570,(R (R Z6656 u52 52) u116 116),Z1570,Z1570⟩,⟨(R u112 Z2376 112),(R Z7250 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3886,Z7670,Z3886,Z3886⟩⟩,⟨⟨Z1103,(R (R Z6146 u52 52) u116 116),Z1103,Z1103⟩,⟨(R (R Z1865 u98 98) u116 116),Z6828,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u50 Z2745 50),(R (R Z7358 u98 98) u119 119),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z5001,(R (R (R Z7757 u52 52) u98 98) u116 116),Z5001,Z5001⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z5071,(R (R Z7786 u52 52) u116 116),Z160⟩,⟨Z1154,Z6214,Z1154,Z1154⟩,⟨Z1934,(R (R Z6869 u52 52) u116 116),Z1934,Z1934⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7394 u119 119),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z385,Z5293,Z385,Z385⟩,⟨Z1348,Z6397,Z1348,Z1348⟩,⟨Z2144,(R Z6998 u98 98),Z2144,Z2144⟩,⟨Z3184,Z7510,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5728,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1484,(R (R Z6554 u98 98) u119 119),Z1484,Z1484⟩,⟨(R u112 Z2286 112),Z7153,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3617,(R Z7595 u98 98),Z3617,Z3617⟩⟩,⟨⟨(R u66 Z921 66),Z6020,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u32 Z1628 32),Z6710,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),(R (R Z7280 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4773,(R Z7695 u98 98),Z4773,Z4773⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5138,(R (R Z7818 u52 52) u116 116),(R Z192 u67 67)⟩,⟨(R Z1197 u119 119),Z6264,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1990,Z6898,Z1990,Z1990⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7419 u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u66 Z496 66),Z5473,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1388,(R (R Z6428 u52 52) u116 116),Z1388,Z1388⟩,⟨(R Z2188 u98 98),(R (R Z7026 u52 52) u116 116),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3261 u119 119),(R Z7530 u98 98),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z681,Z5785,Z681,Z681⟩,⟨Z1511,(R Z6588 u119 119),Z1511,Z1511⟩,⟨Z2319,(R Z7198 u119 119),Z2319,Z2319⟩,⟨Z3760,(R Z7633 u98 98),Z3760,Z3760⟩⟩,⟨⟨Z992,Z6075,Z992,Z992⟩,⟨(R u96 Z1656 96),(R (R Z6758 u52 52) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R Z7310 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4821,Z7724,Z4821,Z4821⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5189,(R (R (R Z7839 u52 52) u116 116) u119 119),(R u66 Z292 66)⟩,⟨(R u96 Z1238 96),(R Z6310 u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u119 119),Z6941,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7447 u52 52) u98 98) u116 116),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5547,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1408,(R (R Z6472 u52 52) u116 116),Z1408,Z1408⟩,⟨Z2225,(R Z7078 u119 119),Z2225,Z2225⟩,⟨Z3341,Z7547,Z3341,Z3341⟩⟩,⟨⟨Z737,Z5837,Z737,Z737⟩,⟨(R u32 Z1534 32),Z6622,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2346,(R (R Z7232 u52 52) u116 116),Z2346,Z2346⟩,⟨Z3863,(R Z7651 u98 98),Z3863,Z3863⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6118,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6810,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7339 u119 119),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z4911,(R (R Z7744 u98 98) u119 119),Z4911,Z4911⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5257,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1309,Z6350,Z1309,Z1309⟩,⟨(R u112 Z2074 112),Z6974,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3121,(R Z7484 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z588,Z5624,Z588,Z588⟩,⟨(R u96 Z1445 96),(R (R Z6512 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R Z7130 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3460,Z7567,Z3460,Z3460⟩⟩,⟨⟨Z775,Z5942,Z775,Z775⟩,⟨(R u32 Z1576 32),(R (R Z6664 u52 52) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R Z7254 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z4740,(R (R Z7675 u52 52) u116 116),Z4740,Z4740⟩⟩,⟨⟨Z1122,Z6160,Z1122,Z1122⟩,⟨(R Z1869 u116 116),Z6838,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2750,(R (R Z7364 u52 52) u116 116),Z2750,Z2750⟩,⟨Z5028,(R Z7761 u98 98),Z5028,Z5028⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5091,Z7802,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1164,Z6229,Z1164,Z1164⟩,⟨Z1948,(R (R Z6873 u52 52) u116 116),Z1948,Z1948⟩,⟨(R Z2892 u116 116),Z7402,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z403,Z5305,Z403,Z403⟩,⟨Z1355,Z6404,Z1355,Z1355⟩,⟨Z2155,(R (R Z7003 u52 52) u116 116),Z2155,Z2155⟩,⟨Z3203,Z7515,Z3203,Z3203⟩⟩,⟨⟨Z660,Z5738,Z660,Z660⟩,⟨Z1497,(R Z6558 u98 98),Z1497,Z1497⟩,⟨Z2301,(R (R Z7160 u52 52) u116 116),Z2301,Z2301⟩,⟨Z3672,(R Z7601 u119 119),Z3672,Z3672⟩⟩,⟨⟨Z936,Z6040,Z936,Z936⟩,⟨(R u96 Z1644 96),Z6720,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z7284,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4779,(R (R Z7706 u52 52) u116 116),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z263,Z5144,(R Z7823 u119 119),Z263⟩,⟨(R u32 Z1203 32),Z6284,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2001,(R Z6907 u98 98),Z2001,Z2001⟩,⟨(R Z2998 u114 114),(R (R Z7428 u52 52) u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z501,Z5502,Z501,Z501⟩,⟨Z1395,Z6444,Z1395,Z1395⟩,⟨Z2200,(R Z7032 u119 119),Z2200,Z2200⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7535 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z697,Z5813,Z697,Z697⟩,⟨Z1515,Z6598,Z1515,Z1515⟩,⟨Z2328,Z7206,Z2328,Z2328⟩,⟨Z3764,(R (R Z7637 u52 52) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R Z1015 u52 52),Z6082,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u50 Z1724 50),(R (R Z6773 u52 52) u116 116),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2478 112),(R (R Z7314 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4849,(R Z7729 u119 119),Z4849,Z4849⟩⟩⟩,⟨⟨⟨Z308,Z5213,(R Z7843 u119 119),Z308⟩,⟨(R u96 Z1247 96),Z6322,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z6952,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7452 u98 98),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z545,Z5561,Z545,Z545⟩,⟨Z1412,Z6484,Z1412,Z1412⟩,⟨Z2229,Z7094,Z2229,Z2229⟩,⟨Z3395,(R (R (R Z7553 u52 52) u116 116) u119 119),Z3395,Z3395⟩⟩,⟨⟨Z743,Z5855,Z743,Z743⟩,⟨(R u96 Z1548 96),Z6628,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),Z7237,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3875,(R Z7656 u119 119),Z3875,Z3875⟩⟩,⟨⟨(R u117 Z1072 117),Z6126,(R u117 Z1072 117),(R u117 Z1072 117)⟩,⟨Z1818,Z6817,Z1818,Z1818⟩,⟨(R u117 (R u113 Z2712 113) 117),Z7348,(R u117 (R u113 Z2712 113) 117),(R u117 (R u113 Z2712 113) 117)⟩,⟨Z4923,(R (R (R Z7748 u52 52) u98 98) u116 116),Z4923,Z4923⟩⟩⟩,⟨⟨⟨Z354,Z5262,Z354,Z354⟩,⟨Z1317,Z6358,Z1317,Z1317⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6980,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u117 Z3133 117),(R (R Z7495 u52 52) u116 116),(R u117 Z3133 117),(R u117 Z3133 117)⟩⟩,⟨⟨Z600,Z5662,Z600,Z600⟩,⟨(R u96 Z1452 96),Z6530,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R Z7134 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3510,(R Z7574 u119 119),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5970,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),(R Z6673 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z7260,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z4750,Z7680,Z4750,Z4750⟩⟩,⟨⟨Z1131,Z6168,Z1131,Z1131⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6844 u98 98) u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2774,(R (R Z7377 u52 52) u116 116),Z2774,Z2774⟩,⟨Z5058,(R (R Z7765 u98 98) u119 119),Z5058,Z5058⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5064,Z7771,(R u66 (R u65 Z66 65) 66)⟩,⟨Z1141,Z6188,Z1141,Z1141⟩,⟨(R u117 Z1911 117),(R Z6852 u119 119),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2795,(R (R (R Z7384 u52 52) u116 116) u119 119),Z2795,Z2795⟩⟩,⟨⟨Z366,Z5267,Z366,Z366⟩,⟨Z1336,(R (R Z6378 u52 52) u116 116),Z1336,Z1336⟩,⟨(R (R Z2131 u73 73) u97 97),Z6991,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3154 u121 121),Z7501,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z617,Z5692,Z617,Z617⟩,⟨Z1471,(R Z6538 u98 98),Z1471,Z1471⟩,⟨(R u112 Z2273 112),Z7140,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3566,Z7586,Z3566,Z3566⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5994,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1602 96),Z6683,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),Z7267,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z4757,Z7687,Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5106,(R (R Z7807 u52 52) u116 116),(R u66 Z181 66)⟩,⟨Z1180,Z6244,Z1180,Z1180⟩,⟨(R Z1975 u98 98),Z6889,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u50 Z2960 50),Z7408,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z472,Z5414,Z472,Z472⟩,⟨Z1371,Z6414,Z1371,Z1371⟩,⟨Z2168,Z7014,Z2168,Z2168⟩,⟨Z3211,(R Z7523 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5745,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1503,Z6570,Z1503,Z1503⟩,⟨Z2310,(R Z7169 u119 119),Z2310,Z2310⟩,⟨Z3716,(R (R Z7618 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6054,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1649 96),Z6728,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),Z7292,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z4802,(R Z7714 u119 119),Z4802,Z4802⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5164,Z7832,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1218 32),Z6296,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z6916,Z2016,Z2016⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7438 u52 52) u116 116),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z508 u73 73),Z5520,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1401,(R Z6456 u98 98),Z1401,Z1401⟩,⟨Z2209,(R Z7058 u98 98),Z2209,Z2209⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7540 u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z719,Z5827,Z719,Z719⟩,⟨(R u32 Z1521 32),Z6610,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,Z7219,Z2338,Z2338⟩,⟨Z3829,(R Z7644 u98 98),Z3829,Z3829⟩⟩,⟨⟨Z1023,Z6100,Z1023,Z1023⟩,⟨Z1770,Z6792,Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z7324,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4878,(R Z7736 u98 98),Z4878,Z4878⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5230,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6332,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),Z6958,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3101,(R (R (R Z7475 u52 52) u116 116) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R Z561 u73 73),Z5576,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1425 32),(R Z6494 u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,(R Z7103 u119 119),Z2236,Z2236⟩,⟨Z3436,Z7559,Z3436,Z3436⟩⟩,⟨⟨Z761,Z5865,Z761,Z761⟩,⟨(R u96 Z1559 96),Z6648,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),Z7247,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3880,Z7664,Z3880,Z3880⟩⟩,⟨⟨Z1098,Z6140,Z1098,Z1098⟩,⟨Z1831,(R (R Z6823 u52 52) u116 116),Z1831,Z1831⟩,⟨(R u117 (R u113 Z2726 113) 117),(R Z7354 u98 98),(R u117 (R u113 Z2726 113) 117),(R u117 (R u113 Z2726 113) 117)⟩,⟨Z4955,(R (R (R Z7754 u52 52) u98 98) u116 116),Z4955,Z4955⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z5068,(R (R (R Z7783 u52 52) u116 116) u119 119),Z141⟩,⟨Z1147,Z6202,Z1147,Z1147⟩,⟨Z1930,Z6860,Z1930,Z1930⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7388 u119 119),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z380,Z5287,Z380,Z380⟩,⟨Z1340,(R Z6386 u119 119),Z1340,Z1340⟩,⟨Z2136,(R (R (R Z6995 u52 52) u98 98) u116 116),Z2136,Z2136⟩,⟨Z3180,Z7505,Z3180,Z3180⟩⟩,⟨⟨Z628,Z5720,Z628,Z628⟩,⟨Z1480,(R (R (R Z6548 u52 52) u98 98) u116 116),Z1480,Z1480⟩,⟨(R u112 Z2280 112),Z7150,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3614,(R Z7590 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u50 Z901 50),(R (R Z6007 u52 52) u116 116),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1606 96),(R Z6698 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z7273,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z4767,(R (R (R Z7691 u52 52) u98 98) u116 116),Z4767,Z4767⟩⟩⟩,⟨⟨⟨Z185,Z5127,(R Z7813 u119 119),Z185⟩,⟨Z1191,(R Z6254 u98 98),Z1191,Z1191⟩,⟨Z1987,(R (R Z6895 u52 52) u116 116),Z1987,Z1987⟩,⟨Z2985,Z7412,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5455,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1380,Z6422,Z1380,Z1380⟩,⟨(R Z2184 u98 98),(R (R Z7022 u52 52) u116 116),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3236,(R (R Z7527 u98 98) u119 119),Z3236,Z3236⟩⟩,⟨⟨Z678,Z5764,Z678,Z678⟩,⟨Z1508,(R (R Z6578 u52 52) u116 116),Z1508,Z1508⟩,⟨Z2314,Z7187,Z2314,Z2314⟩,⟨Z3741,(R (R Z7622 u52 52) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6070,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1653 96),(R (R Z6742 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),Z7302,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4816,(R (R Z7721 u52 52) u116 116),Z4816,Z4816⟩⟩⟩,⟨⟨⟨Z289,Z5184,(R (R Z7836 u52 52) u116 116),Z289⟩,⟨(R u96 Z1232 96),Z6304,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,Z6927,Z2025,Z2025⟩,⟨Z3035,(R Z7444 u98 98),Z3035,Z3035⟩⟩,⟨⟨Z522,Z5540,Z522,Z522⟩,⟨Z1405,Z6466,Z1405,Z1405⟩,⟨Z2219,Z7070,Z2219,Z2219⟩,⟨Z3335,Z7544,Z3335,Z3335⟩⟩,⟨⟨Z724,Z5833,Z724,Z724⟩,⟨(R u32 Z1531 32),(R Z6616 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,Z7229,Z2343,Z2343⟩,⟨Z3860,(R (R Z7648 u98 98) u119 119),Z3860,Z3860⟩⟩,⟨⟨(R Z1041 u116 116),Z6110,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6805,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7333 u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z4904,(R Z7741 u98 98),Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z346,Z5242,Z346,Z346⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z6342,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2065 112),Z6966,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3108,(R Z7479 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z567,Z5585,Z567,Z567⟩,⟨(R u32 Z1432 32),Z6504,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2240,(R (R Z7122 u52 52) u116 116),Z2240,Z2240⟩,⟨Z3452,(R Z7563 u119 119),Z3452,Z3452⟩⟩,⟨⟨Z772,Z5883,Z772,Z772⟩,⟨(R u32 Z1573 32),(R (R (R Z6658 u52 52) u116 116) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7251 u52 52) u98 98) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z4733,Z7672,Z4733,Z4733⟩⟩,⟨⟨Z1105,(R (R Z6148 u52 52) u116 116),Z1105,Z1105⟩,⟨(R Z1866 u98 98),(R Z6829 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u50 Z2746 50),(R Z7359 u98 98),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z5007,(R (R (R Z7758 u52 52) u98 98) u116 116),Z5007,Z5007⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z5072,Z7790,Z161⟩,⟨Z1159,Z6216,Z1159,Z1159⟩,⟨Z1937,(R (R (R Z6870 u52 52) u116 116) u119 119),Z1937,Z1937⟩,⟨(R Z2866 u52 52),Z7397,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z389,Z5298,Z389,Z389⟩,⟨Z1351,Z6398,Z1351,Z1351⟩,⟨Z2145,(R Z6999 u98 98),Z2145,Z2145⟩,⟨Z3191,Z7511,Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5730,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1485,(R (R Z6555 u98 98) u119 119),Z1485,Z1485⟩,⟨(R u112 Z2287 112),Z7157,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3618,(R Z7596 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u66 Z923 66),Z6026,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u32 Z1629 32),Z6712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2431 112),(R (R Z7281 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4774,(R Z7696 u98 98),Z4774,Z4774⟩⟩⟩,⟨⟨⟨Z247,Z5139,(R (R (R Z7819 u52 52) u116 116) u119 119),Z247⟩,⟨(R Z1198 u119 119),Z6268,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1993,Z6901,Z1993,Z1993⟩,⟨(R (R Z2994 u114 114) u121 121),Z7421,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z498,Z5480,Z498,Z498⟩,⟨Z1389,Z6430,Z1389,Z1389⟩,⟨Z2189,(R Z7027 u119 119),Z2189,Z2189⟩,⟨(R Z3262 u119 119),Z7531,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z689,Z5788,Z689,Z689⟩,⟨Z1512,Z6592,Z1512,Z1512⟩,⟨Z2320,Z7201,Z2320,Z2320⟩,⟨Z3761,Z7634,Z3761,Z3761⟩⟩,⟨⟨Z995,Z6076,Z995,Z995⟩,⟨(R u96 Z1657 96),(R Z6760 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),Z7311,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4822,Z7725,Z4822,Z4822⟩⟩⟩,⟨⟨⟨Z293,Z5192,(R (R Z7840 u52 52) u116 116),Z293⟩,⟨(R u96 Z1241 96),Z6314,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2029 u119 119),(R Z6942 u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3048 u121 121),(R Z7448 u98 98),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5550,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1409,Z6474,Z1409,Z1409⟩,⟨Z2226,Z7079,Z2226,Z2226⟩,⟨Z3392,(R Z7548 u119 119),Z3392,Z3392⟩⟩,⟨⟨Z738,Z5849,Z738,Z738⟩,⟨(R u32 Z1535 32),Z6624,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2347,Z7233,Z2347,Z2347⟩,⟨Z3864,Z7652,Z3864,Z3864⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6120,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6812 u52 52) u116 116),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7341,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z4912,(R Z7745 u98 98),Z4912,Z4912⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5259,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1310,Z6352,Z1310,Z1310⟩,⟨Z2079,(R (R Z6976 u52 52) u116 116),Z2079,Z2079⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7488,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z590,Z5649,Z590,Z590⟩,⟨(R u96 Z1446 96),Z6514,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7131 u52 52) u98 98) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3462,(R Z7568 u98 98),Z3462,Z3462⟩⟩,⟨⟨Z777,Z5956,Z777,Z777⟩,⟨(R u32 Z1577 32),(R (R Z6668 u52 52) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R Z7255 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z4742,(R (R Z7676 u52 52) u116 116),Z4742,Z4742⟩⟩,⟨⟨Z1126,Z6162,Z1126,Z1126⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z6840 u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2754,Z7365,Z2754,Z2754⟩,⟨Z5053,(R Z7762 u98 98),Z5053,Z5053⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5093,(R (R Z7803 u52 52) u116 116),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1165,Z6230,Z1165,Z1165⟩,⟨(R Z1971 u98 98),(R Z6874 u119 119),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2946,Z7403,Z2946,Z2946⟩⟩,⟨⟨Z404,Z5306,Z404,Z404⟩,⟨Z1359,Z6406,Z1359,Z1359⟩,⟨Z2156,Z7006,Z2156,Z2156⟩,⟨Z3206,(R (R Z7516 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5741,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1498,(R Z6559 u98 98),Z1498,Z1498⟩,⟨Z2304,(R (R Z7161 u52 52) u116 116),Z2304,Z2304⟩,⟨Z3680,(R (R Z7606 u52 52) u116 116),Z3680,Z3680⟩⟩,⟨⟨Z941,Z6042,Z941,Z941⟩,⟨(R u96 Z1645 96),Z6723,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z7285,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4788,Z7710,Z4788,Z4788⟩⟩⟩,⟨⟨⟨Z267,Z5145,Z7824,Z267⟩,⟨(R u32 Z1209 32),Z6286,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z6909,Z2004,Z2004⟩,⟨Z2999,Z7429,Z2999,Z2999⟩⟩,⟨⟨(R u66 Z502 66),Z5505,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1397,Z6446,Z1397,Z1397⟩,⟨Z2203,(R Z7043 u98 98),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7536,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z702,Z5815,Z702,Z702⟩,⟨Z1516,Z6602,Z1516,Z1516⟩,⟨Z2332,Z7207,Z2332,Z2332⟩,⟨Z3776,Z7638,Z3776,Z3776⟩⟩,⟨⟨Z1016,Z6084,Z1016,Z1016⟩,⟨(R u50 Z1726 50),(R Z6775 u119 119),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2479 112),Z7315,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4854,Z7732,Z4854,Z4854⟩⟩⟩,⟨⟨⟨Z309,Z5217,(R Z7844 u119 119),Z309⟩,⟨Z1254,Z6324,Z1254,Z1254⟩,⟨(R u48 Z2044 48),Z6954,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3052,Z7458,Z3052,Z3052⟩⟩,⟨⟨Z548,Z5563,Z548,Z548⟩,⟨(R u32 Z1414 32),Z6486,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,(R Z7097 u98 98),Z2230,Z2230⟩,⟨Z3397,(R (R Z7554 u52 52) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z745,Z5856,Z745,Z745⟩,⟨(R u96 Z1549 96),(R (R Z6632 u52 52) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),(R Z7238 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3876,Z7657,Z3876,Z3876⟩⟩,⟨⟨(R u117 Z1077 117),(R Z6130 u98 98),(R u117 Z1077 117),(R u117 Z1077 117)⟩,⟨Z1819,Z6818,Z1819,Z1819⟩,⟨(R u117 (R u113 Z2713 113) 117),(R Z7349 u119 119),(R u117 (R u113 Z2713 113) 117),(R u117 (R u113 Z2713 113) 117)⟩,⟨Z4926,(R Z7749 u98 98),Z4926,Z4926⟩⟩⟩,⟨⟨⟨Z356,Z5263,Z356,Z356⟩,⟨Z1329,(R Z6362 u98 98),Z1329,Z1329⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6982 u98 98),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u117 Z3140 117),Z7496,(R u117 Z3140 117),(R u117 Z3140 117)⟩⟩,⟨⟨Z612,Z5665,Z612,Z612⟩,⟨(R u96 Z1456 96),Z6531,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R Z7135 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3512,Z7576,Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5972,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1582 32),(R Z6675 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R Z7261 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z4751,Z7681,Z4751,Z4751⟩⟩,⟨⟨Z1134,Z6174,Z1134,Z1134⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6845 u98 98),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2775,Z7378,Z2775,Z2775⟩,⟨Z5059,(R Z7767 u98 98),Z5059,Z5059⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27823 ok27823)
