import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s29652 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 9150296715071022415900) (lf 127556503011396) (lf 122889)) (node (lf 1107989974287311014) (lf 891801246435426318) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901657) (lf 1107996566926999560) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227619420) (lf 882796790993436698) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 117659959279768) (lf 8043618172535514284062) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819325103) (lf 11141390374) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 882783596853755918) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 7453250307880231714852) (lf 3178789) (lf 3178789))) (node (node (lf 12215189671) (lf 9372080995515052818484) (lf 12215189671) (lf 12215189671)) (node (lf 99135754527527676485877768) (lf 141303753916498) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 882783597793673230) (lf 7449960491) (lf 7449960491)) (node (lf 3162451) (lf 107763280150566) (lf 3162451) (lf 3162451))) (node (node (lf 131403519221931) (lf 9150666037728258162766) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092566125297862) (lf 130849265893384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298276040563618513108) (lf 11408850964) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3473789) (lf 127554758180906) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42334217805837) (lf 6862999529118679597084) (lf 1107994367903809606) (lf 42334217805837)) (node (lf 1531963) (lf 10804936724) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 1108016358136594440) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099733975230) (lf 409626) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33537051025421) (lf 7822230227550390878248) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 17247649842) (lf 1564857) (lf 1564857)) (node (lf 1827025) (lf 1044913185855062030) (lf 1827025) (lf 1827025)) (node (lf 3326251) (lf 7305793448880598712356) (lf 3326251) (lf 3326251))) (node (node (lf 128104984289447) (lf 9372080996614564446262) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486246156383649867) (lf 1157562559160598638) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 69826572574767) (lf 127552879132686) (lf 69826572574767) (lf 69826572574767)) (node (lf 3514795) (lf 8781695105466144456742) (lf 3514795) (lf 3514795))) (node (node (lf 3288719405) (lf 9298239996915272777818) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 91262820859912) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 107757643005972) (lf 140204444672183) (lf 140204444672183)) (node (lf 6862900443329807499280) (lf 1107993268392067122) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 96217938927759) (lf 9371783744745506291740) (lf 9003056054142271029322) (lf 96217938927759)) (node (lf 1126004373065261226) (lf 90170758299674) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 137453853434058) (lf 747674507313201164) (lf 137453853434058) (lf 137453853434058)) (node (lf 3449251) (lf 1071965570347876378) (lf 3449251) (lf 3449251))) (node (node (lf 14966579343) (lf 9372080988917983051816) (lf 14966579343) (lf 14966579343)) (node (lf 46734412161093) (lf 909835981346619425) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 9224110705267177717774) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 9002920925262728740900) (lf 3359035) (lf 3359035))) (node (node (lf 102816082665643) (lf 9371927876426256826426) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052440094493409292) (lf 882783596853706760) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1144046262788145326) (lf 5503139860) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3285391) (lf 1071950177184923690) (lf 3285391) (lf 3285391))) (node (node (lf 16174686377) (lf 17247141896) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 1071950177184858120) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 1098989367538040852) (lf 136905775554777) (lf 136905775554777)) (node (lf 7600761203478323494936) (lf 671794) (lf 7600761203478323494936) (lf 7600761203478323494936)))) (node (node (node (lf 936845490254913676) (lf 8043537107742221467678) (lf 1108019656671526994) (lf 936845490254913676)) (node (lf 12685058221) (lf 141303753916442) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 108861046964236) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 16778215450) (lf 3326229) (lf 3326229))) (node (node (lf 160532187643941) (lf 9150512897748741242926) (lf 160532187643941) (lf 160532187643941)) (node (lf 5839069255) (lf 1044946175029739594) (lf 5839069255) (lf 5839069255)) (node (lf 1621361843598065704) (lf 93468018163726) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342661) (lf 7453250308979743342630) (lf 3342661) (lf 3342661))) (node (node (lf 103915460059301) (lf 9372081006510169096264) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197523471) (lf 111055640625160) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 765703198936973332) (lf 2007157) (lf 2007157)) (node (lf 3408249) (lf 108863060230186) (lf 3408249) (lf 3408249))) (node (node (lf 134153036562613) (lf 141303753916424) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003847) (lf 13153894408) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946306040904549089338) (lf 1108016358136594452) (lf 13946306040904549089338) (lf 13946306040904549089338)) (node (lf 9371864807339775852568) (lf 8560181070686570725444) (lf 9371864807339775852568) (lf 9371864807339775852568))))) (node (node (node (node (lf 581647) (lf 6862945485923151052828) (lf 137452107808836) (lf 581647)) (node (lf 8120639541) (lf 141296774299662) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 130849266352136) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025498824769596) (lf 1107976775717404698) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 118759605141657) (lf 9371783745845017919518) (lf 118759605141657) (lf 118759605141657)) (node (lf 17114325175) (lf 1157560355305472038) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 9529622542) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 8781415881189735350308) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241189) (lf 9371864823832450269238) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1157559260223012968) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355992209000575352874) (lf 9002893891570336563214) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3293523) (lf 108862791794726) (lf 3293523) (lf 3293523))) (node (node (lf 96218744414351) (lf 9298140914424935563348) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465229) (lf 747687700647411720) (lf 5436465229) (lf 5436465229)) (node (lf 9298262528114529304756) (lf 1125993373518610452) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3383707) (lf 135251339690026) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112711552868493) (lf 9371756723147742019612) (lf 9076843028238220197958) (lf 112711552868493)) (node (lf 34638576115739) (lf 141300800765972) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626072694859) (lf 6272532573176966791180) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056895) (lf 891820483057057818) (lf 1056895) (lf 1056895))) (node (node (lf 103364831715468) (lf 7822320299542938452008) (lf 103364831715468) (lf 103364831715468)) (node (lf 1548473) (lf 141303619682354) (lf 1548473) (lf 1548473)) (node (lf 1810641) (lf 1107963581577773070) (lf 1810641) (lf 1810641)) (node (lf 3359023) (lf 107763145932836) (lf 3359023) (lf 3359023))) (node (node (lf 1044931881915957412) (lf 8043708259921224646714) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 129207314784459) (lf 765688905285599240) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438094895) (lf 135249460641806) (lf 69826438094895) (lf 69826438094895)) (node (lf 3228003) (lf 134151559610406) (lf 3228003) (lf 3228003))) (node (node (lf 7583703085) (lf 9372081016405773746266) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 91264968343560) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371822294) (lf 1107993268392067092) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 7527082309176361648144) (lf 1044943972181000242) (lf 7527082309176361648144) (lf 7527082309176361648144)))) (node (node (node (lf 113260302041231) (lf 9371864809538799108124) (lf 135253487173706) (lf 113260302041231)) (node (lf 4094124077) (lf 17247387674) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 765688905822715916) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 1044946171204288538) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 8043618180232095678508) (lf 270367) (lf 270367)) (node (lf 178126521434181) (lf 108862456348742) (lf 178126521434181) (lf 178126521434181)) (node (lf 15638241445) (lf 747675608972312590) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 1071946878650302500) (lf 3375425) (lf 3375425))) (node (node (lf 128654538801323) (lf 9372080998813587701818) (lf 128654538801323) (lf 128654538801323)) (node (lf 112713566560397) (lf 9529573384) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323012656) (lf 134148203429908) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3457393) (lf 7305793452179133595690) (lf 3457393) (lf 3457393))) (node (node (lf 168229171806259) (lf 141298384551944) (lf 168229171806259) (lf 168229171806259)) (node (lf 134705007206597) (lf 107756703334408) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854496202495295672) (lf 130849266352148) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 6862900447727854010392) (lf 15570108466) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 46732801187861) (lf 8043564129339985739806) (lf 134156391448686) (lf 46732801187861)) (node (lf 16980091053) (lf 11007172644) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9224281840953506480140) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 747687701452734500) (lf 3490073) (lf 3490073))) (node (node (lf 125906229502117) (lf 9371765743541136310324) (lf 125906229502117) (lf 125906229502117)) (node (lf 117661570236615) (lf 1071967772794011722) (lf 117661570236615) (lf 117661570236615)) (node (lf 136905372803241) (lf 9224137726864941989902) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424585) (lf 8781415882289246978086) (lf 3424585) (lf 3424585))) (node (node (lf 103915460010125) (lf 9372062994310682837068) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 130849265844232) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407239156768820) (lf 91264968343572) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3506553) (lf 8560199070791429079082) (lf 3506553) (lf 3506553))) (node (node (lf 1499191) (lf 141296639623180) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1126007667169984520) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578857147) (lf 90163309215770) (lf 140204578857147) (lf 140204578857147)) (node (lf 6346391615862070296604) (lf 9076689904751377694788) (lf 6346391615862070296604) (lf 6346391615862070296604))))) (node (node (node (node (lf 4899151881) (lf 7822194192156302082076) (lf 8560199086184591867974) (lf 4899151881)) (node (lf 12416639157) (lf 1157555955648282638) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 15570108424) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 909820588183601178) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 8043708244528061857822) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371806279240076607646) (lf 891806195512819754) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778329) (lf 1125977980355641358) (lf 778329) (lf 778329)) (node (lf 3260711) (lf 882795691481907236) (lf 3260711) (lf 3260711))) (node (node (lf 57727112224777) (lf 9371900852629469298742) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 16375881844) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250187) (lf 111060204470286) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 8781559997477323096102) (lf 3391835) (lf 3391835))) (node (node (lf 105015105872015) (lf 9372062998708729348180) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 909817289648668680) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 127550328553492) (lf 69827109511223) (lf 69827109511223)) (node (lf 3539327) (lf 9224443987032766529578) (lf 3539327) (lf 3539327)))) (node (node (node (lf 112161729937549) (lf 7527109337371195686940) (lf 137452242026566) (lf 112161729937549)) (node (lf 67623924949019) (lf 141302814277652) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357895706) (lf 9395404812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105599) (lf 13153894426) (lf 2105599) (lf 2105599))) (node (node (lf 990895282853224588) (lf 8855364989270316662824) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 1157533969039278148) (lf 1515697) (lf 1515697)) (node (lf 2105561) (lf 738668407570071566) (lf 2105561) (lf 2105561)) (node (lf 3227955) (lf 7453376408669798318116) (lf 3227955) (lf 3227955))) (node (node (lf 1400875) (lf 7896161328929044070458) (lf 1400875) (lf 1400875)) (node (lf 128657491853515) (lf 76971316969480) (lf 128657491853515) (lf 128657491853515)) (node (lf 140203907735759) (lf 9224443971639603740686) (lf 140203907735759) (lf 140203907735759)) (node (lf 3178857) (lf 9076870032243798425638) (lf 3178857) (lf 3178857))) (node (node (lf 11879702701) (lf 9372081032898448162936) (lf 11879702701) (lf 11879702701)) (node (lf 185823237144659) (lf 1125991174495322120) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144050111280234678) (lf 13288128532) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 9371783738148436525072) (lf 1126008766681628722) (lf 9371783738148436525072) (lf 9371783738148436525072)))) (node (node (node (lf 9346855575561) (lf 8043744272225569259548) (lf 15570108498) (lf 9346855575561)) (node (lf 8389107765) (lf 10805198874) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 9002776796880513089548) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 1126010965704917018) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 9372026947921477763116) (lf 1319071) (lf 1319071)) (node (lf 125908377215173) (lf 1071965573770756166) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099005867796758692) (lf 9076545759876487626766) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506497) (lf 134151425392676) (lf 3506497) (lf 3506497))) (node (node (lf 26941055131685) (lf 7896161336625625464904) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769924) (lf 1125977980355592200) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1153054011731804368) (lf 765702099425329172) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3178869) (lf 107763548586026) (lf 3178869) (lf 3178869))) (node (node (lf 64324987412517) (lf 141300532297736) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154915848388) (lf 409608) (lf 134154915848388) (lf 134154915848388)) (node (lf 69827377979451) (lf 1071984262045827092) (lf 69827377979451) (lf 69827377979451)) (node (lf 6641602569237720039448) (lf 16375513138) (lf 6641602569237720039448) (lf 6641602569237720039448)))) (node (node (node (lf 1243039680132513813) (lf 6863008537417445982238) (lf 137455329034356) (lf 1243039680132513813)) (node (lf 4228341791) (lf 1107975679092113444) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 134149814779916) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 8560036937906308562980) (lf 3293467) (lf 3293467))) (node (node (lf 1368103) (lf 7822338320538517733428) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1157560357721391178) (lf 1646665) (lf 1646665)) (node (lf 1117024664621449384) (lf 1044913185855258638) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3260747) (lf 909818389160411174) (lf 3260747) (lf 3260747))) (node (node (lf 846771849111306380) (lf 8855401038958056620110) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131405532717255) (lf 91262015455240) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576181) (lf 1098969576328445972) (lf 139104664576181) (lf 139104664576181)) (node (lf 3244411) (lf 9076707904856236048426) (lf 3244411) (lf 3244411))) (node (node (lf 65424633258023) (lf 17248124940) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 1071965570347876360) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134010) (lf 90165456699418) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 6862900449926877265948) (lf 111063828348996) (lf 6862900449926877265948) (lf 6862900449926877265948))))) (node (node (node (node (lf 1155085) (lf 9371720694350722990108) (lf 9224281872839343685702) (lf 1155085)) (node (lf 12416622745) (lf 1157562552718147598) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 16375513096) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457138711704186097745982) (lf 107756703334426) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1286173) (lf 9150566932148176764958) (lf 1286173) (lf 1286173)) (node (lf 499761) (lf 1157562554597195818) (lf 499761) (lf 499761)) (node (lf 729121) (lf 78068681228302) (lf 729121) (lf 729121)) (node (lf 3506473) (lf 11006263332) (lf 3506473) (lf 3506473))) (node (node (lf 89464347826477860678565896) (lf 9298140897932261146678) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044953874766045380) (lf 16778535034) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1957999) (lf 1044913185855520782) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 1071947978161930278) (lf 3408225) (lf 3408225))) (node (node (lf 8781442908838841073806) (lf 9150666042126304673878) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965201) (lf 1071946878649925640) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537923153974) (lf 135247849472020) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 6862891436130552741904) (lf 107757643006002) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 2080514063) (lf 8043618171436002656284) (lf 1071967769371230282) (lf 2080514063)) (node (lf 138001528610987) (lf 141303619682324) (lf 138001528610987) (lf 138001528610987)) (node (lf 122060556427466) (lf 891789696731136012) (lf 122060556427466) (lf 122060556427466)) (node (lf 3187075) (lf 909835981346619418) (lf 3187075) (lf 3187075))) (node (node (lf 52231030431771) (lf 9371927866530652176424) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 1157552660737228868) (lf 2105521) (lf 2105521)) (node (lf 9445732885817342951584) (lf 90169483231246) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424565) (lf 9002902910864219226148) (lf 3424565) (lf 3424565))) (node (node (lf 10994736881380318609451) (lf 9371909862027747311674) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 42336231399437) (lf 738668406630367240) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773255855) (lf 3355656212) (lf 140203773255855) (lf 140203773255855)) (node (lf 3359083) (lf 909820588183666730) (lf 3359083) (lf 3359083))) (node (node (lf 11879686313) (lf 137449759055994) (lf 11879686313) (lf 11879686313)) (node (lf 51132995624981) (lf 909820588183601160) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950812216) (lf 111056177938452) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 5829873772398985314328) (lf 1098989367538040882) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 82209907429036952849072136) (lf 9371927859933582409756) (lf 16778215506) (lf 82209907429036952849072136)) (node (lf 12685107381) (lf 2105370) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 1071933684510507020) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 15570108442) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 9371783754641110941742) (lf 1351717) (lf 1351717)) (node (lf 125358017413317) (lf 1126008767151816774) (lf 125358017413317) (lf 125358017413317)) (node (lf 62129453998121) (lf 7305676343195658960910) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 9076870031144286797860) (lf 3195205) (lf 3195205))) (node (node (lf 11068316686594672508940) (lf 9371909869724328706120) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61028331806795) (lf 93461307097096) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577896691) (lf 11006148628) (lf 16577896691) (lf 16577896691)) (node (lf 3211639) (lf 9224254835848416624682) (lf 3211639) (lf 3211639))) (node (node (lf 134702591025317) (lf 1318920) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 137447141163016) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243499579) (lf 16375513108) (lf 69827243499579) (lf 69827243499579)) (node (lf 8043591147639215128600) (lf 1126030756914511922) (lf 8043591147639215128600) (lf 8043591147639215128600)))) (node (node (node (lf 1499295) (lf 7527109338470707314718) (lf 1499295) (lf 1499295)) (node (lf 4228243487) (lf 1157536166049300518) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 738668406630416398) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 9224119724561060380708) (lf 3473693) (lf 3473693))) (node (node (lf 1324087980348211239) (lf 9371900851529957670964) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120453641) (lf 1318994) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052578913616040) (lf 1107963581577969678) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457357) (lf 1098969576328544294) (lf 3457357) (lf 3457357))) (node (node (lf 61026049810447) (lf 8855419053356566134862) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 108856348983304) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641074869) (lf 882798990016725012) (lf 136905641074869) (lf 136905641074869)) (node (lf 3375485) (lf 1071950177185185834) (lf 3375485) (lf 3375485))) (node (node (lf 135802102669479) (lf 141296773840910) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 1044946171204288520) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 1107975676205760538) (lf 9372076526007534436538) (lf 9372076526007534436538)) (node (lf 7822131141761518780444) (lf 9224281871739832057924) (lf 7822131141761518780444) (lf 7822131141761518780444)))))) (node (node (node (node (node (lf 319497) (lf 9297870667660967264284) (lf 130855037943876) (lf 319497)) (node (lf 3825655833) (lf 1157533965415399438) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 1126010965704917000) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227619388) (lf 909818389160312858) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10330573028833030774804) (lf 8855274911780210950174) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325087) (lf 17248337958) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 909805195020632078) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 765702102109732900) (lf 3195173) (lf 3195173))) (node (node (lf 12215238823) (lf 8043618185729653817398) (lf 12215238823) (lf 12215238823)) (node (lf 99135754527527676485861384) (lf 141304022384722) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8255266891) (lf 8560172033800502018062) (lf 8255266891) (lf 8255266891)) (node (lf 3195219) (lf 9002893904764476096550) (lf 3195219) (lf 3195219))) (node (node (lf 97318524477583) (lf 9372062995410194464846) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 134148203429896) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298276040563618513076) (lf 1071950177184858132) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3506557) (lf 8781695107665167712298) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1207006483456327693) (lf 7527082315773431414812) (lf 1126008766681727046) (lf 1207006483456327693)) (node (lf 33539064422427) (lf 107762944606228) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626341195851) (lf 1126030756914511880) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445881521099197104318) (lf 130849266090010) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 33537050976269) (lf 9371765736944066543656) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564849) (lf 1318962) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 9529671694) (lf 2105567) (lf 2105567)) (node (lf 3391789) (lf 7453367401470543560740) (lf 3391789) (lf 3391789))) (node (node (lf 128105521160359) (lf 7822320309438543102010) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486246157188956235) (lf 1108019659557224564) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129856700463) (lf 8781695092272004923406) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539297) (lf 9076843010646034153510) (lf 3539297) (lf 3539297))) (node (node (lf 3288719377) (lf 9372026973210245202010) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 882796790993436680) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 1044942872669356052) (lf 136905775308983) (lf 136905775308983)) (node (lf 8043492064049366286352) (lf 1126007667169984562) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 113811198713999) (lf 7822320292945868685340) (lf 9224416983027188301898) (lf 113811198713999)) (node (lf 137451571470506) (lf 141298384551962) (lf 137451571470506) (lf 137451571470506)) (node (lf 1810525) (lf 7231871351402665394188) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 1098987168514752538) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 7379508371979579588652) (lf 14966841503) (lf 14966841503)) (node (lf 1459212463857270853) (lf 909835987185123398) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16242262244) (lf 6272640660667535507470) (lf 16242262244) (lf 16242262244)) (node (lf 3506491) (lf 9076707901557701165092) (lf 3506491) (lf 3506491))) (node (node (lf 129205167038635) (lf 9298239979323086733370) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 909805195020582920) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696787118) (lf 127550328356884) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3342703) (lf 1098971775351799850) (lf 3342703) (lf 3342703))) (node (node (lf 32439284441139) (lf 10804740104) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 1098971775351734280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456473) (lf 1107996566926999572) (lf 136905775456473) (lf 136905775456473)) (node (lf 7895909108658213191704) (lf 130849266352178) (lf 7895909108658213191704) (lf 7895909108658213191704)))) (node (node (node (lf 29139004497941) (lf 6862963501421172195358) (lf 130857453863016) (lf 29139004497941)) (node (lf 12685058205) (lf 141304022384666) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 8781541968785162420236) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 1126030756914511898) (lf 3408153) (lf 3408153))) (node (node (lf 160532187676709) (lf 9150666020136072118318) (lf 160532187676709) (lf 160532187676709)) (node (lf 5839118407) (lf 1157552661139882058) (lf 5839118407) (lf 5839118407)) (node (lf 136904835899561) (lf 8781415869095107444750) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 765703201621360678) (lf 3211591) (lf 3211591))) (node (node (lf 95119232770189) (lf 9150666036628746534988) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 5503090696) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867093) (lf 91262820859924) (lf 68727597867093) (lf 68727597867093)) (node (lf 3424633) (lf 9002902914162754109482) (lf 3424633) (lf 3424633))) (node (node (lf 134152768102564) (lf 137449758998536) (lf 134152768102564) (lf 134152768102564)) (node (lf 135804250415303) (lf 1071964470836232200) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140467) (lf 1126030756914511892) (lf 140204713140467) (lf 140204713140467)) (node (lf 9372026936926361485336) (lf 108864805060676) (lf 9372026936926361485336) (lf 9372026936926361485336))))) (node (node (node (node (lf 581671) (lf 8043537106642709839900) (lf 9224444001326417690692) (lf 581671)) (node (lf 3825541145) (lf 1157552657113350158) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 134148203888648) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245757) (lf 93461844148250) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 32437673631771) (lf 7822320294045380313118) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 1125991177113255974) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 1071934784021889038) (lf 17114587343) (lf 17114587343)) (node (lf 3326245) (lf 9002776810074652622884) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241161) (lf 7896134305132256542774) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 1157562558757945448) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 108861181181966) (lf 16846282987) (lf 16846282987)) (node (lf 3342675) (lf 909818389697478694) (lf 3342675) (lf 3342675))) (node (node (lf 131403384971431) (lf 9371927890719907987540) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965263) (lf 765702099425329160) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040562678857908) (lf 108856349179924) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3408255) (lf 137450362978346) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112711552966797) (lf 6863008536317934354460) (lf 130855172161606) (lf 112711552966797)) (node (lf 67624193450011) (lf 10805198868) (lf 67624193450011) (lf 67624193450011)) (node (lf 50033349713947) (lf 639588116256112652) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 909834881834975258) (lf 1056893) (lf 1056893))) (node (node (lf 120957017759884) (lf 9371864816135868874792) (lf 120957017759884) (lf 120957017759884)) (node (lf 1548465) (lf 141303753916466) (lf 1548465) (lf 1548465)) (node (lf 2105565) (lf 1125977980355690510) (lf 2105565) (lf 2105565)) (node (lf 3457327) (lf 8781532974780047196196) (lf 3457327) (lf 3457327))) (node (node (lf 1044936279962468516) (lf 8855364999165921312826) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 129207314800843) (lf 76969169485832) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538449985582) (lf 137448483930126) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3260771) (lf 135251071254566) (lf 3260771) (lf 3260771))) (node (node (lf 3288670225) (lf 9298276037806919712880) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 11140382728) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822262) (lf 909835981346619412) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 7822230214356251344912) (lf 13288128562) (lf 7822230214356251344912) (lf 7822230214356251344912)))) (node (node (node (lf 113261375783055) (lf 8043708243428550230044) (lf 137452510462026) (lf 113261375783055)) (node (lf 4094124061) (lf 107762944606234) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 7231889365801174908940) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 13556596762) (lf 3244301) (lf 3244301))) (node (node (lf 270365) (lf 9371864818334892130348) (lf 270365) (lf 270365)) (node (lf 178126521466949) (lf 1157552660871446598) (lf 178126521466949) (lf 178126521466949)) (node (lf 16443547845) (lf 8560036925811680657422) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 1125990074984054820) (lf 3408193) (lf 3408193))) (node (node (lf 128655344107691) (lf 8855365006862502707272) (lf 128655344107691) (lf 128655344107691)) (node (lf 121509793849485) (lf 1071934784021839880) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225898279995991730552880) (lf 135247849275412) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3482023) (lf 7453367404769078444074) (lf 3482023) (lf 3482023))) (node (node (lf 1482805) (lf 17247387656) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716100) (lf 108856349179912) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2056315) (lf 135247849734164) (lf 2056315) (lf 2056315)) (node (lf 7822131139562495524888) (lf 1071984262045827122) (lf 7822131139562495524888) (lf 7822131139562495524888)))) (node (node (node (lf 1243022086335823893) (lf 6862999530218191224862) (lf 135255903092846) (lf 1243022086335823893)) (node (lf 16980091037) (lf 17248321572) (lf 16980091037) (lf 16980091037)) (node (lf 9298154428528259072156) (lf 9395912716) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522841) (lf 7231871364596804927524) (lf 3522841) (lf 3522841))) (node (node (lf 125355869667493) (lf 7822257255745224917044) (lf 125355869667493) (lf 125355869667493)) (node (lf 13826064583) (lf 1157555959674814538) (lf 13826064583) (lf 13826064583)) (node (lf 132506789159081) (lf 882783596854001678) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539273) (lf 9002776811174164250662) (lf 3539273) (lf 3539273))) (node (node (lf 846773498580123812) (lf 9372081008709192351820) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131405666967751) (lf 134148203380744) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675405039931916340) (lf 1044926379994693652) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3539321) (lf 111062083518506) (lf 3539321) (lf 3539321))) (node (node (lf 65424767508531) (lf 1157516373094875148) (lf 65424767508531) (lf 65424767508531)) (node (lf 14967038151) (lf 909835981346619400) (lf 14967038151) (lf 14967038151)) (node (lf 140204578660539) (lf 882795691481792538) (lf 140204578660539) (lf 140204578660539)) (node (lf 6420178592157042720796) (lf 9224263857341322543172) (lf 6420178592157042720796) (lf 6420178592157042720796))))) (node (node (node (node (lf 22541666230281) (lf 7895981168451274506268) (lf 111063962566726) (lf 22541666230281)) (node (lf 12416639145) (lf 1098966829294845966) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 1071984262045827080) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 1044928579017981978) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1270046982769180699) (lf 8043735266125826129950) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 516153) (lf 93469293559850) (lf 516153) (lf 516153)) (node (lf 778321) (lf 738668406630465550) (lf 778321) (lf 778321)) (node (lf 3326247) (lf 891802890870865956) (lf 3326247) (lf 3326247))) (node (node (lf 57727649128457) (lf 8855401025763917086774) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 17248977012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250155) (lf 9002920913168100835342) (lf 16846250155) (lf 16846250155)) (node (lf 3539291) (lf 9002920926362240368678) (lf 3539291) (lf 3539291))) (node (node (lf 131404458746023) (lf 9372081013107238862932) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448785) (lf 90165456699400) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 409620) (lf 66528440148023) (lf 66528440148023)) (node (lf 5756068777307456864272) (lf 9224480015829785559082) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 112161730035853) (lf 7600896313666168111132) (lf 9224444002425929318470) (lf 112161730035853)) (node (lf 67623924883483) (lf 1318932) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139083) (lf 1098955282677137420) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105597) (lf 1098986069003108378) (lf 2105597) (lf 2105597))) (node (node (lf 1302559) (lf 9150512894450206359592) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 909834887673495620) (lf 1515681) (lf 1515681)) (node (lf 1777825) (lf 7231862345302922264590) (lf 1777825) (lf 1777825)) (node (lf 3277107) (lf 891802891676336164) (lf 3277107) (lf 3277107))) (node (node (lf 32438747504683) (lf 8043735281518988918842) (lf 32438747504683) (lf 32438747504683)) (node (lf 128657491869899) (lf 9395339272) (lf 128657491869899) (lf 128657491869899)) (node (lf 140203907735727) (lf 90162369609748) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211625) (lf 9224443984833743274022) (lf 3211625) (lf 3211625))) (node (node (lf 11879702697) (lf 88520216551438) (lf 11879702697) (lf 11879702697)) (node (lf 185823505580115) (lf 93461844148232) (lf 185823505580115) (lf 185823505580115)) (node (lf 2039929) (lf 1071965570347876372) (lf 2039929) (lf 2039929)) (node (lf 9371864802941729341456) (lf 111056177938482) (lf 9371864802941729341456) (lf 9371864802941729341456)))) (node (node (node (lf 26939175837705) (lf 8855419025868775440412) (lf 15972810834) (lf 26939175837705)) (node (lf 4094009373) (lf 17247649818) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 9076563773175485513740) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 671770) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 7822230230848925761582) (lf 1319069) (lf 1319069)) (node (lf 125908377247941) (lf 1157555959406379078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 9224119712466432475150) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 135250937036836) (lf 3522881) (lf 3522881))) (node (node (lf 33538124898341) (lf 8855392028460266979400) (lf 33538124898341) (lf 33538124898341)) (node (lf 990906280989769868) (lf 1744994312) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153054011731607728) (lf 882795691481792532) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3277173) (lf 8781532978078582079530) (lf 3277173) (lf 3277173))) (node (node (lf 64324987412501) (lf 10805198856) (lf 64324987412501) (lf 64324987412501)) (node (lf 134155184283844) (lf 130849266089992) (lf 134155184283844) (lf 134155184283844)) (node (lf 68727732002907) (lf 1099005860212703252) (lf 68727732002907) (lf 68727732002907)) (node (lf 7822194189957278826520) (lf 16509747250) (lf 7822194189957278826520) (lf 7822194189957278826520)))) (node (node (node (lf 1302681) (lf 8043600158137004769310) (lf 137455463252086) (lf 1302681)) (node (lf 8523341883) (lf 765703204775477286) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 135249326424076) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 91270471270436) (lf 3375389) (lf 3375389))) (node (node (lf 3154452519) (lf 9371864822732938641460) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 1126010968322555978) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992018976014504) (lf 9529868302) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3293515) (lf 1044926379994791974) (lf 3293515) (lf 3293515))) (node (node (lf 846773498580074636) (lf 9150548944137946316878) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813078204559) (lf 93461307146248) (lf 113813078204559) (lf 113813078204559)) (node (lf 134706483601589) (lf 1107976775717404692) (lf 134706483601589) (lf 134706483601589)) (node (lf 3277179) (lf 9224281857446180896810) (lf 3277179) (lf 3277179))) (node (node (lf 11437512784544570728498) (lf 1098966829160628236) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 5973401673) (lf 1098987168514752520) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501002938) (lf 11006148634) (lf 9372081034555501002938) (lf 9372081034555501002938)) (node (lf 7379409283991684235292) (lf 8781560013969997512772) (lf 7379409283991684235292) (lf 7379409283991684235292))))) (node (node (node (node (lf 24740957921293) (lf 6715398554930970476572) (lf 13288226886) (lf 24740957921293)) (node (lf 16711622837) (lf 10804740116) (lf 16711622837) (lf 16711622837)) (node (lf 51133398212635) (lf 16509747208) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711701987074490430) (lf 108856349179930) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15944730714125) (lf 9298140884738121613342) (lf 15944730714125) (lf 15944730714125)) (node (lf 466993) (lf 141300398063666) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 882783596853805070) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244331) (lf 1071946878650040356) (lf 3244331) (lf 3244331))) (node (node (lf 97318121824421) (lf 9150666024534118629430) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 17249026170) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 9530130446) (lf 69826572574827) (lf 69826572574827)) (node (lf 3440993) (lf 1098969576328806438) (lf 3440993) (lf 3440993))) (node (node (lf 8781505959783715651726) (lf 9372026971011221946454) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 1107975676205760520) (lf 14027448525) (lf 14027448525)) (node (lf 1684412239320891446) (lf 137447141163028) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 7822122127965194256400) (lf 1044942872669356082) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 25840603766799) (lf 8855274910680699322396) (lf 1098989367538106442) (lf 25840603766799)) (node (lf 104466222637226) (lf 135250735710228) (lf 104466222637226) (lf 104466222637226)) (node (lf 137453853442267) (lf 9395453964) (lf 137453853442267) (lf 137453853442267)) (node (lf 3252619) (lf 108857154650138) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613844549658) (lf 9150666016837537234984) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105505) (lf 13154656324) (lf 2105505) (lf 2105505)) (node (lf 2900074) (lf 8781388847497343172622) (lf 2900074) (lf 2900074)) (node (lf 3359031) (lf 909817290185850916) (lf 3359031) (lf 3359031))) (node (node (lf 1342130966160048171) (lf 8855419042361449857082) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 12249052440094493458500) (lf 747675606019325960) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1144046262788374734) (lf 107756703137812) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3211631) (lf 93463991697450) (lf 3211631) (lf 3211631))) (node (node (lf 11879686289) (lf 141296639508488) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 93463991631880) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 1044946171204288532) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 6346382606463792283672) (lf 1107996566926999602) (lf 6346382606463792283672) (lf 6346382606463792283672)))) (node (node (node (lf 82209907429036952849055752) (lf 9372026939125384740892) (lf 1099009158747635794) (lf 82209907429036952849055752)) (node (lf 12685107373) (lf 141303216979994) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 7305793435686459179020) (lf 16980353243) (lf 16980353243)) (node (lf 3227925) (lf 15972810778) (lf 3227925) (lf 3227925))) (node (node (lf 29140078370853) (lf 7600959373956556062766) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554284229) (lf 1157562556476244038) (lf 125358554284229) (lf 125358554284229)) (node (lf 66527500509225) (lf 7453250295785603809294) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 9224443983734231646244) (lf 3227973) (lf 3227973))) (node (node (lf 11068316686594672459788) (lf 9150666034429723279432) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61028197556295) (lf 3355607048) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 1071946878649925652) (lf 16846332147) (lf 16846332147)) (node (lf 3252619) (lf 7453376411968333201450) (lf 3252619) (lf 3252619))) (node (node (lf 134702859460773) (lf 2105352) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254355) (lf 891820483057057800) (lf 65426915254355) (lf 65426915254355)) (node (lf 67627146502203) (lf 16509747220) (lf 67627146502203) (lf 67627146502203)) (node (lf 9371765728147973521432) (lf 1126035154961088562) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 1761439) (lf 7600896314765679738910) (lf 1761439) (lf 1761439)) (node (lf 8523341871) (lf 91270270304294) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 747675606019375118) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 765702099962249252) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 8855419039062914973748) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 2105426) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1125977980355887118) (lf 1925227) (lf 1925227)) (node (lf 3490125) (lf 7453367402570055188518) (lf 3490125) (lf 3490125))) (node (node (lf 91277957943850287122137102) (lf 9150566958536455831630) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491847) (lf 5503139848) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104664461525) (lf 891806189405683732) (lf 139104664461525) (lf 139104664461525)) (node (lf 3391869) (lf 1098971775352061994) (lf 3391869) (lf 3391869))) (node (node (lf 12819292327) (lf 747686058359308302) (lf 12819292327) (lf 12819292327)) (node (lf 5973385241) (lf 13556596744) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 1125990074983677978) (lf 2072701) (lf 2072701)) (node (lf 7895918118056491204636) (lf 13154009156) (lf 7895918118056491204636) (lf 7895918118056491204636)))))) (node (node (node (node (node (lf 581641) (lf 9371657643955939688476) (lf 134153572876356) (lf 581641)) (node (lf 8120639543) (lf 1157536164438687758) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 127550328815624) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 11140382746) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330573028833030774792) (lf 9150422816960100646942) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 1157555957258895398) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 78070828662798) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 8560054952304818077732) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 9297996782744185028662) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 15570575464) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255266859) (lf 107761669537806) (lf 8255266859) (lf 8255266859)) (node (lf 3227987) (lf 7453376409769309945894) (lf 3227987) (lf 3227987))) (node (node (lf 131403519221927) (lf 9298122900026426048596) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297806) (lf 135247849275400) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298276040563618382004) (lf 1098971775351734292) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3539325) (lf 130853293113386) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1207006484530167821) (lf 7822230220953321111580) (lf 127556637229126) (lf 1207006484530167821)) (node (lf 67624059232283) (lf 108862456250388) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909840411) (lf 1126035154961088520) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881518900173848766) (lf 135247849472026) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85837127663781805736280076) (lf 8043618178033072422952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 2105394) (lf 1564833) (lf 1564833)) (node (lf 1826977) (lf 1071934784021938190) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 882795692421578788) (lf 3457325) (lf 3457325))) (node (node (lf 828759099802173604) (lf 8043681238323460374586) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1486246157188972619) (lf 1126035157578367094) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 69826438324303) (lf 130851414065166) (lf 69826438324303) (lf 69826438324303)) (node (lf 3162467) (lf 9224416963235979001894) (lf 3162467) (lf 3162467))) (node (node (lf 3288703017) (lf 9298276025712291807322) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 891803990382395400) (lf 16174948557) (lf 16174948557)) (node (lf 140204310421719) (lf 13153894420) (lf 140204310421719) (lf 140204310421719)) (node (lf 6641584550441164013584) (lf 909835981346619442) (lf 6641584550441164013584) (lf 6641584550441164013584)))) (node (node (node (lf 113811198828687) (lf 8043681221830785957916) (lf 130855440597066) (lf 113811198828687)) (node (lf 137451705688234) (lf 93469293232154) (lf 137451705688234) (lf 137451705688234)) (node (lf 6241869909) (lf 91268860657676) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 1107994367903711258) (lf 3514795) (lf 3514795))) (node (node (lf 999903581619609742) (lf 7822230229749414133804) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1459212463857270853) (lf 909835985037639750) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16443580645) (lf 747675606824828942) (lf 16443580645) (lf 16443580645)) (node (lf 3522875) (lf 9224281854147646013476) (lf 3522875) (lf 3522875))) (node (node (lf 102266259734699) (lf 9372026955618059157562) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724082829) (lf 78070828613640) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 213012) (lf 1974385) (lf 1974385)) (node (lf 3408241) (lf 1107978974740758570) (lf 3408241) (lf 3408241))) (node (node (lf 168228903354419) (lf 17247191048) (lf 168228903354419) (lf 168228903354419)) (node (lf 102762974726248130400518164) (lf 1107978974740693000) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302812229816) (lf 1126010965704917012) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 8043483061248158040088) (lf 135247849734194) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 46731190542357) (lf 8043555122140730982430) (lf 134155988795496) (lf 46731190542357)) (node (lf 16980091061) (lf 765702107411333156) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 9076689873965052117004) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 1126035154961088538) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 9372026949020989390894) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 13557309514) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 128108474212521) (lf 9002776797980024717326) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260743) (lf 8560054953404329705510) (lf 3260743) (lf 3260743))) (node (node (lf 103915460059277) (lf 9298239989218691383372) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929432590) (lf 127550328307720) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867061) (lf 882796790993436692) (lf 68727597867061) (lf 68727597867061)) (node (lf 3449251) (lf 9224263843047671382058) (lf 3449251) (lf 3449251))) (node (node (lf 134153036538020) (lf 141304022384648) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384967) (lf 1098986069003108360) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140459) (lf 747687700647411738) (lf 140204713140459) (lf 140204713140459)) (node (lf 9372080980121890029592) (lf 8781541999571487998020) (lf 9372080980121890029592) (lf 9372080980121890029592))))) (node (node (node (node (lf 1677860873) (lf 6641602571436743295004) (lf 9224480030123436720196) (lf 1677860873)) (node (lf 8120639529) (lf 10805690382) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 135247849734152) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606779068) (lf 882798990016725018) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 50029859676187) (lf 8043681222930297585694) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 1157562554328760358) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 1098956382188765198) (lf 14966972575) (lf 14966972575)) (node (lf 3211559) (lf 9076563786369625047076) (lf 3211559) (lf 3211559))) (node (node (lf 57727649128485) (lf 9150512902146787754038) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906183) (lf 15973228654) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 909805195557945358) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 8560199068592405823526) (lf 3391829) (lf 3391829))) (node (node (lf 105015105904783) (lf 9150666041026793046100) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465169) (lf 90163309215752) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 111055640870932) (lf 2023543) (lf 2023543)) (node (lf 3473791) (lf 9003083058147849257002) (lf 3473791) (lf 3473791)))) (node (node (node (lf 94568470151309) (lf 9371765730346996776988) (lf 134153707094086) (lf 94568470151309)) (node (lf 32439015923739) (lf 17247649812) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694811) (lf 7231763265011608305676) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 107757643005978) (lf 1056889) (lf 1056889))) (node (node (lf 120958896832669) (lf 7896134297435675148328) (lf 120958896832669) (lf 120958896832669)) (node (lf 1548449) (lf 141304022384690) (lf 1548449) (lf 1548449)) (node (lf 1810593) (lf 6125057700878335901710) (lf 1810593) (lf 1810593)) (node (lf 3162419) (lf 9002893903664964468772) (lf 3162419) (lf 3162419))) (node (node (lf 1044936280432255142) (lf 9298086856935755857978) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 119860593524939) (lf 882782497342062600) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203907735787) (lf 9003083042754686468110) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309923) (lf 137450094542886) (lf 3309923) (lf 3309923))) (node (node (lf 7583703081) (lf 9372063014101892137072) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 1071947978161569800) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117028513516011702) (lf 108857154650132) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 9371765723749927010320) (lf 1071965570347876402) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 927837191354318991) (lf 7896161312436369653788) (lf 9076870052035007725642) (lf 927837191354318991)) (node (lf 8389107771) (lf 108862456250394) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 8560054939110678544396) (lf 8389369941) (lf 8389369941)) (node (lf 3260685) (lf 1071967769371164698) (lf 3260685) (lf 3260685))) (node (node (lf 270361) (lf 9298140892434703007788) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 13288874054) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 91268994875406) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 127554355527716) (lf 3440961) (lf 3440961))) (node (node (lf 128655344124075) (lf 9150512912042392404040) (lf 128655344124075) (lf 128655344124075)) (node (lf 114912724033677) (lf 1098956382188716040) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161131920359472) (lf 137447140966420) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3506545) (lf 882798990956462122) (lf 3506545) (lf 3506545))) (node (node (lf 31339638579237) (lf 107762944606216) (lf 31339638579237) (lf 31339638579237)) (node (lf 120960776315076) (lf 111055640870920) (lf 120960776315076) (lf 120960776315076)) (node (lf 69827377979499) (lf 137447141425172) (lf 69827377979499) (lf 69827377979499)) (node (lf 8043492068447412797464) (lf 1099005860212703282) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 1243039678521868309) (lf 7822230222052832739358) (lf 137454926381166) (lf 1243039678521868309)) (node (lf 4228341815) (lf 1157555957124677668) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 127552744914956) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 7453232293481722200100) (lf 3244315) (lf 3244315))) (node (node (lf 125356406538405) (lf 8043618184630142189620) (lf 125356406538405) (lf 125356406538405)) (node (lf 14362935495) (lf 1098989370558283850) (lf 14362935495) (lf 14362935495)) (node (lf 136904835670185) (lf 909805195020877838) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195211) (lf 9076563787469136674854) (lf 3195211) (lf 3195211))) (node (node (lf 792728653582860428) (lf 9150539936938691559502) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858267791) (lf 137447140917256) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407238955171892) (lf 11140382740) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3187075) (lf 8781559999676346351658) (lf 3187075) (lf 3187075))) (node (node (lf 34638307680295) (lf 88520081948684) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577650887) (lf 108857154650120) (lf 16577650887) (lf 16577650887)) (node (lf 138005018534075) (lf 891802890870751258) (lf 138005018534075) (lf 138005018534075)) (node (lf 6641539521041959993372) (lf 909834882371895364) (lf 6641539521041959993372) (lf 6641539521041959993372))))) (node (node (node (node (lf 40133852274697) (lf 8043555121041219354652) (lf 9002920943954426413126) (lf 40133852274697)) (node (lf 16711622839) (lf 1157559254183215118) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1126027458379579400) (lf 16711884953) (lf 16711884953)) (node (lf 69826975227999) (lf 11408850970) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1270064576834273307) (lf 8043744273325080887326) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516145) (lf 11409825834) (lf 516145) (lf 516145)) (node (lf 761945) (lf 747675606019424270) (lf 761945) (lf 761945)) (node (lf 3424553) (lf 909817289648783396) (lf 3424553) (lf 3424553))) (node (node (lf 89462576903014139050622984) (lf 9298122883533751631926) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 972891882211819716) (lf 16510099574) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15772246187) (lf 9076707889463073259534) (lf 15772246187) (lf 15772246187)) (node (lf 3318163) (lf 9224281855247157641254) (lf 3318163) (lf 3318163))) (node (node (lf 131403384938639) (lf 9298140915524447191126) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 1044925280483049480) (lf 7583965257) (lf 7583965257)) (node (lf 69826975031351) (lf 130849266090004) (lf 69826975031351) (lf 69826975031351)) (node (lf 5829873768000938803216) (lf 891820483057057842) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 918828892453732493) (lf 7822257242551085383708) (lf 1044946171204354122) (lf 918828892453732493)) (node (lf 94905178124558541550600218) (lf 2105364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003676356811) (lf 1125976880844013580) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105593) (lf 1107993268392067098) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870927) (lf 9150539916047970631720) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 107762944720964) (lf 2105529) (lf 2105529)) (node (lf 2105553) (lf 7453223274187839537166) (lf 2105553) (lf 2105553)) (node (lf 3309875) (lf 108862657576996) (lf 3309875) (lf 3309875))) (node (node (lf 58827831877675) (lf 8043744288718243676218) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1098955282677071880) (lf 1679437) (lf 1679437)) (node (lf 132507191861423) (lf 91262015455252) (lf 132507191861423) (lf 132507191861423)) (node (lf 3309929) (lf 882798990016790570) (lf 3309929) (lf 3309929))) (node (node (lf 11879702673) (lf 10805583892) (lf 11879702673) (lf 11879702673)) (node (lf 185823505596499) (lf 882798990016725000) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440393833) (lf 1107994367903711252) (lf 66528440393833) (lf 66528440393833)) (node (lf 9372026932528314974224) (lf 13556596786) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 82209907356971112272592904) (lf 9150566931048665137180) (lf 16375513170) (lf 82209907356971112272592904)) (node (lf 8389107757) (lf 141302814277658) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1044912086343630860) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 130849266352154) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 8043618181331607306286) (lf 1319065) (lf 1319065)) (node (lf 1026937276964864197) (lf 1098987171535028294) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 66528037642313) (lf 765690005334343694) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 137449960325156) (lf 3547567) (lf 3547567))) (node (node (lf 24741897609229) (lf 9150539933640156676168) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989720716) (lf 90162369560584) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9445818464106941382832) (lf 909817289648668692) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3309941) (lf 9002893906963499352106) (lf 3309941) (lf 3309941))) (node (node (lf 64324987297813) (lf 17247649800) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716100) (lf 134148203626504) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732002875) (lf 1126027458379579412) (lf 68727732002875) (lf 68727732002875)) (node (lf 6862999526919656341528) (lf 16778215474) (lf 6862999526919656341528) (lf 6862999526919656341528)))) (node (node (node (lf 1499289) (lf 9371765731446508404766) (lf 1499289) (lf 1499289)) (node (lf 4228309023) (lf 141298384650278) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 137448349712396) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 8781397866791225835556) (lf 3391773) (lf 3391773))) (node (node (lf 3691323431) (lf 8043708256622689763380) (lf 3691323431) (lf 3691323431)) (node (lf 57729259987013) (lf 1157562556744679498) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020815994978472) (lf 1071934784022134798) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342667) (lf 11140481062) (lf 3342667) (lf 3342667))) (node (node (lf 1433647) (lf 9298122896727891165262) (lf 1433647) (lf 1433647)) (node (lf 131406606491851) (lf 3355656200) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104933028053) (lf 1125991174495322132) (lf 139104933028053) (lf 139104933028053)) (node (lf 3309947) (lf 1044928579018309674) (lf 3309947) (lf 3309947))) (node (node (lf 11437512784544570728486) (lf 88520215658510) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901719) (lf 1126008766681628680) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034554964132026) (lf 1071946878649925658) (lf 9372081034554964132026) (lf 9372081034554964132026)) (node (lf 7526983236581629083676) (lf 9002920942854914785348) (lf 7526983236581629083676) (lf 7526983236581629083676))))) (node (node (node (node (lf 42333143965709) (lf 6862972507520915324956) (lf 1071965570347974726) (lf 42333143965709)) (node (lf 12416524441) (lf 90170758299668) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978075) (lf 16778215432) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578889967) (lf 5503336474) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 33537051025429) (lf 9371927861033094037534) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 141300800766002) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 891790796242763790) (lf 1827037) (lf 1827037)) (node (lf 3260715) (lf 1107975676205875236) (lf 3260715) (lf 3260715))) (node (node (lf 101716168335525) (lf 9372026953419035902006) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829979623499) (lf 1157559260625666158) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 1071934784022396942) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473761) (lf 1125991174495682598) (lf 3473761) (lf 3473761))) (node (node (lf 8781505959783715618958) (lf 9372062999808240975958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448521) (lf 1125990074983677960) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538391) (lf 891820483057057812) (lf 136905775538391) (lf 136905775538391)) (node (lf 8043483056850111528976) (lf 13153894450) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 43432789811215) (lf 9150422815860589019164) (lf 1126010965704982602) (lf 43432789811215)) (node (lf 1126004373065261226) (lf 137449758998548) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1126021967399051466) (lf 90169349013516) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3350935) (lf 1044943972181000218) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613844549646) (lf 9372026945722454507560) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9445588753034933305504) (lf 17248583748) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925349) (lf 9002749776382260445198) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 111061680865316) (lf 3506487) (lf 3506487))) (node (node (lf 1342130966965354539) (lf 9150566947541339553850) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 100344237589254090412032012) (lf 765690004797243400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788374702) (lf 108856348983316) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3244399) (lf 1044928579018047530) (lf 3244399) (lf 3244399))) (node (node (lf 16174686381) (lf 141296773742600) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 1044928579017981960) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 13556596756) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 6641530511643681980440) (lf 1126010965704917042) (lf 6641530511643681980440) (lf 6641530511643681980440)))) (node (node (node (lf 7674638256168252850316) (lf 9372080982320913285148) (lf 1108016358136594514) (lf 7674638256168252850316)) (node (lf 12685107357) (lf 134151224066074) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 107761535320076) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 16375513114) (lf 3277077) (lf 3277077))) (node (node (lf 1315079681447624741) (lf 7896134300734210031662) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125358554316997) (lf 111061479604298) (lf 125358554316997) (lf 125358554316997)) (node (lf 1621361844068098120) (lf 765690007481827342) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260741) (lf 9224480012531250675748) (lf 3260741) (lf 3260741))) (node (node (lf 97318390292645) (lf 9372026963314640552008) (lf 97318390292645) (lf 97318390292645)) (node (lf 43435743043599) (lf 107756703088648) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846348531) (lf 1098968476816801812) (lf 16846348531) (lf 16846348531)) (node (lf 3277175) (lf 891806190211219498) (lf 3277175) (lf 3277175))) (node (node (lf 103366442524836) (lf 141303216979976) (lf 103366442524836) (lf 103366442524836)) (node (lf 52232641470535) (lf 909834881834975240) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306041455445885018) (lf 16778215444) (lf 13946306041455445885018) (lf 13946306041455445885018)) (node (lf 7822257240352062128152) (lf 7453376426261984362564) (lf 7822257240352062128152) (lf 7822257240352062128152)))) (node (node (node (lf 1761463) (lf 7822257243650597011486) (lf 1761463) (lf 1761463)) (node (lf 8523341855) (lf 141298384912422) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 765690004797292558) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 7231889378995314442276) (lf 3359007) (lf 3359007))) (node (node (lf 100067236446375) (lf 9371927873127721943092) (lf 100067236446375) (lf 100067236446375)) (node (lf 57730333745221) (lf 141303216980050) (lf 57730333745221) (lf 57730333745221)) (node (lf 8255299691) (lf 7305793436785970806798) (lf 8255299691) (lf 8255299691)) (node (lf 3359055) (lf 882796791933206566) (lf 3359055) (lf 3359055))) (node (node (lf 97318524510375) (lf 9298140911126400680014) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439662223) (lf 127550328356872) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664461493) (lf 909820588183601172) (lf 139104664461493) (lf 139104664461493)) (node (lf 3416479) (lf 1107978974741020714) (lf 3416479) (lf 3416479))) (node (node (lf 135802505322663) (lf 1157516373229092878) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 1071967769371164680) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084829) (lf 765703198936973338) (lf 68727732084829) (lf 68727732084829)) (node (lf 8043492070646436053020) (lf 1071964470836346948) (lf 8043492070646436053020) (lf 8043492070646436053020)))))) (node (node (node (node (node (lf 319503) (lf 6641584557038233780252) (lf 135253084520516) (lf 319503)) (node (lf 3825639449) (lf 88520216166414) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 671752) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227422780) (lf 1071947978161569818) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84628054252200188107194376) (lf 9297996769550045495326) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 1157559255793827878) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 1044913185855012878) (lf 14967038159) (lf 14967038159)) (node (lf 3260709) (lf 93469494558756) (lf 3260709) (lf 3260709))) (node (node (lf 22542605918217) (lf 9371846809433940754486) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 17248878696) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 8781532962685419290638) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 891803991187963942) (lf 3277139) (lf 3277139))) (node (node (lf 105015105904807) (lf 9371909876321398472788) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125265038) (lf 137447140966408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9150688575524852891828) (lf 1107978974740693012) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3359103) (lf 134151828045866) (lf 3359103) (lf 3359103)))) (node (node (node (lf 112710479126669) (lf 8043591149838238384156) (lf 8781695123058330501190) (lf 112710479126669)) (node (lf 34638576115755) (lf 111061479538708) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626341195803) (lf 6124958620587021942796) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105473) (lf 137447141163034) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736230924) (lf 7600959370658021179432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 141303216980018) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 1098956382188814350) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 8560172045895129923620) (lf 3506477) (lf 3506477))) (node (node (lf 8560118009301034123428) (lf 8043699252721969889338) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 1157562559697469558) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324271) (lf 134149948997646) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195235) (lf 130853024677926) (lf 3195235) (lf 3195235))) (node (node (lf 3288702993) (lf 9372063002007264231514) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 909818389160312840) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 1071964470836232212) (lf 140204310192311) (lf 140204310192311)) (node (lf 9371720687753653223440) (lf 108857154650162) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 95668115996815) (lf 8043699236229295472668) (lf 134153975529546) (lf 95668115996815)) (node (lf 4094124085) (lf 141298653020186) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 8781397853597086302220) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 1126008766681628698) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 9371765739143089799212) (lf 1318945) (lf 1318945)) (node (lf 178125984563269) (lf 1157536168196784198) (lf 178125984563269) (lf 178125984563269)) (node (lf 15638241477) (lf 7231871352502177021966) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 11006525476) (lf 3350935) (lf 3350935))) (node (node (lf 1053944579064430763) (lf 9298276008120105762874) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121509793849541) (lf 1044913185854963720) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856913489) (lf 130849265893396) (lf 62129856913489) (lf 62129856913489)) (node (lf 3441009) (lf 1125993373518676010) (lf 3441009) (lf 3441009))) (node (node (lf 168229171789875) (lf 91268122460168) (lf 168229171789875) (lf 168229171789875)) (node (lf 134704738771141) (lf 1125993373518610440) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302006923448) (lf 671764) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 6641539518842936737816) (lf 137447141425202) (lf 6641539518842936737816) (lf 6641539518842936737816)))) (node (node (node (lf 46732801155093) (lf 6862972508620426952734) (lf 137454523727976) (lf 46732801155093)) (node (lf 12684992669) (lf 882795697723179044) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 111060070252556) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 6272640672762163413028) (lf 3473689) (lf 3473689))) (node (node (lf 125905692598437) (lf 9150404814656219037748) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 17248632906) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 9076563774274997141518) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293511) (lf 93469628776486) (lf 3293511) (lf 3293511))) (node (node (lf 97318390243469) (lf 9372026965513663807564) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 163848) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528305913909) (lf 909818389160312852) (lf 66528305913909) (lf 66528305913909)) (node (lf 3473785) (lf 909820588720734250) (lf 3473785) (lf 3473785))) (node (node (lf 1098981675520925860) (lf 88520081489932) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16577667287) (lf 1107993268392067080) (lf 16577667287) (lf 16577667287)) (node (lf 140204713140411) (lf 765702099425329178) (lf 140204713140411) (lf 140204713140411)) (node (lf 6198817663272125448220) (lf 9002902928456405270596) (lf 6198817663272125448220) (lf 6198817663272125448220))))) (node (node (node (node (lf 2751668233) (lf 6862963500321660567580) (lf 909835981883523142) (lf 2751668233)) (node (lf 8120639513) (lf 17248141326) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 137447141425160) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609204125884) (lf 891806189405683738) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 50031738724379) (lf 8043699237328807100446) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 141298653085738) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 1107963581577723918) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 9224137738959569895460) (lf 3227943) (lf 3227943))) (node (node (lf 57728185999397) (lf 9371873831031705026614) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 17248927854) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 8560199055398266290190) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 111061815083046) (lf 3359067) (lf 3359067))) (node (node (lf 131403384971407) (lf 9372026969911710318676) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 882795691481792520) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511255) (lf 5503336468) (lf 69827109511255) (lf 69827109511255)) (node (lf 3506559) (lf 9076870034442821681194) (lf 3506559) (lf 3506559)))) (node (node (node (lf 112160656195725) (lf 7379535384781250838556) (lf 135253218738246) (lf 112160656195725)) (node (lf 67623924949035) (lf 127554154201108) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072629275) (lf 78074720927756) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 1044942872669356058) (lf 1056881) (lf 1056881))) (node (node (lf 990895282853224588) (lf 8043708250025619996712) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105533) (lf 891820487016497220) (lf 2105533) (lf 2105533)) (node (lf 1777873) (lf 6272631653468280750094) (lf 1777873) (lf 1777873)) (node (lf 3195187) (lf 9224254832549881741348) (lf 3195187) (lf 3195187))) (node (node (lf 1044936280432255140) (lf 9371873833230728282170) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128656686547147) (lf 891789696731021320) (lf 128656686547147) (lf 128656686547147)) (node (lf 132507192090799) (lf 9076870019049658892302) (lf 132507192090799) (lf 132507192090799)) (node (lf 3342691) (lf 9003083055948826001446) (lf 3342691) (lf 3342691))) (node (node (lf 7583703057) (lf 9372081028500401651824) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846528083) (lf 1098969576328445960) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050661371592886) (lf 1044943972181000212) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 8043618164838932889616) (lf 1098987168514752562) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 113261375897743) (lf 8043735265026314502172) (lf 9224444004624952574026) (lf 113261375897743)) (node (lf 4094074909) (lf 141300800765978) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 93467883945996) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 1107996566926999578) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 9150666019036560490540) (lf 270353) (lf 270353)) (node (lf 125907840344261) (lf 17248600134) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 9002758783581515202574) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 130852890460196) (lf 3473729) (lf 3473729))) (node (node (lf 1417261) (lf 9371873840927309676616) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1107963581577674760) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507191877809) (lf 747687700647411732) (lf 132507191877809) (lf 132507191877809)) (node (lf 3539313) (lf 8560172049193664806954) (lf 3539313) (lf 3539313))) (node (node (lf 29140480991253) (lf 141300398063624) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184308437) (lf 5503336456) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827377979483) (lf 15570108436) (lf 69827377979483) (lf 69827377979483)) (node (lf 6641584554839210524696) (lf 15972810802) (lf 6641584554839210524696) (lf 6641584554839210524696)))) (node (node (node (lf 1243039680132481045) (lf 8043591150937750011934) (lf 135256305746036) (lf 1243039680132481045)) (node (lf 4228341807) (lf 1098968479837356068) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 130851279847436) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 747687703600218148) (lf 3277083) (lf 3277083))) (node (node (lf 125356406571173) (lf 7822320306140008218676) (lf 125356406571173) (lf 125356406571173)) (node (lf 14362984647) (lf 1107996569813041226) (lf 14362984647) (lf 14362984647)) (node (lf 1117024664621449416) (lf 78070828908558) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244363) (lf 9224137740059081523238) (lf 3244363) (lf 3244363))) (node (node (lf 846773498580123788) (lf 8043744299713359953998) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122609439695047) (lf 90162369609736) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664576213) (lf 1071947978161569812) (lf 139104664576213) (lf 139104664576213)) (node (lf 3219847) (lf 9002920928561263624234) (lf 3219847) (lf 3219847))) (node (node (lf 65425170161715) (lf 141296640081932) (lf 65425170161715) (lf 65425170161715)) (node (lf 1108007568621101254) (lf 13288128520) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9372081034555501134042) (lf 909817289648668698) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 6715326497336932417564) (lf 8560199085085080240196) (lf 6715326497336932417564) (lf 6715326497336932417564))))) (node (node (node (node (lf 40134926082057) (lf 9297933718055750565916) (lf 9076707920249398837318) (lf 40134926082057)) (node (lf 12416622761) (lf 1157560353694859278) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 15972810760) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634616894) (lf 1071950177184858138) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1270064576834289691) (lf 8855419026968287068190) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1056831) (lf 17248370730) (lf 1056831) (lf 1056831)) (node (lf 1056857) (lf 765690004797341710) (lf 1056857) (lf 1056857)) (node (lf 3457321) (lf 90165456814116) (lf 3457321) (lf 3457321))) (node (node (lf 89464347826477860678582280) (lf 9371909859828724056118) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874766045382) (lf 17248993398) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1126030764498567338) (lf 9224281842053018107918) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375457) (lf 11140743206) (lf 3375457) (lf 3375457))) (node (node (lf 8781505959783715651750) (lf 9371927891819419615318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416017) (lf 11006148616) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923154006) (lf 134148203626516) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 6641530507245635469328) (lf 909834881834975282) (lf 6641530507245635469328) (lf 6641530507245635469328)))) (node (node (node (lf 1171471) (lf 7896044218846057807900) (lf 13556662346) (lf 1171471)) (node (lf 138001394393259) (lf 134151224066068) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967399051466) (lf 747674506507796492) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105585) (lf 1126007667169984538) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915343) (lf 9371900844932887904296) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 1044942876494856260) (lf 1450145) (lf 1450145)) (node (lf 1712289) (lf 738668409717555214) (lf 1712289) (lf 1712289)) (node (lf 3326259) (lf 8781541981979301953572) (lf 3326259) (lf 3326259))) (node (node (lf 1342104577880981547) (lf 9298122885732774887482) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535388921925) (lf 78066667864072) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485231) (lf 93461307146260) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342697) (lf 891806189405749290) (lf 3342697) (lf 3342697))) (node (node (lf 16174686383) (lf 2105377) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 891806189405683720) (lf 1744981) (lf 1744981)) (node (lf 66528440393817) (lf 1126008766681628692) (lf 66528440393817) (lf 66528440393817)) (node (lf 9372080975723843518480) (lf 1071967769371164722) (lf 9372080975723843518480) (lf 9372080975723843518480)))) (node (node (node (lf 82209907429036952849072140) (lf 9298140883638609985564) (lf 16509747282) (lf 82209907429036952849072140)) (node (lf 8389107741) (lf 1318938) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 9395650572) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 135247849734170) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 9297996778346138517550) (lf 1319057) (lf 1319057)) (node (lf 116561924391109) (lf 1126008769299300422) (lf 116561924391109) (lf 116561924391109)) (node (lf 66528037642281) (lf 7231889366900686536718) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 9003083054849314373668) (lf 3178821) (lf 3178821))) (node (node (lf 90671650296583557193433100) (lf 9298113886230101524552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1695823) (lf 91262015406088) (lf 1695823) (lf 1695823)) (node (lf 1153054011328954544) (lf 1044925280483049492) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3342709) (lf 9076680883258471776298) (lf 3342709) (lf 3342709))) (node (node (lf 93091568025198314593222676) (lf 141302814277640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 135247849472008) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 15972810772) (lf 68727731871803) (lf 68727731871803)) (node (lf 7822230218754297856024) (lf 1099009158747635762) (lf 7822230218754297856024) (lf 7822230218754297856024)))) (node (node (node (lf 1761433) (lf 7379535385880762466334) (lf 1761433) (lf 1761433)) (node (lf 8523341879) (lf 1157533967026012198) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 78067070566414) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 9002758795676143108132) (lf 3440925) (lf 3440925))) (node (node (lf 3691372583) (lf 8855392017465150701620) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 141302814277714) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621220008) (lf 1098956382189010958) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391821) (lf 1071947978161668134) (lf 3391821) (lf 3391821))) (node (node (lf 61026049810471) (lf 9371909873022863589454) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439694991) (lf 107756703137800) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028021) (lf 93461844148244) (lf 139104933028021) (lf 139104933028021)) (node (lf 3342715) (lf 11409178666) (lf 3342715) (lf 3342715))) (node (node (lf 12416639143) (lf 88520215707662) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 111056177938440) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 1098968476816801818) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 7600770212876601507868) (lf 9076707919149887209540) (lf 7600770212876601507868) (lf 7600770212876601507868))))) (node (node (node (node (lf 42334217707533) (lf 8043564128240474112028) (lf 1098987168514850886) (lf 42334217707533)) (node (lf 16711622825) (lf 93469293232148) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905995) (lf 1099009158747635720) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099734106334) (lf 127550328553498) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237069845) (lf 9372026940224896368670) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 10805198898) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 78070828711950) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 1125990074983792676) (lf 3309867) (lf 3309867))) (node (node (lf 128104447402149) (lf 9372062982216054931510) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486237360290627659) (lf 1157560360137310318) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574799) (lf 1098956382189273102) (lf 69826572574799) (lf 69826572574799)) (node (lf 3490145) (lf 127554489745446) (lf 3490145) (lf 3490145))) (node (node (lf 8781505959233624260750) (lf 9150666044325327929434) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948559) (lf 765703198936973320) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 909834881834975252) (lf 140204444672215) (lf 140204444672215)) (node (lf 9371648630159615164432) (lf 1071964470836232242) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 43433863553039) (lf 9297996768450533867548) (lf 127556905664586) (lf 43433863553039)) (node (lf 137451705696443) (lf 141304022384660) (lf 137451705696443) (lf 137451705696443)) (node (lf 137453719216330) (lf 6272640659568023879692) (lf 137453719216330) (lf 137453719216330)) (node (lf 3416479) (lf 13288128538) (lf 3416479) (lf 3416479))) (node (node (lf 12819095695) (lf 9372062974519473537064) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 1098986072023400516) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9076536752677232869390) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 8781559996377811468324) (lf 3522871) (lf 3522871))) (node (node (lf 1342130966965370923) (lf 9298140900131284402234) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12249052440094493458444) (lf 78068681129992) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080995317913600174) (lf 111055640674324) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3260783) (lf 11408916522) (lf 3260783) (lf 3260783))) (node (node (lf 11879653521) (lf 10804690952) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 11408850952) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 1071967769371164692) (lf 136905775554793) (lf 136905775554793)) (node (lf 6862891440528599253016) (lf 127550328815666) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 936845490254913678) (lf 6862945487022662680606) (lf 1126030756914511954) (lf 936845490254913678)) (node (lf 16980091067) (lf 135250735710234) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 9076680866765797359628) (lf 14832804045) (lf 14832804045)) (node (lf 3293461) (lf 16509747226) (lf 3293461) (lf 3293461))) (node (node (lf 160531650773029) (lf 8855364992568851546158) (lf 160531650773029) (lf 160531650773029)) (node (lf 1630279) (lf 141300800831562) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 8560054940210190172174) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293509) (lf 7305676356389798494246) (lf 3293509) (lf 3293509))) (node (node (lf 97318390292621) (lf 9372062992111659581512) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028197556239) (lf 108856348934152) (lf 61028197556239) (lf 61028197556239)) (node (lf 137455464251635) (lf 1125990074983677972) (lf 137455464251635) (lf 137455464251635)) (node (lf 3375481) (lf 8560181056392919564330) (lf 3375481) (lf 3375481))) (node (node (lf 1098981675520925860) (lf 134151224066056) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907539) (lf 107757643005960) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946297033705294348346) (lf 1099009158747635732) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 8043618169236979400728) (lf 891820483862380612) (lf 8043618169236979400728) (lf 8043618169236979400728)))) (node (node (node (lf 14429905055) (lf 7896044219945569435678) (lf 14429905055) (lf 14429905055)) (node (lf 12819325111) (lf 1157552658723962918) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 78068681179150) (lf 14967070935) (lf 14967070935)) (node (lf 3490079) (lf 7305676355290286866468) (lf 3490079) (lf 3490079))) (node (node (lf 11678318759) (lf 9372026952319524274228) (lf 11678318759) (lf 11678318759)) (node (lf 57729259970569) (lf 134151224066130) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 7453367389375915655182) (lf 7449960523) (lf 7449960523)) (node (lf 3539279) (lf 8560172046994641551398) (lf 3539279) (lf 3539279))) (node (node (lf 97318524510351) (lf 9371927887421373104206) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532684431) (lf 213000) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664330421) (lf 93463991631892) (lf 139104664330421) (lf 139104664330421)) (node (lf 3441021) (lf 1125993373518938154) (lf 3441021) (lf 3441021))) (node (node (lf 16577388711) (lf 141296774037518) (lf 16577388711) (lf 16577388711)) (node (lf 5973286937) (lf 1098989367538040840) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084797) (lf 91262820859930) (lf 68727732084797) (lf 68727732084797)) (node (lf 8855148809891132719132) (lf 1126007667170099268) (lf 8855148809891132719132) (lf 8855148809891132719132)))))))
set_option maxRecDepth 524288 in
private def p29652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eca414c4c90c6e18d408f84f08fb72c1c26486350c6225a4319896b0c6e0ad415381cb0aca2c4c2c18aa50ab213c458b811f0f5b2a0c10081f100811d268b382ca8e4b1c9425d474780c602243f04641897642bc190458b8cea1df433145858c861d2201ac099029e006c01a89f08a9b27444e782f513ad13e62c584bf0b090ff60338065105106b615c82b50259010631b86350c62189c25884ab123a247c0208907072a0ff426a87ad035a13e446381a90a9a1d1c32086e90fb621d418147db9146006431886d70fb6010448384b505760ae400a9172914718c431b891d0082241c1ca8635123e1354319892109f2231c31381a90a9a1d1431f86a3035a2c4c2b288e904aa0ad4157815b0c9f03640f344f98c6206b431b891d0c6a247c020890709aa18cc49082b5055e193c2b288e9160e079c31b863501d2039427c4875857e0f5236bc4b105760ad404441ad8c6e18d402081ad0dad1eb63198631124218d448f89110ac6193e02086d70c9e2c4a36bc6310c6e247402089070c6a247c26a8b068c9f18dc31a81ad898a13ba020c6310c6a247c31989210dae01044888563162606b455e8afb05330ef451a41ad89960b72020c4b50962010418b84d3105a0afc3188637123a1b5c48483910c6624842288635123e189c15a82af122e00641a086f70df218fc32187450f02153414c81a9035a182446388a30ac2159447480e503cd010641682bf0c6218dc48e863312421b5c48489b70722114431a891f0c4e0ae415a82a706122c1c26b88a3025e04b4081891700320d048bc86f70c7e193c38c8745093601043d68031035e015c0b19168808318c425a82bb0572017c021804110e9245e31886d7121212d415d82b900c245dc3d6482d896212ac1e646d78c6e18d425a84b1095620b436b82cd063213c426283ca8daf18cc31889210c6a247c48885630c6e247441688a309ae0cd45838b13098a1b5a416c631096a12c425582bb056a0abc48b84d306320b344888a3501121f6c03280ad1059245e8bd8b13066a2c1c272917d0daf0bc431886350c6612c4251858b0b02072c2ac8b1715f62a940e286ad0c721b5c1638abd06122b3c1f783e1122d45f625884ab059a0f328bdc6310c6a247c3198921096212ac2b0856312220b341ea51798c6218d448f84b105760ad420080890fb545de31889f1003a458c4165175885e2b7a8b9c0610f5945c63be877aa2df12d415d82b9005201828b6c3c322761d82878c4bb21e21c928b5c6890dbf1c5436f51698a9200dc28c819a921f191c3354875921e11ec43a516789761b5c8b2c76d0e49458e25582bb055e02c28b0ca97161e05dc541515f845e43328aec1d501c5205e318848b0971203e407824d0492205a407c80f04aa20fa8adc2a7094603128acc49b0c2e1e1c38b515381a611748a951578ab6130a8aac1b102dd454e24084b8a2a3102c1e74383873a12048a6838309720c9c20582dc8aaf18dc1d48556a29f18dc2ab514d88ae116416e514b8a1e14f28a4c6cb0539420625d908102750e0e1ce8383097144e689c829ca28f039409751458ab216aa1c1c3070705450e3238722a28319043b1513f8d9644f63be86a2a2771df4386471f8c8a1c7c24d46a788a2056c1a086a70df71c8437d46a58d4a1d2c3c051398d921e1e3c48786a26f0c9c21c4ecb9d9610ac76251358822171a899c7050cdb1d6c336513184623cd2897c4c705b544b627685c8a25714441a84677814e075c33b86b98eca1ae2894c55d0985449e28984c2a24b039413081dea2470b3418c512184fe08ea88fc7410d3944762838d80a2371bbc38251198ce2445e38a8774a22b143c26151138a2a0cca2d8c61d0b611b063c486c08c3718a430d51118c56115414e80a70d96443e3be8674a21b18bc2a5829d0e921d2c367510b8e0a44263ad8770a20f058c0165105899a130a881c7890df91c9e39384ba8dcf1c54373510186ae425a87fc0b3012d18f631e86a0a1fb141c84fc325213e04fa349c63d0d2543ee28590cf8c6e18c429d46ef8eb61bba34dd0cf15491a1604480808c771a6c06f863b0d0943e61dd90d8a1ef1c2c070868b8c7a1a2a87ac335059543ce1a482dca1e318e434080e2a1df0ecc876c2cb21d7424c38046598eda1962874c09b0129439e1eb83b4a1cb0f8486650e38aca158c870c1c721960eca86fc7150e11437615f83bb21b70f2c4c850d7a1ae12ea86cc4bb0766435e39590d58e821c1a869c30909dd434611690a8a19f07c458b50cd876a0724865c7090e2a1ad2864c007141d431e0f890a9897642a40e450c5813601c2501c0070016280a861c1f10391430639584baa17f074485890bd81c642ee35690b98eda1a0285bcb13216b42c4859d0a9097542c60e881c6a15f41fc37750ad83a642ae25d81c721531cac853c7410d65429619a909aa147164c4c15097a12e0c92850c4bb06b61cb484e8324a13f1a7c84ec7150de5426e84b8322a133140483c5097a10a1bba84ac00313b5424e3b686d6a1230b341a8508f820a03e2846c09b0049422e39386e38ede1b8a844c4bb210204fa843c75b0d35296e52d8aeb08562bf2842c63b21071ca425d5079a0f212ec840c69b20ff1d6c394468d8ede1a3283ec6370c62062c29e507b8a0204fa83cc177027d41de2808a96a0eb12d425882e70625) (ReplayFast.packedGroup 6 0x55e03986310c6e12d415c82bb00c21ed431989af08aa032c05d863f0cea0fe42b08341139e00744248113131e12c40ab9122868318dc3188113131e12d415c82bb00e601843da86f70c6626bc22a84b109560f141ea82bf059a00d400e839306810fe631b8631017618fc3bd8633135e095c22a86270c110f16318863705760ad425880890fc6018c47f84b5057201cc03087b512ba244410480e5003623420f3c6310c6e12d415c82bb00e601843da84b1056a02244e080150fc5044e3188637096a0ae415d807300c21ed438686750c6626bc22a80cb0c6a26b4255856307f2079c4e783c5003a0afc08941e78c6e18c425882bb056a01940f342098c6218dc25a82b9057601cc03087b509620ad44dd801503cf02243f14157905218c431b84b505720aec03980610f6a20b41668035003a42544f5411386aa212205dc6330c6218dc4d78257019601cc31a89ad0c4e12d425884ab05760ae43318761017623fc36b87e30802083c042808300ca01844c787b50026005445e895d02ae036407288d10036079c18c811307a9079e0d382bf059a00d41c986a682af189c15c82b5055e079c09781138ac2134c2de40bb8c6218d431b89ad0cc602ec36b87e281770824065840100c6020a039c6330c6218dc4d78635135a006403987e3019a100410780bb11fe1ecc2c540bb822618dc31a82b5055e02ec0ab882911e6077a0abc1130c6e18c405d84b502ae12c418b80ff020222f447480d9022603c431886350c6e26b403987e3041e1004066854d0f6a004c0d58085022a199c33ec74b0d2d153633e83fd80fa0bba0abc073122102ee318863707fa227c0898019096a12ac15d82b9056a0abc0ee81e101b220a4072856111a215340ab8041020602b442d802d0066017c1a4818901751a8e31a86312289055e31986310c6e26bc12a83fd113e044c31a89ad00e61f8c10780cd0032189c15782a701f6239413c81a1053a1b2c31f86a302ae04c409991628a9b18cc3188637135e234412a83fd113e044c31a89ad00e61f8c10780cd0032189c25a84b1063225742a682eb0d7603ec472827903420a74365863f0d46056a35dc6330c6218dc4d7825507fa227c0898635135a01cc3f1820f080203343138041020609d433e87b5034e005414e80850d9a19963b286648cfb12d415d82b90086017a1fec07907fa01022c5c85b08aa018c4e7858b010519ce366829c87fb18c431a8637135a0ff42c9807b13350ff608980f10c6218d431b89ad00e61f8c10784010c6626bc31384ab05760abc15383fd015a158442d85b908aa095c3af87610c9218fc35d877b03ea181413685cb047e2512089c6370c6218d44d68113113e01e403d8041133616bc2c990951511044e31986310c6e26bc15784ab057602b442d825700e61f8c1fe85610c6a26b41078401019a189c15c82b5054e19cc31f86630d961d8404285bd0b72134c2c6812d040222f40208113215d19ce31986310c6e26bc15784ab057602b442d825708aa01cc3f183fd0ac2033400c8627094619d43bd80a50c0a02342e5843b13450ff631986310c6e26bc31a89ad096212ac15d82b5055e07841e780ad11fe263c1fe85651471191e26384ee8c8b44fc14e43f58c6e18c48a54205819a021c02d80778cca1d9432840738c6e18c431989af0c6a26b431380730f6601dc03a889f10b6266c02085af07ea164c102827514c22c04555808d0116438c2dc90950ed607d432386be817718cc3188637135e095c22a80cb0c4e12ac251827522d20294339867b0c92191433e87830176181423985cb087a268a8b4c6310c6e0abc153808b22c708ec4a251478f121aea865c7690cd31c8433450af84ea0a72845c1ff0b55273e12b80a68a9b15344e7507d85720ad48a34b0995621c5a329c6650eca1c6a321c6430ca52ac63c4867c939f2ac455c82fb139d1d663b787588c7318e434080de959718d431986310ab216a42d5858307ae07a40e589d18762432c0e249698c6a18c41f685a892cf0ec448bc2e1059115362a682ff122d24865678afb07c22c5a3d6caa5162e0ad415387ac923f01843da491d899a03b248bc2f71595244631b863509ee18c44d687e3117a257426d801713ad242631b8635096a12c418a84ee920f0abc15380fb047e0532479c4c509e100d6552803514d618c447488f3039e28d2474c2b5055e0772465c2cb118f45ac07048498c62458c42488ab93e228d404d8a588fc3191c32b467785720ad409740358c6218d44b4863712ce00d445584d70cee03ac2648b068e8f0b9484584ba8cef18d431889690c6e259c01a88ab09ae2c1c31a867701d218dc01a84f08cef18d431889690c6e259c01a88ab09ae18cc4b588f301da159426684c9161100d601a86310c6a25a4319896b09560aec15786770aca23cc07280ad006519de01a801901b218d431889690c6625ac25882bb056a1ecc424803308aa095c07288f304121d1c06586768f670aec25582af015900d631a863112d218dc4b384b109560aec15a82af006a135c45587b301ca23cc058884901121f84451c06314691f6e287907c8f6718c443a87b309560aec15788cb13e2006c3ed4875896a0aec15c80608fb702c44244035960e18c426486350c6e12ac15d82af0162212427886310fb623cc25a82bb057203944658061006a)) (q (ReplayFast.packedGroup 6 0x238248acad307c22bf2489c35d15d5244627f90a092172c7c5698aa721ca2bf2482c1cf21e11a0625d91650d0123ce479917514a523ce2168429149d22e631a863100e6269c26b88b8887b12ac251843c8f3f1e7c3bd88f29203184c47fc42d128123ce31980410f3e174448c48e98c6e18cc03989a10ba224ea472c41707692386319863112ea25dc2e7896e8f6318cc31887b10ef624e42e7893691a3184c21688d091bf13f430988d091bb184c2f048db8a0610bc19247b18c6618c43d8893491a317848428770919b088485448c1885a20b245ec2a7056a08043198b21150a2c7c5538afd03e20f8402089150ba2173c86648b38a4226023d9c6370c621ecc46e48b182aa04f2455c6350c6201cc4ce84d512b1229e485859112e5228e31b863513321644489489f8b22433244ec357111305d42a048758bc2442c1da485da1522aaa42dc5212111216636686370c6224ac290892e909307a485446a18d421784363877690830f84416d0d7076920662829088900b280c4fe47e58ba2173c84f47e3916222cc26a88a68f6f184c29547b58c6e18d447088df09aa236a3d9c9770a4225c239dc76f0e751ec64ca85d1132d1cbe39784ba8f4f16542f0469b8d362a0a3cfc6330082240c2e789048ef717642eb80168ec71c344bf85d112f91d86587835b159d1c363198631125224bc2e7892c8dfb002c54646eb85ea0b1a36bc8c90ba22332366c5290a4601ca365c03d007e21a235fc503213519ae06580650416021a20fc41f0cd515be2b7857b09851aee1d184590971152e317854a8d4f18cc10d85770b8902c606980b08d2f05048aa467b84ae181a33ac49d09420d4a32bc405090e0e7425c465589362c2405e4653841e100424d8653010519262ae85f08b1701f4081433d8312053200bc0170c6618c415d84b109560ad415780890b1602b40f0833d0fc9191e8a882dc8c7f18dc31a83090c8d083650a8a0b0b6a285a08cc20d0231162e00b8a390c6618c431a89b1096212ac15a82af03c224042b383cf132515361a4802e88a710041cc81af019e135400a805b0606195c20fc6d50dd50cf642e80631201050e3908654815f06bc1cc8056802f005c26985610c6618c431a89b10c4e0aec25882b501121f940a180af0c6218cc3f282bb096212ac15780ad10ba01941e68992815f18cc318863513620aec15a84b101121f94200820f0ac2005c26986270b7a033405787630eca1c6c3b0877d0dee12d425582b9055e0afc2a682cd12d60cf4058806110ba1edc00e89f0867b01cc1c886330c62189c15d84ab09460abc00c80ad10ba114c24d833d063610e44d4841f084a294a2a6c6330c62189c2b0801709a60aec15a84b101121f9431a89b1028612ac157899300ca02b442e40af8c6a005c2c5863709dd005e15d84ab055e02b431886330c6a26c403984b50962153431886330c7e2404057896100e618cc31886351362135457b82bb096a12c425584a305720ad404489d70fca005c00a88c10f6e41f4030803306922b8c21c8a55085626a2057c2bf0c6218cc31f890110ba032c2b08635136201cc31382bb096a12c425584a3056a022418b87e5015e083c20080190c9225ac019839108a641f446084d715ee16f43b087630efa1d9437b871b067a126c52a831b084210e44d446498b1618d431986310956128c166834913261604032855b145a28fc5148437085226a231fc6330c62217415d84b1056a228c04487e48b17131426586330c6218d44d88073096a12c42a6c4ab079a264c2a684d5063225822a6ca3115720ef457b43f98ab20f1626284c28727062402743638ab22b2c1db85808287033410784010106432c2de41138e4219ea05dc559098502be15782a7022608fc08982af054e156c0578363047502be2ad82af054e02bc0a1823a815f00d425582af057602bc31888ab13e202ec43a879e86c712d4255835306aa14541a0c4cb0985050e1c9814309850826104885910820244402411382260d8c1a083c484130824444808d12810f1625582af057602bc45586330c62217442c88410bae2c6a1c9c2b9055e13340b943638c6618c42ad85130be10d0625584a30875044e25584a3068210ec25582af057602bc3198631096a0ae42ad85f10a22044a1a0c3410c6618c42ad85f2868312ac15782bb015e18c425a82b907f20e4c4a0836300ba456c3d88889011a0d021b1c6310726250425582af057602bc1fc836314c60f14527842914a50f1631a8633096a12ac1b9832d066612f426082eb0b020e2e166835486c700dc31886331292095c22a89410ac20b7c0398627078a2c0c302842b08421de457a864906e61bf4497838b06c50f1621689ef013628b21c9c393078a08c41198a8e87f318cc318885d10b221042eb8393078b2a641168aac8727291c531822f1491044e1a9806102250d064f489f900a22712104c08f011622720abc2330279044e01a863105720abc4f8816f01761e7c01087a68177007400f881880e70abc03984ab057618c431b80bb0162216a05dc341017618fc03986370c6212d4255835502ae044c104898f059a25720abc6310c6e01cc15782b902ae05cc46884b50576006c48f434182ae01cc31b863105720abc01a817311a200844f841e7899e0b6a0abc0bb0c7e18c431b83f90ac20d040ab81e712b9) (ReplayFast.packedGroup 6 0x126c8a186d28e53000c5e846c98d920a72386c29d0daa1b4a384c1c9027e1ace88f86b28e0f0dfc17740f3827603cc06f46fd897642a439687290e2a1d6c38487710f4e0ed2354c5030a0a3daa351c5011f1519261f08429064a149688d83b4833f12ec83f873c83330664151819e862b13fc57342bb89fa1eda0d6c7890d5101060d686350c62192428980410aba16ac0ff831480832b3c3248513100a12d425182bb0a4a1bf41c38333082e01041b0820d1412210450b40418576192428984a3096a201437e83870666105c0d686a30a4a12c41f780410ec62bec49081e90c6e18d43198631219a1ecc11080fb0be212fc27840418dfa128c25a8805070e12c41f780408dfb0aec3248513035a1a8c25884a307de12ac0c48945067a03fc0a481e904421bf420b85ed0986131c26284e5162e0f2c57d83e1219a272c5548a9b07760bdc4a846fd905218cc31882b9055e17bc19884bf12121a161a481728a4b201400289dc8577128c255843905750106020894a8577201435186490a2625f437e8913096a128c1c081ad09620fbc31b86350c6618c415d82a70bea17bc11084bf018a13c434281e901f61ecc29284ff0e0e42a4550470787c22172342c2bb09620ad434246fd8d46242c32446a392321a8a324c649159d1a8e84a8a768c9318d431886a309821bf432486a30a2a1c32324c6a30c6a130431886490dfb16a403e85aa8c9312d440284a30d4614541c089610962128c1f786a30a2a12d440283810c911a8e40284b50956128c38386fd09b60e1c4b787070dfa136c35189e500022862351c635035a18dc38386310dfa07fc2d584bf09de0bc441485af07ae1a8c25584a3086e12d440284db070e24dc3f189130e8d1f8e15782b503be2a9c57e8aeb14222c74536842906ba074447a46fd8dfa1c1c0d683f90c6a18cc25584a3055e0a9c21d823f001629f453a8a87125a290a3d8c1e903911c1e40284b50956128c383838712de1c3645688050f62244c25584a3086e12d41c382af054e08fc38647b18956128c21b84b107de2c7c48a8a108e0f24ac37e82a70962128c1f784ab055e10ec11f87b10016247a324c8bd0dfa002c470452595e20f8456f451d8d02037a106c5250a3a01ca0d6cacf041a425431a86330c6206b4289855d0c9217bc2d585a90442105c0f483d703fe29d48668a7c835b083431a86310e0e130428a85ab03fe06b2383c7070f691d8e00489fe8e0f083426d8707041a4254486472b83d22332383c20d035a136e0ff8944835b12ac2518437096a20141c090950c6e18d45428a7f151a29f453c842906b625e44bd84d7035a22ba106c8ab129a2014453851512720cbc199841711561d8c48c88b3129212c425183ef0c6e18d426d83611412285c1f083b512d61c1c28f874113321cac10687e322ad136e4028939115624644a484a309620fbc4a584b509620c5c26d48b391662c82455c93912c224623f1c7e3097614944554939914e145425184b5100a0e1c48c892b0312053449c85ed066225140a4807922de011a49cc805114e145425184b5070e24640c4814901fe0ae415a8977098524ae0c4895d0299246684a8005139122ce50c836112311ed600280091379136e02086370c6a136c4a780fb0f661ed42c788b2915b002450c48a7900a4254453893912fa244c4568b0115e2298427f842b212d22b63b184b5100a128c1c09095114e24e44be8913123218c42898633095610e42fa822109620fbc02081e9115a0f845508adf09fe42a2456c6370c6a25cc3d9897101f624ac45649198962128c1f786370c6a2c9c5858919008225cc3d9897109ae03ec456497d896a2014251838112c125de073812e921720142898949100a06244a2814d03d2296c110890a914f12d440284a3070212c415a82a7150a2a2453c835b04020fbc020c0410c6a18c4453494f8c6a18c4039898309aa253a4bad095150525860c4894512b301e4027494d8012282a379c5e1222e1bca489c91306b628123b1c5cb1272253428a8762929b24e42e58805096a12ac251894d12b225840a68189070e25be21d833292d718c44bb8361141d25862e5895d855e0a9c11f4959a12a2a2430987ac929b24e42e58763855e0a9c11f87629297002450b48e18956128c2e5843709620fbc48f8a7906b623824a4c009142125160c4810292732014587493789fa140c57546498c6618c432447638956128c2e58437096a20141c0870d06b62a7425584a30b9610dc31888f3149e23a4118851f12811c36386877b0c6618c43b1479f8d361e7a497c4fd161d0c5626184c9098e0c52496c231085a24f4871893e921b29d453e8a4314fe18d431984b5096212ac25182af054e08fc546843b046210b419888e9127a24fc26a90e3124a2a1c18987e3059a15642c040dd83a2037218ac6370c6a12d425882b9056a049418a84f6900b1f6c31886370a1e14f40c78805000e24b23f1c4b509620b3c18940418c6a18c43f190a300811f8e2c785951219136e31b87e3125e136c26b894a925f18dc31a898109b225323aec7410eb91dce3a08772914f229c4bb47e38c6e18d43f1491995b62464593491f925e2a22489c91f12262b4a497ca7707c229f2496c00914ed24ae26b8b06923f0d7c1b08ac692330f845814915894612d401b838716422b4c575891506ba))) (q (q (ReplayFast.packedGroup 6 0x456e072816aa2ab141c31986310bde17c420b8221213d452e0ea80e0a28b42743b1495582aa4572454c6370c6a255445484d712a52a36283870894332a340038a18a28718d431989a50ba224f20cfc19f057544fe15782a7047944e60f4897ca26b140409d512d8c6e18c41b8853aa24b0414891c14f01bd1a86350813e942f1dcc34e49e1942e00044f0475b8eb6421288fc3bb12dd298686f86df07760b2453083aea22f421c377813f0d9a0c9231dc63b027901fe03f804ea22345c438b5105a2ce0b2231fc63f05720ad484e90df06420ec44bc812ea1cb08bc85450d188520ed2416c4291059432e3bd813ca15f42cc0e250a387da0bba850c3ed05d9421628d84baa1031744871507f8e4e1cb4270507d80fe0132783c17721012fc620b82210be52cbe2e79096964f08bc39e429b8a721892067c0cf0e361c64321866500b20a6c0434b2184ce05ba58fc1b70aa506660cc819b03660402145c28b0189087610e8088963b013c0248b0b836a0182496c00317bd21260ba892c826705d40998848961302fc0274b0381d603b40a781cb147d269e11689a69603122c1c04afd85e20bb257bc60522e2452257ac1e902012bc60028b4a95d705d40f4870895c7000c5f848499092040a56fc4c909852b6e3f1813c95a7000c5f94a4984c206c415e49ef8bf217c422d8a4893db27bc4f682bc959716d42704ac780062f2a07cc1f101f12ae61dd856c94ff07c40e245698b6a15a21d2c4cf14fe070416c83a5229d2ab625684b701a6035c1a8802e8d6703b407581cb029e0714359813a837b06f42a94aab80062f3a554c00317d92a9e1cf82ea9543047c07f4a9da272186254dc14f01d603bc54cc21702592a3e215908309761bbc86f891e950f1dbc3904a8587ae0bba53fc4cf0aae07040de80ea94f325ec53bc69f0d6a2102536c37f05d6155c29f4a63876229861788a5b87ae0bb23d8c7b102052956456832494a705d409f4a4f86d626ea12fc5f90bde097c3074a4984ca183a523c2150b89290e0028bce947f04f451cc6b3038d28c611690c2945b07c48684a2980163aca2a2c5b50a891d961788764942b3c1c0028ba89423002c5974a0b89960b62502cc79140700045aa49fd8a160f124fcc12313e307dc08049eb874a154a16ac30913320bac1ab82d50c8127a61cf855285ab131c1eb8335132e0b524f2c32513bb446c1d949d78a160d024e8c8e50be5273e1df83b0878b156c1e24915885624524e4d11b0649271616e89c1876e0eca4dec003171d26ee18282ea8beb0c2417545f38bea13042f949b180162fc24d7c10701bd26b60bc813a93530d6c17249a783e21c224cec67f0539266e1ab80b3009d266618482ec932f0edc4b74995866a0edc16e496b898e25ac25d4993898e44bc16c840308be12e24c7c4070b8925ae84e90df06420cd44b582d4930700045d1497f898e130a4bec1d1038925ee86f909d08561d8c1d98979866a25de1db877c92e707a4082810092e316d42b5496f8eb612ea4b5c3b70761258684190c1210e429c42049518856426a0ecc1d9023a24724a6c1d30389252e26780ee830b06144a4c11b01fd24e61a782dc926f0e7c49b47658eca0baa49bc1c1229d24b60f481029257041406f491f8e420c943b7c3d70edd246621582eb05da0d5c1eb8915864a446c390491388561c8488d8762921b437c344490b832a03fa484c37f05d523860e788a2919b0efc0e989d0915707a4081810102ea041445548bd88561c841168705219a22ce84388af83d204fc0ba8102915b0d5c17548ab8c7604ea3a8c3bd0ea1229e0e888a3a17a071242ec0df027604140ba80fe8683156c1a04841845a20160e3813d03961f8e0a780ee8f6f142c3a547b384b605ba3c4c71f0f1d15162cb84dd0c22151429d477d899e0b723b7c35705dd1db62da83bf0ad51d961ab83208eb7437c1d84753a1ae1c823a8d0ed07611d2e2ad91048e8310ac116832503921ce635b86f48e6710ac192472188560ed2329c0cd0ca51c5606591108cd70fec33546d5914601ca33dc62b0cf51b1e31a912c8b7b18b42de45bb8c5a16ea052c0cb0149029e06580a68c2f18a430b46198c52186202ac0cf00a916e631685b88c0718ac301405b819e016a02bc0cf00ad021e0668086810703340414085819a0212302c62b0c09182631586088c0318ac30046078c56181a2a4c62f0a911b1636a86c48cff1c8433f46b78d8e1ada330c6c70cc119c638a86708cbf1c5432f46f98e961be2355c74b0d551ba63b286e88e231df438846f78efa1bda284c7890a111c3e3c4870e8e631d043a9466f8e8219ba32ec7410cb9192e3ad864a8e5b1dbc39947238eda1d4238ec76d0e61142639c850889771cb425d449b8e46126a38dc71d09351c6638d849a8e2f1c6424d46d18e2e126a14ec6d105391b3e367829c80b3033c02c40bd819202f2351c4fd0d451e9e31a91348d2f096c34b40af819e02ba3b8c2172249018606b806080bf035c02f40ad81a602b202ec0d700b902ae06980aa8153034c05445558c6e15522a9c6370aa5154631b85508ec7141c191408981aa0222307c6330c1d172631a85c88c4b18c431245c78c6a171a2e2c6350b89031606880c48c4718c431146218c62188230fc6310c3d1836319860c8d2b1d9434a473d83921acc09e46d3853a) (ReplayFast.packedGroup 6 0xd400b84e50ced00d60398ae7072213240398315002e04145358241002e0e4426484b500e612f425182b9056a00d402082eb070a05240c48124806b0e4458784c5098e2a5c01a8abd162601cc31984b10956128c2268b1b07962bec21b83bb0852262201ac073062a2c3c54b8017020a0e4426484b50956131c1a884c516262af4293859114d600d431a863109620f7c4af82c121b5164625f84bd0a42147c3f285908a4f005c0828073062a12d42558391098e0d4458784c914d613145898abd152e00d431b863509620f7c4ad82c1079626321efc56507bd00d631b86350c6600d42cb89650a4e258a2cbc4bf097a148428f877b0b23455458d45278aca158c4654391802e0ae415a8391099a04ba1efc68101c10e465838b13002e149c03984cf062a041455e8391097e18d431883df20fd149e33b801689bb10ac1d94315862a2c3a226c6310c6612f425f85f1044217bc20b8073062a445c84143dba2821c6214cc17501fe458200bc01709b22c6a00bcb0f07b62c5c14c807315ce18c425884ab0946172c309801722ca10dc45c8b07098e13141e58b130ac6262a1edc07315ce0c5425f86350c6216a42d583d703d22bec1ed882d16350f6e57d84bf097a18cc31885ef0be2105c110887485330f6c535807315ce2c3c18a84bf097a18d431986310532131c58390c121aa113426e8b170b520f5c57d83b5082e10a42f78b1a89bb136426e444d8c6a18c445f811113b50a661ed8a6b00e62c3c18a86350c6211342628b0705322c5c860875d09b22c6c3098599117e07a408481011505136603984bf097a18cc31884ab094610e42f74299898a01cc18a84bf0c6a18c42d483d715f6265c5838abd0532136228ed0a70389136631b86350c6226344c888b50a3e13644b69075115111361ed8abd161e18dc31a84d1162613dc1788073062a1c94849844d05910f6e26784cd157a2c4c1ed844d87762bea1edc44d07b513763098b1a889b12ac26784b1099a0f2a1edcb0f099e13342648b0707b6113455e86350c62264445a908509b2267a226cb13157a12fc31a8631096212ac26b85b5162e16a41eb83cb15f60eec3ad88b687b713345898073099e13245878b07157a0c5425f86350c620f6c1efc5b5162e16a41eb911f15f50f6e2678abd00e62c3c18a84c9160e1c9438e84dd07230bfc4ed433b828205aa120c14f0a3901ce03984bd048244b45874241959e01cc5878631097a18dc29d83790f6908360598175009d01ce25f86350c624254541908b15f6090458d8a590c6218cc25f84bd0bde17c41108417136e0c6c31a8627096212ac58b844d20ee2a941068073002e149c1938035072211442c883db07be1c7c38b87830dee180419d856121c643722c8c01715f618d431984b109560ed4381870b0eb21adc2cb81c721c6072c58984f909960f32293c04115f612f4177832f05d60f5c19a82cf157a1d4451a420da0ee2a94020820d0a02088420b86370c6a146c293859105de26041eb889e8b232a9402090951506088420b831b0c6e18d4319832711760ed4866870503d2164433686d50206258c4d5809505ce0504228867b12b6233c3c0838f00421be419f48bb954a088431b86350c6616542c781c91236238c4b189ab0d6a03ec0a084510ce222ec4678095034a0954010867b0d4a0562226cafb162e296420b90c121aa0ed4490844d0b2a294e8548aa4889b005c0398417136e189c84190c10cda43541da83b307ae0f6c1ef844d05de0c9c01a83910e2e0254295d1710cf5090657d8519097e12f425584a30b9624bc52c843b085a090454b8041222625a41ab8b170c26237c39382210e7605340ba852a90eb4334552485b8c2621d2120c501026218c425584a3055e0a9c2e5842d046610ec120894110b623a24e8c349065d269618c82ec934305ac016477ba106426c843877b027d267e36f82c8929f0f844b747478b1e1d1a456c175072b1cac54b41a9a19606a41ca8b1a913b058c075488983d225123b0c50b09850e561788ae712ea0bac1ab82fb152e0e540ba872b8a0e18cc318872f097618f484e813f17e20c92211c6330c621cbc860863d21aa04fc5f883b4872b2b9c4ba82f105d60bec54b850705da0f5c3198631020607a45528afb2152430411090d513a10bee25a84a30fb6144c17d8b0f070a0cf45528103062a1caa17ec63d027d0bee25a84a30fb606241c241a9835218dc3198ae705f60bf48b289a085fb172c21e42fb95ce140c0d480730b9e0bec54b82fd07ea2c3c3098b1715f61cbc35b8aa50b9e174431a86332102071c58981cb0ab2160a17ec5cb0c6e18d425584a3086e267a17dc5cf0ba2140c31b8631165e1cbc84183570c7a445c09f8889161d06a657382f1134a432454b89b70a060e5431384bb213a294c19a84510ec22c3c44e81a90a921d3417d8acf05b22af417e871f084629523b0c503096a128c28c88ad0ec20e04597894e915b140c456832522cb10a457d4a538a0612ec84e872f0c7a1904529835705d61d82864c0410a060bb41eb90c121aa434457d43f587ea1f6c0c790c91505294e28186370c620c843b183570ef6294c2a049a589aa269457350cb959e0bee17d89da934b172c31a86330956128c57d84370852269244ec5030e5e420c31e86ef219618dc318813b113a0c928b1c7230e49)) (q (ReplayFast.packedGroup 6 0x22de8888604916b10a41d9489f84b2227a456c50f029122a628a86c702920a0444fc1b3047902c623380b0911f118c058487581de085c075459b8766166c4b8486582c6227410b80ee87530ea42aa4863832a040a42cc45f0481211e075826101d920a61cd8384900f0584883826301dd1fa624586228537122c14d47e589da04ba3f1c2f505911f6e0c4850f0d7b1af419e47b587c224523d8c26904791eb60a6825b02911e7e0be81c101fd1dee2878542855f10141574761846e052a3aec347060e09023adc5150e57053435ec0ff029209fc10986bc8dab053435e81488d8f14540a546bd8372096c11e46bb87661984385469b81ae034433bc189008d195e87583b28c6f00140058ba68c6b0e7c29a81b70aa918ce0c581028c630ea42a845af8a0a43922c8c53d0a8624dc07f457184ce02b2297c061036a0522203c4070b8d126624a8497093217441398af68a4f087c36344b988aa45c4887913d0c0e02941198158882b122414485a70c41102620a84090b5d12d629785528963453c2a984ab8c1a142c251c3c50c1d0fd63e788a100ca201a1efc57104ca130c285860c87070524140814a857b00cc01781bb00bd048e09181f90201005e00b8a48856b005c4c942af802e1aea153c0170cad091600b83828487005c8a94241802e12e211ec01705790796121829f0489078e0f282a903c506a61f082e480830d248024017847a29ac1208aa5008206a45879077152e005c86090832152429c84381e9038e128c0e587e3027108f61208aa5008206a45879077047a0a9c2ad90b684832a940208a97045a29620d4c23d21f606a42888240808342541578a7d0082282400089d4855f08f400b91270aba0abc84a8a8900822782157c23d002e449c2ad82af1625010600b81a9047a449c020851107bd0abe00b81a9047a449c288909500820abc53a82b507bf0cf41b985ed22250ad615789ff0002272a157c5270c6608f431882af044217cc20b81a90a22052c0a7909507661c0438590b90e461adc54183df038a25c40f48b07020220a408280dd14d50abe11e8017224e156c31b8631096212ac15a82af07ea0f3c0f083df146a071c1df90a711f223dc28d90c087bf074c51a42a7835208f428886330c620abc153823b0be108f60d48677098208f4867824186f244b41ef423d896a0abc153823d0481159e20b83570665128e0ba810322c1090658d84a3096a090454b44a38d362bec58d892f096a19dc31a8633055e0a9c2c88559047a2a5c5528b13045e159c25a8a97163619dc2c88aa5045e2bec2ac8b13055e0a9c11e84ab0946173c871843b228519fe33f86bc8acf251c31a863121521cbc0f486b70b5e071c1eb856712dd16465878b1b0c262c5a25ac6d5163601042c8892f15062bec25d90df000e283c02081a906e612d488946d58cee130436a8103120e03fa384c07311351c0e046883e8dab0624507800113b519de0d480170cee1b3628a84c28cef06a400b86770a1a130a33bca97163644fc552822f0cee1a6e52c8b1b0c6212ac2518afb087623fa33bca9716362c3c89f8aa5045e005c26185050c6a18c43098b170b5607a40e486b1210e04fc0d486370c662164290832b1286173c474463f845e2062313c8d711b2173c46a46018ada0ecc2cdd0df0ea9166635b81c68b2f231c16445918352143489644d9882e0dcc19944b585de105c873442380be00b21e5c3bf21b10e5623e827d22b10e4613e861886c7074c85743158aba449a17dc847111e022c49342998fd221940478862835306a457d41df82ea1ec20d4cae70352077c18a84bb21be1c8452c41df92ea136458d8ae70c6e18c487d850b0fb60d5c456853c83530f2c26c8b1b15ce005c1eb82ef06ae06a42ad91270ec22a5c17d91610e5506a61e583d705de0d5c0d48a6b0532136458d8ae70c6e18c415a82af16260d8c285853d02ea2a940ef81d107221f6c1ca4391962e18d415a82a704021a6c3d6858f11cd0d8e5898975035229ac18a90c1214e12d41e583d705de128c1c282fb152e251489c8aa485f72b9c18a84d91636420c37783cb07ae0bbc1ab86330c621cac1928175082e040c2f981e90442294a0d4c4d916362b9c00b86350c6612c42558aa503522c4c2ad87b70b02449c18a83cd152e29e452c41a985322c5c26c8b1b07962b9c0d483d705de0bb41ab82f112ea20a458385b505f62a5c283872b0e4e05d439680ff020a13820d4c97505322c5c573801710522c1c0d485b506c61c9c28383150fb62a5a1b1c72d0eb213844b9859a8533136458d83cb15ce005c31a86310722157457d8315161e449c2d48a9707ae2a941b18b13097625bc21183bb0d9a0a6431f8abc87eb0fd45874363802e18d431983628a4f0efc51a44d991e62b9c2818afb15ce0f2c84184bb0dde113686f832506ae439c177443d87ae44041774437846604fa1efc7b5159d0f2e4ed8005159d0e4600b82b98aba1d82039c93f0116215a01ac22f0e11005e0398ae7006a12f431b8631002e14f415c818f0fb6136450c40358572172c01a895d002e1f6c15a82a7072208043cf4391897e0ae44b4804086a310bc11990fc85732a5c28384bd0c6218dc00b853b06ae12fc29e817522aa2c6c1209165213d09061178aa4806b01cc21e40178482005c258803509ca12d426783188483) (ReplayFast.packedGroup 6 0x21ea112c0d101a603543df808d0f9107ce14a8297084e107406880c701a612dc15b840109d21c7c269874d229e1524441808d1075033e2e584a5054a01543118519095a0ab430680d701a2031c25b82b701aa033c8a7861b044a22043d7893f0fbe24f449d862b04ae083c20081af073207cc3f0890f0e1a02d4115c0af0136020a112c0d701a2031c112822b0b1e022c44c889b0f46176444b461b81ae031c06980d51072215c42a879d0f8a214c112822b0bb318ac10781af07321c340f9c74f0a91033e2e584a5054a0154310858d0c4612b4156860d01a2034c26980cf0462089411585d903e62154045889883e7163c2c680d7018e034c316820f080216ec3af87670ed6451c2c2870d0c3613a4313808b08f611dc3ce884b10a207cc0d185390b4e206a313c51901ae03443d189970346225c29988688c37146406b80d10bfa022c3d18997071a225c29888908bfb146406b80d30f3a265c1c688530a62212a2ecc233095a0ab42e5860d01a2034c2e788570bfa2c4454a850f07f1173e04584551135163e06880d301aa1f3404587c489d318b4107840107b616ea067c51901ae034406380d301aa22043d7893f10721f7c49e862b08aa083c20085bb0ece1da42c28997127614c4494847b071a1c7a02ac4ad055a172c30680d701a2031c06984b7056e035410486290bb2173c44087af127e20e43ef847d08aa26742c781a7035e06ac0d186d71276229431381bd229e13a42758535127a24944948401002a0e5c01e871b019e190c04d80548b1f034c41c84ad055a172c306893f08aa095c068888108fa09f406a87df01ae1ebc31480c7096e0adc85b829d0e1a1e4430d858d217a24ec8a7858f127a139c492839707fe1b4a2c7c0d3107212b415685cb0c1a24fc22a85cd01a2220423e80d50fbe035c3d78629018e163c20089350e3e0e5c1c689250e8e24a41738acca17b031c386874f01aa1f7c06b87af09660acc1cc89970da6134c20085c7127942de068888108fa09f406a87df01ae1ebc31484b30566031c1058203041e081c4528903127a23b4540893b073242dc2e3821b0b1a168c499861b126a0fc43c450b789a613b42a589250e9a0ffc38f4a81896e0adc274914e933b12b415685cb0c1a034406982090bb2173c41c893f08aa095c440847d04fa03543ef80d70f5e18a425280c7096e0adc28c8553127614840d783990a3e189c494899d15020e041c280370caa0fdc1ff893505ce24924cec0d50fbe035c3d780d11102031c15b82a5032e066c01b899d120603ec452801304161b3e02c86430d9d2a0625682ad0b9618342ec85cf096e0adc28c85531276147c30984ad055a172c30685d90b9e24a425b84a5216e0e1c0c48acd00162a024cec203133a02f285bc0d1056e0a9406a8373033a2c54384c3ed03fe02022ecc0d101a617642e887088b9f034406985cf0e071c0c44349a782ee269a122c34913a20cc44b1824505b1427e1f089cea12b13fc118842f11b6184c379508b931209024d0c2b7055a034c06b89a0a10b06c40b9508185d60bbc83ac2f107ae25d26aed0751aba0ef4756507788ba15c283ac3bb077e354a5f8c15501bd269657b89a4965f0864207c40f01112c6e0c480fe962f18844fe862496271454197421b843615e42e441bb83760182587c3c707920902583c50f031e053257dc1ff10c52bde176839d05dd2b9e198839b06652b3e04781c6957b0ef4552c2c90dba435452c4a97877625c20c6c501097505fe0c6817f04792a261a4832c9507073c53ec0e3038e053c53ac2210295097e288825e94d70c1c16d4a59877a0eca52ac50d0665294e0aa90c501c619743434a498766442c2ef44f38612131c279453b8c3a14ea51ac221038d14fe0c5853e90b713f442d4a1981ae03441b98048941f073c85e81c69413073c85549ff8b7e160a4f0c6650ce5276e12b860493ab267c35a49cb80ca0ec202ec3a100b926de10b821102011cd61e087349357197c36f806f00230044164473585fe16d4164873509c105c621683b482db05b41558170932f06bc1cc854a80ef083c200808500ee01624c9c03b04f202f24c8c213036603ec096498d841e16e24c5c42d07652626205840305d905a624e84a90709059e0b38169047926061dd8975876225b687582c892d30db41be895f0482259618382ec8e6b1b7c39a496386e60cba4afc2e7119e0b6422f81e68a830bbc29f85410a1610522aac3a9154e155231ac557154e453a18cc2eb05de101418c41b7836e18d41d482ea92bb14341bc832e92b707ec08149478cc21b822a8c39f0aa1250e08082870422005a49bc4cf01d924be0b1814a924f0a3c24780c49243052c0a6816102ba061c11e4215823e0854080489f82822a820dac16303690e0e1cf8635029205748a741b58292052c1c1889e80bb06d4021805c8bd712741aa4483890617ac310491b8a2a241e146828502991046208840d03cd23fe28a828704fe0532479c28d053523a62f985f90ab6183a454c4cf0a2a21d407780eb0296096445448e789160a2431048e38a2a231e463832e91b3150c0db914e91af11fc12084050806079a467c2a7090e079c2018240918f133c3be833105b2102c2408457073a090245fc515065e444c45dc2eb05de0abe23f82ae913f058c44e8865113e03ba45cc42913c9)))) (q (q (q (ReplayFast.packedGroup 6 0x8241cc847d0526183c2e2852700e61634492845507fe0e52149c0d50fbe034c41c80d11102031c2b085790aee24cc039844f07f622da093c08701a2220402a80d3055a12dc25682b70c5e18a431589b91276082403985e50946453a067c08708ea0a5c06780d50fbe034c41c80d70f5e03444408055018e0ab4256829d229219a48b88293114a004c3358933024e183c039849188aa19ea149c08708ea0a5c0678055052511d6068888101a609f413a8209037a240a14bc0d3010e20e40688881055a12b4127825711da1684039429381aa1f7c069883901ae1ebc06888810966031c14e91490cd245c413889250a4e049c49983fb00ca020a138c66902860ffc20e41278ac215d403984550c09033e06b87af035606bc4528a811275021e02a80d701a2031c069858f019e022c12587a3010e124424b849507f60fdc1ff8401112622544468899024e075c104827105261c340d581af10c2109c44b429389660344105820710c221bc2bc852684e312cc15980d10f221e1430b858d0b8a15842ba854883af12cc25282b3054a167c2e38b170b89049e06880d304da09cc43981bd0411021e06880cf0116035c3d1824b0b1e015415980c701a60ab40938861002606ac10581d704120a4c44b862f073209c41368873037a226426b8087040a016c031865110de450434a85bd023215843274087841606ac00980d101a60ab415b80190036026c14c808702e6199c06c867d023109c610581ab00260a7414b814304e10a4e06b80d10f46031c25b82b70aa614c423c8891009a21a41c686cb04de26cc36741d78b1e082c06b80d101161e8c0d580130496031c25b82b70c5209cc14b870d053a026c3c8814300b6124c1cc8619112e14642a9412781a2033c04580d70f46163c02a80c701a60ab425681d7024e0a4c101820f040e21cc44c886f1502225c1cc81bd041214cc2c685a3112a11d430b878f0e3e173c2d0c5770c1d14ce06880d3011606f410480d70f460e6412584b30566031c35385c7148e173c44d85f309a6158459286050f021e0c2c2871f0c2a265a0dec4b3094a0acc15285a10b8e2c5c5234127819e022c068805501a606f4137826d04e621a4439820901f6049c29985ff05660a9410045ff8c3a2c62299c4a5056e0a94299412781f60acc15684ad056e183430785e5035a049a299c6250c46065c2ae84b58a2617da23cc4b7056e14cc2a941bd819e022c0eb80d701a21e8c02a80c701a60ab425b84ad056e06f40d181af10d2225c25a8553084e146429a8533111a224410488e9072e11e430686190b9e1e222a4c605113506f6067808b01a206f4437858f01ae1e8c06381d7049619cc332870d0f0a0ab425685490c1e15fc2fe8892837b031c067808b03ae092c33986650b1e018c0de80868bfb019400680868a93033c045805501a2173c33d889a884f12dc15b84eb229d107600a839705f7021c138c09b00b5075e068862f0c5a225c5408898837b033c068808b0b1e035c00687a2819f163c15980d701a2031c06982ad095a0adc3fe879d04e2033c42b860f0ac206f42bb8575104e213c123820700ce0fec4da829710162a0442981af0ce6199435c808703ae005406c87e510890a5e00981ab13c2021a0dec4ad055a034c06788570c1a183c2ad80d10ffa09c42c784b7056e21541078401037a453c42982970bca0bec12388270afa130a17dc0d301ae1e741cc81af0802083c3168561094a031c152870d0ed61d3c4c6858d0c4a14642a441278e96049a14bc0d301ae1e7415b84b7019e215c2c78855041e10040de914f10a606bc31684ad055a1834307855b01a21ff41388055018e17e410484fb0a22144c23e8a9504461c343c886190a3e425c57241bd81a6215431684ad055a1834307855b0ac203443fe827101ae1e7406384b7056e134c4fe84c50b7a154c3b58853035e1c341248247102a209c0d685f90a26456c27841ad894a0a942f283f9162d033e06880d30ffa09c406b879d0b1e12dc2fd824d019e215414b85f305f6134c0d681a7034606bc40a881f10a614cc0de41ad8bf617cc200820f0c56034c06b879d01a21ff425280c7054a1c34364876b0dfe1d3c0d685bb0b1a189428c85fd221a214c29885331096207c23d803d06ca002c0bd42fb8bf6083c20082970be618ac06980d70f3a129406384b7056e0a948a78853035e0e64386876b05f616ec886858d0a32189217dc78501a60adc25b914f10a617ec02a80d1095a135442286030c0e16d42b18451162a213c17d855d059a44ac2fb429780aa2c62067c5fb00aa033c0f9c5f31631033e2fd84b3094a0acc15280cf0c4a18842e2850b0ab617da067c0d101aa07ca02ac4a501a20a9406a85cb00aa188406781f38b42167c04040cf80aa12b415685cb0c1a034406980cf03e6024404785d7100507ce2e584a5054a18842c6862301ae034c31381f3083a0a5c046879907320e3441d8531106510761128401041e12b415685cb0c1a186c3158427083a035c06380d3096e0adc274871f09a61da48a785b90bfe1b4c2ec808d0f3206bc41d45d981ae03443d081af110507ce2e58225094a0a9431185190c4216342ec81f28c4f03440698885011a20f230dc0d101a61c0a2ecc0d701a60a5c04682790f3220741cc853310750a5e06b80d10f420e641c688830a62) (ReplayFast.packedGroup 6 0x12c428c820910ce186c13d81a304ae2a7201fc073044a01343138401041e02e406880d300761fc422580d70f42015406384b7056e00fc10484710e3e126c3c787e1121e015c2a985190c320a5420e80cf10ee004c213885e80af01cc112804d0c4e100406380d101a600ec3f8844b017200fc104847102d500fe0398225009a189c200820f01720344069803b0fe2112c06b87a1018e12dc15b80b7093600fc2a98116807f02e40398225009a189c20080d101a600ec3f8844b018e02dc24d890f0fc21c7c3b4820f01ae1e8425b82b7024e21ec0cb914f08f2134c05088670b7a186c0d1803f0ac6107402b887d016a21da0cbc0d1007602e40398225009a189c20080d30fe2112c06380b702d7126c10780d7022e1e82093c0b900e60894026862708020344069803b0fe2112c06380b70936083c06b87a1010e045e2ec800d019f243c3f082fa816f01cc026862701a2034c01d87f10896089402a846d084a1084237887f10f6021c44180b7019e045c58c80e58c3a039208bc0d105ce0dc443b84d515c1039625984a507dd033e20080d101a61fc425282ad095a0a9431286230b1a169456e85110bee130c307857d0ac215ec435898d10fa018c8b640b780760344039846f10f6021c2ec846d10fe089402686270802083c06b87a101a61fc425282ad096e12b415284d3016e1894311858d0b4a16ec3b4827110ee0b9c580851107f2183c2fb40b789a600ec068888300e6034c3f8844b01ae1e8402a85190142265c30d852b0e89021e25b82b70a62154a026c0b901a200ec03980d3010e02dc026846d08e221fc0eb82088173034401d805501a60ab425b84ad056e18bc314862b1372220c1048887229e06b430740b781a200ec06987f100e6089402a84b305660fec1fb83ff10fa21fc43b81d70412020c2ec80b5016e171c2e4821b0b4615d443588710c360944031820704ee1c5205bc0830bb2034444181d7010e035c3d084a5055a12dc25682b7054a134c276885f0026082c02d865102861a543a681170a9603c428c85210a3e219c43d819705ce0e0428a88e913c502d606880d70f42034c3f884b7095a006400e838b10f1020e25b82b70105021e06880d70f4212dc15b8399072e220c43b808389ce453a026c07301a2034c01d87f10896031c38f849b0f06243c03980d101a600ec3f8844b044a015415684ad009a1584307867b0c35013606880d70f42034c3f882ad095a276c443860f0aea15dc43e886b040e17f201dc073044a035c06880c701a60ab4256808d08e61e6401d82090c52013441d83990106183430788e90ac2144404386270aea15dc41a8821088a0fec0338717144e44ec21583c2810f12b415680830c1a00ec4748511097a183c2b080d701a601cc0468799009a20ec1cc80d1041218a42398225096e083c20080b501721354417808701a601cc046804d107611cc068803b041218a406b8799073212b415680830c1a23a411284010a262a5427d8055018e1c7c3c7872f016e18f4290813e8173031c57085bd08360f6a05ac5b301ae034c3cc883b0732031c25b84ad09a613bc2de87690e3e021e22384451062424441a4083807601540f94077855a12b428588e8809b00ec02a84b7056e154c8a780a103e500ee06b80d300e602343cc80d1096e0adc03b883b0aa611e4298881d009a00ec506407780e6034406a8077010602d4313408381ae034c0468799103a0e643178473044a031c20080830da22ac44c9408381a60ab42568449107e021c306407780ee01cc04684a501a60a9404186250c4616342ae80b90c4e033c224883f010f179404340cf80e60894200820f01ae034c0468799073206bc317807708e6031c15684ad056e13a4369871f09ae1da440485b90ac2183c30d85f7101e0944289915b104102e606880d5016b06f40eb80808107035c069808d0f320e643178473044a031c28c85370a7220cc01e80870106189c0eb883707ee1952041c4010105021e06982ad095a1124222883f106a15bc307408381ae034c3cc8399035e18bc25980c7096e1c7c368874d2206152c1b284d309aa0b7c18b882e80ef035c0698073011a1e6411280d1052a09f405a827904ea082440e882b08f206f441d86270732003403b407381a2034c0438881010624ec039827d04f2082423c88d480e7034c043883901a2220425b82b7010624ec2a9914f014201cc12b84550a3203543ef80cf127a1004107812701ae1ebc02a80c70172082423e86190f1e1e4438f870d071a068c494853511a902e625b82b70aa6035c3d780d11102031c23c853111aa24a40d1847b071a1b4a05bc47d0721028615684ad0955020e06a80870fbe033c49e8401041e049c069883901ae1ebc0688881018e0ab425682b7035e0e6405c80730c1a183c2ad80b70106093c129809d014223b446482050afa004c45280e5224e05aa05bc0d50fbe035c3d780d11102034c13e80b504f209d4104807711aa240c0d6801313222292041c0b7073206bc369829d013e19a404140b7835e02da05cc1af0802083c12b8293016f02e405b829d028619a4115429384ae11541cc81af0802083c369849b016a1f84057809b0ca5033e093808701aa1f7c069883901ae1ebc068888100aa12cc15980c7055a12b414b80cf0416080c10388a5120623b454081bd1276)) (q (ReplayFast.packedGroup 6 0x427c67c44ed85ee0bd45a344e589d233cc27682c911de1b8427286b7097113b617b8b4889d307440ea8c7e89cf10ac11690e089c710ac19144d78d121ad426ac0e1020a12e657a81c4892f12f41998ae7092e0e42258c4bd0e021c2c85c84ab8d6e2a0a251c42b0a0e436224dc4bb0dbe126a1f3c4bf03fe187410d81010b560f9c271821f0b91126e25e841d0795126630e8390892f122c1c3449585ee0b22249c46f05d90c3618683e505d9120e0058d0a883b105c20e447b88ae117c19844798856296223ac507064911ce688850719c10ebe2b383ae87a712ec36f846f07a511c645d833288df0f5c4b74461a1721ab48584445999a000c5a443d395fa0b221e8c3d3094e0f42220c9dd064510fe214850321b1109e08482f50b2d10962d985ac883b43d41984391897e12f41c88330832f05940cb441b846210b486643fb869609021fbc43b00290f7e0e883db846210b487043d586e20f0e17582ef065e0e5e1578332872b32141e08d1e87230d2c12f438d897a0c0a1c5c49f08750e061978333066a105c877436587760ef46464303a1b21d2417fc417066a0cc217dc3c103aa430439787490cba1a2c19a829d80e2457414dc0990303053c019415f82be06040a44299899e25a214bc24b09710a5628286a08527141c3a041a388be068a13dc0cd09d109de267895e84e70c143ae42718e56040a137c62d0ca5049e1cd812684a7061c07f4251837614ba127c75b0205091e0be8948825711544ed412982560ac4094422b8a1e14fa111c50b0a7508763ed8862843715742d8420983161dea102c515066107ce206821a83af0a1424141c38a2a05320dec413043906be26782d8835b0cd419741ab85fe0b220d1c3cd095e0d520cfc26908c218320cbc5130ec105ae672818b1a59050e0028009099e2ce2093c4a9095e0e7416c82d709960f3a08cc441093a10fa08bc1ff0205039622a8608819f022c41340c782aa43c205cc5f70be6157414d40b78a023c1a05ac6c50f0902be2f1897e814313f40cf4087845e05d440c408393ce01444e14015802a295a03bc05113ed01ce01c89f680b711242eb84308027004c4e14057898a16fc2774055831603fa026c525064500fe0f890ae807710a484d401589660acc06b80d1018e034c15684ad01aa0154039803b0122023c3dc8795002a1ffc31781af073200fc026851900ae082403b82730c1a1864401878b0f1a1e1c224824d22e2161436886050a9610042b084d30b92200202bc04d0a3200fc06980730076024406b80d1011e1e5400a87ff073218bc06382ad095a015c02d89970e9a1c7c224844510061fe4306860f0bca15ba02dc07300760244047804d007e034c06880150ffe01542ff84d300ae034c06b80d10f2a0e640d7862f01aa1ee425982b30b8e200410784d50fe6016c06980d701a21e5406a800d0f71016e06980d701a21e5406a87b9018e12dc25680850cce1994321871900b6111c22280190fea0e2c3fc404d80aa0ab4256804d0c1e07cc069807300760244068808f095a0ab43078803049a112401f80d70f2a00543ff83990c5e015406380570e2e45c4303405781a6034406a87b907ee10043fd81d71001013601f80d300e600ec04880d701a2023c3ca80150ffe0e640d7862f01aa1ee402a80c70ac201344018449049a18143c1871f07f60fdc20087f90ff620042bc81d70fda08241038498809b00fc06980730076024406b80d1011e1e5400a87ff073206bc31780d50f72031c15684ad0c1a156c02685770afe15f440087f90986449c1078401088a179438f820904e60a741118a94809b12b4156860d007e034c039803b0122035c068808f0f2a00543ff81af0c5e03543dc8055018e12dc15b82a50fda091c103804d041223a413985110a260a7438681430f22186429087eb033600dc057801906a605bc3fa801f0531013606980d10fda12b4156860d01aa1ee42f2856f0ff2019c519403f80e600ec04880d301a2023c06a87b9094a0ab425682a508da11c421284210ff6082401f86250c46169c2d28add0fde144426185f70c1e15ec2be87f90fda019c0e18a20807f034c039803b011e024406882ad095a00fc126824710061fb4307857d07bd00fe01d80730122023c06880d308e2082423787f70a721fac137851901aa1ee423687fb03ae200410780d70f2a00543ff8399035e0154063910d09aa1fcc17380e5082a2b5c081800b15150056039803b011e024406880d3096e0adc2a9801508e211bc10485310fed0056039803b0122023c026803f01a2034c25b82b70aa6453c0508803049a112431584d301ae1e5406a87b900aa12cc15980c70e3e1c643c186990dd218142b080570fe6005418182bf010620042e289e30c3a17ca041c56101a2034c25984ad0ac60f543fc40578ac2034406984b7056e154c8a780a11006134c06b879501aa1ee415982ad0106109c40087e70aca004c0d581190c9e1fb2026c0d101aa034c3dc83ff08021fcc0418800807f00ec06880730122023c06984b7056e154c8a780a110060934315851901ae1e5406a87b900aa031c249838d072e1fdc3f980870a6a020c10487eb100209cc0d1820f153900ee039805501ae034406380d3055a12dc25682b7044a00ec3f887a101720134313820f007e124c1cc838d110621ec2a980870a6a) (ReplayFast.packedGroup 6 0x19ce00580090ce61c44780866b1a091c0e00487028da3135c773444b990219ac6b242f981b21c5426581e31a8a38540e7831b097a1a540af84b10eae1cbc32f872b077e0ecc1d8806f00e215b42b5841707b20f74066844b0c56174c107833108620b4c16787130e1e23bc48786d105f20212395c4cb1cb91c6e3bc870f08611c664cf85a68e2b35147188e150e230ef425e869509621076370841d14b11c361dd8d848e07002c339c67319111bfe0c581168dd3062c222814901fe06e40b946d7812e19c435a46d38d6a071a367c1d30a911b2e17a8e53045a371c29fc3c10a7d1b160f488628bb700145cf453f83a614fa2ecc68b0add169e0e883948adf073c0704499897e17042d44027804e17fa1cac6890d6a1762020c6950e5d009e01385a7099a133c0208da51c623e748028f51077e074c11690e107b6071c20b90090d6a429c86f90c1213e086c24c90068697000c5f240418b4e133c266802705be12f40b1892f029208841a583950ade441c01980411b4a38c47ce83bf03a6176c870841706660e44021848b0a720e1a35ecd090cd63c0a1a5c34b0662117401945a78b4e009c30146b9811e01c234ac4bd09571a2c25544978cd6125a31ccab70c723bfa2edc04120120efc1ed45c79eb238dc1168fa28b4f0d242d3449780163c0210dcf510a02400a0cbc1cf09ad057e35a8689097a2a0a02dc15f0316040c10980fe805706fc30a402780560ef4013831b05be16941ab8695032e0bd416484ed0db21b8436e86df0012002c00286e30cc21adc39884bb05ca06a41eb83d907ba086c24b865303a601c403781c7038a2ae41018085011e016c3888662892f105c26684970a6634c42168ca484370de467981d300e2071c0e285db011e07a4654821b1955065e34a802b0b4a0ef401384c9097a002424d86b91a42418c27e850120ce3e040b18149032e171a35cc4c90d4f0de46904695804e13340028c188c5313342649064805718a40138617099a00aa314c009004e18a417a867b0776002c00282c90dbe12ec59b83791ada28cc6eb86390a02360233dc4cd1bb118a601386198992373a306c4cd1cb9009e16f8009004d14c6116813c871b040457580fe868b07e408140278c1a009c25e8597071a1314314853106661a5430c8417066a0b1c37086dd0dbe1a2c35b90d509760ed41eb83e100160d1433d84350d431a8c34cd06d0a0a3e1234ac5a51b2514c631484c5066a0d5c1bb8619058e1b6437090930dc61a2c35b82e503520f5c0058725068b12fc329867b13420d1434a85011f1214c47734695897e41ac2988f268cf712f454186739ada19ae34d86388caf2c1431c8f1e8ca7193c328cfcf0a023cfa327caa31dea18e625e862f83121af44a2462986f21694313c00516cd186617b82f518210e362cb860d066a009c30c800517a2305c60c83bb03a20e3416585010dc22efc30dc68b0d6e176230cc00506f2185c2d28b6a8a631704298461787760e0230ac0ff020607dc097460d8b4e17fe0028c068b4f169c26585ff0c0700145f045ff8b4e131425e8331082e001460882f5157a2d9a2f1c3bd16a9169e2cb8005097a30642d38b668b2f00145cb43659d52131c766402b800a2daa013cd0b0056132c25e80270b2e340401584bd004e0cd42cb8cb7098a33bc68c86eb0dc21a2c35b85e3039e3222015c365097a009c1a480051681009e197802b0742017c15e82ab004d17f60ff81008bc703840e28105021207a40808ccc8bb312f453e4597866a132c68284c51972165c37086b7001633cc64483bd039e232c0e289731999165e3758597059500ae018802f04ce00aa292c3bd0a49173e486914a8b930ef416445c78086163a2e2c947059516f60848111175116ee27e902a8b7340ac2808f608b6312f430e88d90445169e1df8331082e0ecc380865921720a760ea829c8b4b0ef41c0c4bd0701168e21583ca8b430efc4b7459f8c721c022cbc3bd190d00ae056802b0b2d009e05680270b2f1174198458f805a00c423380ac8b1b1b7c84e8765058d161636f90df0aff298c164457d868a09041b3832e88470dbc1a2436583c60d921fdc0d301ae00b2130c26304c20fec155826304c2108a220c42b088115ee254838687a7098412c86c686cb0d941e945778a021cba2bac28d0b550fee01983a70059057e25e84450316057c081814d04fe08f21a2c34507f50e561a2832f074200bc2b8803086cb0d941ca40cf8aea033c3f6808f10dd033e04880ce8aeb2084476808d10d515be12e80ac8acf08b439790a90c7a22ba2b2c22d2169158e2998d248a971d5c4b84549845a071a29fc9d5038d14ee890823b0502040a29bc6e1059114ce27e8d2a8a6307fc2d6452f86b64252295c0050109147607084f78a3a1a1a274c28d0c45139604c8032888b062c3d643d3888a13941e98d1a89ab053c11086c687a70f4c69344b98d161adc26a43d399720afc26884bd09720f4c5068d1109fe141c6928ce1031609c225cc4e909ee1b8434586b701c2041425c8cf289ef13a427b452783a2135227bc4bd05960b2419a82f106620cbc20b837106ce2984344875501c215ac08285b301fe2c7c27b44e589ca346a292c2f509db195c16444e59a4e0afc1e884451972342c27284e909da0b242cb86e10dba041435b90d5020207a40ff81c518fe))) (q (q (ReplayFast.packedGroup 6 0x8c2678e988047028c0118f9c840f081c01180a3004e3e742658fd118ae364c0ea83bf14a63882103c0a30012002c79f864f19e5068e2678e3081b735642678da480b33a642678f9c8047028c011805901b6132426281a2834f119c05541a3822a364c7108e9914a604ae0ea8fd081b704ac05180db022a008c2d28fc905ea0b2436f81438012063467983791f9d04ae06d8023014636446cb82f50e26185c36c86df06ae1b8c005818d001206a46b18d9518fe2bec6cc4115877a0eec6cb40db8146364c06d80a31f910166051805881b70bd4095402381460afc0138023099213141e8805904ba0024005826701360ef40f180db022a39a473d866b1961045625e81d5104a02a479f40db9e8633dc3358ef880b3009c62b4023814612f40d1825d077a050c17a82c90db21b6c37086dd0dc61cb4325866121aa0024005800505a60f64133809b218a01b452c8207082e02141988667066a190c33e80250046069c02c839909be036c08a42d3875e0b92133cdff1c1619ac64c41438012002c79e814319e10976004800b1aee31fc3358d628347028c013800900163104624866b185504ae2b083bd05921b7486a86df057e028c013831b05be12f42d283b114b20f7420b833115ce002c0d183550976110c24e84a708ca119c189884312ae174c09587790e1e10c4047808d1246222c14180c506f2194a0a1c66b1de5028e0a1825d099e028c13384cf099a369480283bf03a613b47184267804e3172051c4bd0286097413384cf099a1324013831b05be0f4416985010a0a1d9c004838106ae0be424d82f50a4a0b2420b86d906622b9c371835505ca110c253846508ce0f74189884312ae026c051871b0c0d126e353906285f3375c1bc8c8885a71c9484982d3077a0b24170896e85a7373c3898dd884cf050c12e84cd004e1d141c08c3118e2126c0048501185e0de4637425d84ba050c31c82f904ce35640f182d31d5a35740e98deb09db08b486281c7096b196435642d39da2074c1df8df3045a0b4c369426789963aa212ec14305f212d426982670702002465c837904ba3b3a25ac2bf09a20be40a18639097a009c25a8ecd05ea0b2427686dd0dbe105c86a84bb0662141419a86051ab112d61de8d5884cf0afc1de8d5d098a355a12ec501031a25bc36f89168287050c264875c815302a412e82670295039e25e80e6889712f4374414385f214240a186c5099e19cc7a8800b099e133425f844b00121af41df81d30e1a43141ed865f0cb21ad43aa8701038a071c4b8856d0ad60ec41d981e9044217ec2d983d7082e16b425a900c8e1b38043358c9a889700242254673804e312c339800b18851b1617c850902860be431c8e8700160be425f870d03c61d34362871f077e074c004874705a643141ed86b50eaa19640e381c512e215b42b58701044207a42fd85b307620ecc1eb84170b5a12d476e47479bca19ac649471f80121d7a386c4cb0d8b0024735866b196518e617c80271879050e3628143099e0024681800b0c71050e0a1866b001639c20a1c1431d4d14263a382bf0eba13341e887650a120bd42a382c91f0e360437081d30cc2431470a4547877a1c32284c2f5099a0afc013831b05be12f43b3838105920d5c1c186d90dbe13b437184bb082e0b941988ae707b20f741aa8443094e119423383131086255c4a980cb0c56095c2e986070ef21e0c28485470e3d1d9e1de83bb1bb11d967c086578016002432b476183a643123afccbd0cd639da3aec2f91d0e1d6e004800b197219ac73946058ac20afc18d82df097a0ef43a88a5907ba105c1988ae703460d5422184a708ca119c189884312ae026c051871b0c091d366a7866b001231e23a3c0270012002c6228c4f0cd630ba3a2c3bd077630ca38ac365099e4002362ce85099e3d3a073c18b0292039c07f42f985f2131436242f985f21c543a3800b0276140400481550dbe1d14362c0d903c60be425e87150e8e002c09d85010012055486f8131004e05b436281cf11c207a43a683bf07622314170847b22a2230a3a6cf2920d2218c69346c59bb2375c6448d6d0d8a229a3a2c4cb0e8a08b450784cb097a375c6e78da519121bac0d6c37903591d166a28e590e8a38c209dc1550e4a420c85c908701c62fc409e813b039e0414116817501fe34d23a3c2f90e2a437c36f80270e8e13142638c71186231741df89668e8f0be438a86df004e1d1c3a6474f921e1e123a6c0d903c6009c2688c71186207441df82d28e8f132c6188c5d0e8a31b2099d083210e30ec116800b027a04fc0998c448e2b1ad4344800b0e2a05545f8874701c6041411681cf039207a40808d6c8e2b002c01387148e8f1a240aa80e3039e351238acc45032e30c2339c66b001230b232bc6571a410be606c86730e2a0be426581e30e56360416983bf1f0d0be6005802705f219cc38a8d81039e002486f86df0cbe03643a38561077e427c0f183d1218a01c41d98c53187e30a4625808d022e1694022886c8e8f1d3462884c50e8d1d360e790c5077a3d423a3cc4d18961d1617a85c88e830b841d8472b83a2073c6c2471580163604368c1cf0da119ce06c86730996078c38a80090e06073c16983bf00161caa169d0df097a0ecc1d8841706620b4c16782e111dd1cae693866b1e511c56265815f0b4e3762389c3bb0fc5) (ReplayFast.packedGroup 6 0x1c0433290930356021238fccdd00022eea38dc0071a351c6632b86f98002301a333c20f010a0cfc37c866685870b0c1d842fd845a42a439780f705f91c560008b6a8dd307fc1f686e921411c4e0038c8a858f0ed487582c68e1f0dfc0c7870700f6013a386c00117311c0e53d83d51e311ba608081bd01011b6e1de849280b729a4739805b1d9d1b6612c81e08daf001c65346d38a024112368c4c9097a06140ca8a6c89db0ce427646cb8a0e1cba293c68b0d6e149a362c3c121891af627f872e8d570f046bf46a78a0e159a1c6c1cf04cf071c1c686ad020a099a33ec1110add0f4e1e989b703b919ee1ec8ee71e4e08b433cc17920f5139619a84e486fb4094262902c86db0df41b682408ce713fc2838f771e2e2be402d90528b1b163425d4657a06e153c68d465399ba036c7b34465839e119231cccc306fe3ba22f8c42b09fe17c230cc6d70391181623c81968c0313fc1af90968bf313fc2838f848be3161486f8a87212d17662158325223629622e9c3571c2a3384215837f14b23e1427f89c88b6313fc233458589fe12ea2bfc50108cd15f61dd849303a2186a2b2c42d21b1155e280856688df11bc383454f897a036a161c3d7082e0bb419882f1066a0b0a211c423086a10cc2be45378d5619e2015c70706fe0654431890b005641f2211c33308460cc2295c4bd08e2135a06dca1901b514961b883d5096e0c6224dc373143222fa24bc37107aa0cbc25684b701a6035c883835489271c2c370857e88f30ef42c24467877a119c17d44718dbe437c17fc2cb05fe0eca233c2f1092501fe383819510c60dfc03f444b80b62ab422543d986e20f5419784ad096e26841aa42d3897a0b4a144c5ad05121fa21b2c3e305d90b4e23d908a81b7258c1b984708047008c06d8fc082bf1b7486a84788047036c71080db00463ed4004800b0c5233cc77a85070cd63cfa099c3bf0765036e0af84cf0266036c7fd415f81b6057c76341a3897e12f42fc85ef046e183a06dc15f0266008c169836501b6133c17c8d591d0e0efc0e984e71be5036e1ec84cd1ea2401428380db0b46068a1ecc2f91cfa37ac283842b0796354a1b2cff1099e3af2111c2230b62153c2ab431383a6139a169c15f0266008c25f84bd05a60c4c26782f91ab23af41df81d31be610ac1ed83cb076618048708ed509fe1c042fd82211d9e1c8c2f889710c3a3b4a189c2d3097e12f47f88ea9099a401406d81a3077e074c21590d907660f6c30090e109fe1c0480485fb0442400c32c87230be224bc86289710c3a317a169c36509921c520afc1330046057c1698e5306263ddc12e903685a70b4c0afc467039e057c24b83bf07b2126c21584e70c0a0eca24dc3d902be119c0e78e150a0e11940058e0487b3119c24b83bf07b2132c0af81cf00463dac72583db045a412c85890b500161ad42808f0f21be411484f83e72091125e1ec84cb02be008c7c390470a0e18a472e43d982be04cc0118e311ea2190c7f8415f88ce073c0af865f0d2a1d5c2588497077e01bc03883b3076215b42b583d9041e1cbc2e984910efe1994295449788ce1a5406c80230e5e125c2658b11208e13fc005906900b63ca224bc0090266125c68244678e0604cc6a28467004636f412e8d8088cf36942658dd888cb1cbc857868b093510c62ec872e85c3429c218425d8a0e1592113c1751335016e02d844a8267097417082f5026611941e081d305921b8436e86df0cc21adc39884bb00e201bc0e381c512e215b42828203044e119c24844659b8e351429b83bb094504ce17082f50266097401183af0b8a0bec28384479d7a133482342e18266097401182f30a0e111c21383c108ca25bc17082fa884f18646ac42fb877a441209dcdef09923922099c1330bfd01ae06580cd00d504ce12e80230c72073c1de84270a4a194c283800b02760bec09946538046193e0028bfa884f073c12e802305ea109c16486df032e12ec2838f0e8a4b149427382068c7309746a28131004618e2321c5070c5118e66de911d0c5310ac25d909721be185e17187208b8b19ec6ac446d9d0e13347c344678ef2451c00581f484bb09741698f7688cb119476344478c5211b213dc3c10e3109762e283bd088e09ec17a82c90dba435452c842b0016002412e427b888e1714233827b1f0213247438e150a12181600590df0da109ee13d875b0992195a233c5c5077a18a423685a509621d0423345a59f0213147c3446d9da2131476640b5816a08d2223c0231ed6002400585a485e740fc2648ebc84f7074c1de86950962119c0af86e10eae427c52c83b105e6197c165856b08da111c13d806e8147028c82845c58e0636022d2cf0f0cd6344229bc0231b79149681f84c5208d14261dd84dc89db1714862449b92e615ba233c3bd0d2a14da0d1c1a31be510c651a8b0685f33aa42658ed0804f074c0e3402385f2008c01384cf1ff5009e01380231d8d0be60118fc1000a0be421880230d96008c232802700462e4a232c4c920a110c60118027075f41542668ec6804f008c7e082f90046009c0aa83af01c61a1c85381c7045a394a1d7c1cf1b8d0e067e484c51fa1009e011802718d50c4e7fd84cb20a90be60118f7700460b4e004800b1e2e19ac68d4267a17215ba12ecca31c2a19ac70242079cb2131472e40a3898a4152011c2070146)) (q (ReplayFast.packedGroup 6 0x136636e800721aa338c26c8a58814b10b405245a593f606d4613458788c60af21fec9611ac1066e1fd8aa1023e0a9415b8a190202066c1b883fc8afb32940008b808a8312a425083a308760cb229fc00119b514e628591568a57062c287827088db1564236452584620722272c00719c50e5e1b98a1905d60bbc13d839709f6135c6c190a31b2a28b46f044d7877a4202268c00718f912c60038c76891b1444894446d8b7e161a1cbca1906e60e5c4b1420b8e0a082c3854337866e0e0222ac16301dd112e289814c888f08b483c4323885e0c8a213ccb700022e4a211c0031775107e381850d1e310ffe1eb8706833f161c0cf858283bf077c09f4395823e0e521fdcaa1023e03b44a180ea802f26dc00b43d58a261d2a1d7c11f03610e5607f818b03610e0628781b4850b0a14312437d836a0cde0b183fa86270dfc0ca854110c506c607680eb108e040407f89b7036205bc1438aad02cd0c0634d862e85e7001c68e42e1800e33ba14bc50d0a490a2e2888422808b1ba408b804521461234145428d80fa18ca13dc50d07a9082e84386b71081081e118853e81cf17ec073413ba18e07c411090af029a072c0ba908f01d9044e11682311d1d039e0e58588814b08c446f4011804600446d88011004638fc01180a500223eaa052c0110046039c1be80a50782074c80d81131ec208b4273838c8227074c1e083950962197c52c850900e2023c1c640e78022008c25e80a5039e039c80d83bd01d214ac23886890d6a15bc0e38109045a3b7a074cf6109ce404a073c0110046039c38884b114b210ac80940e78022008c80d40a58022008c80d80e70636029475a84cd1ec240b4116838c814b008c008901b01ce0c6c1de84bd057e0294266902d07a2074c1798c610152026c412838d01d229d2073c3bd0022008c0738eb5099a404c7b083132059039e0088023014a1334809902d03a613b41798c60814b00440118eb480831ab43918970802301040088d9280830044710811301ce0ef402080d900220afc1c0856103aa02940f183d10db611e4330868b0eaa01c403790c522ba2ae42b5809f013a082c00781a5080202143319171227a0a5c303815911d6172c09881e48227044c000801117a1044e008813b0226039c008820704f633cc08984d301ce0ef402080d9002200ac84085f106ae3d0428385d8808b428c3748045022d09ee269804101b200446768f39005611e40c68fb6840f044c008866b19e5044e0088ef5000e081c08980e700223cfc0868fb484db0fb43834207802204ee2a78cf28227039c0088cf31f6a1c3c2f88fce81cf00447e040a58082452c34586da808300446c980111c4200447e083bd0082420423c8357014a3ed42ec85850a0e3f3c79f837f01ce33cc0038ef4814b00442a7805d99e6016e0008bd080833a64008c0111a8a004402d81cf00820ef436d84790c0a198434586b70d2a1d54035807100de15bc07181c7038a092c10181a504da01741038e150ad615b44aa862d052e452202ec1091c09016e00882bf00820ef436d84792102198435b875500b615840e9894d15720f44038806f00d6071c2b5820f04da100402e80a51c2a04362838466814b16cc0f48011014a04ec1b88e15031a396a052c75500222a5c72f84bf07da16b202ec22108aa093431584bd026205340a5810d00a608d42e585d111f20a3429c87e880a71b0c360866902261b2404280a500a6006402e87aa821b03a40f1405b802218346f940419ca600460868011008209ec0e8805b085615f41dd8a6109ce1a2435a84d701c2071407a8d6084f7010402d83bb021a142438090930022109c0d58b6680b700446e340418022043418d80411b8e17c402d8d810a0e2a3a051c507045a10ac45e83d705de0d5c149884921f9016e06c82bf1bae1c3c6448007089635b2020c5c500230434008822d0a0e42b408680110a0e08b450483af021a004428383bd21020d5c2ec4011821a008c15f805b01b2073c02085610782134400884d31eee09ec30d85a70dc21d5c32f89ab059615ac03783370802083c180841f0109010602d810d00823ddc1de90810c0a174c0038ee68083016c0e780d9021a186c36d80a305c219cc02042e1839e042400380410ade346c27f868705c2414a02dc10d00b60f040e984ed00223ddc7638c6b05e712f40b1892f0442071c35a865f0dbe01c427282ca80b7043423683af077a42042f883ff06fe111c003805b099a039c794410d821a36f42a7810f991200045b3410d821a08b41c6810f077a1b6c23c90810cc21adc3aa81c7039e0bcc1b8818d07ff3b3c2669068871b0f040e981c70d6a1ab432f86df13561c8c862806f00e20b24165856b013e0ffc1c78666821f40dc32b83af039e0364086822d026212f415f83d9038e1ac484380070cf60e342809052821b1c641de86db0cc21a2c35b80110cca11b42d281cf0c0a15bc03590c500e2038c0e38109021e043404e822982b208a453986448ccb004423c87550db61adc33086950e820bca008c4790eaa1b6c35b8661077a074c55c856b07b601bc03881c7041e1004047849114b21dfc38086652126004404247418a9e1b6c34a844700021d042668c188e831b6c34a8b96888f32e42668d2685e70ef422382f303a62ae42b583db00de01c40e3820f0802023c2488a590efe) (ReplayFast.packedGroup 6 0x174c35c87030407073c36d86610d161adc862806b00e201bc2b780e3038e071404e8203034a08b411447039cce043473646b98ba6181403f86b90da732bc0008b8a8d7318140518ebc8ba7174c70184670a0e37f22e9c6051bde04346f3457d8afa35146b6813b1b020b1c008856709f6140435c84c31ab6156c2938dde858f14341b88a55065e105c19a82c68a4f0eec29384928afb36f46c08d6d0146351226cc00719c11076385841c892f44cc87441b1877a0cbc1998335082e06c21eac50112c10b0e28089a682770afc09d84d9092e126c28a85d30afa0b0c33083bd00221b4c3818001182e276427e81b5183a2ccc1ea90c503a63062381cd25141a14cc0da83d5185e1d8469346d3994600045bf457d827615f426c45d382761364233857d8936043a24bc515092d136609d85d309f6036c18d82070afa1b4c26b86db06e21adc38184d9000e13f46738ce903e21d2c4a68ce48e071adc2808007194a28c469746d38afa04ec2e9828d89f6036c146457d82760c6c2e984fb01b61b4c36d84d706e215f45df800119c115f627d85050a0215f47038f33045a1d2c1c68f2e8afb0044276857c8da704ec2e984fb01b61e442e9813b0a02004415f8d6d03360a5c6eb45d388ce00443c542c3877a1c2c37082c314b10c7e3698f6a836343b452c413b827613ec10381b10e061b6c35b831f2092392c0f890c3129a08c4823874b20950c7e36d86b709ae0d5c27d80d90022140c28384ff000e174c39a842b14b21c14377831f06721c641ea874103a629fc3c4cb15036a31ca39ace5b0e1e328a2e9c5d309ad1c0e6de81b1027613fc88e8dd70e1e0a360038c88836304ec27d82070f1e0a340d88f0f06022fec0008d1089db1adc31e822d026f07240e381e90396040c0778175029e04da0d8c4fb00220afc78786a903620ebc824874b020a40fc5fd8735208d0a3609d878f077a004428184ff0e060a347968f2707aa0cdc7948c451c0a074c276428d89fe135c1ab83bd002213ec3c4842b14b21c1438086ef21260c7c164833905e20bb41468b0d036a31ba3c4ca570a56396a381c13b09fe141c28182070f1e004415f8f8b1dce3e247c281b1075e1edc08287891f0e385439a87028f2331f40008b588f1f35b46de84ff223a375c3c6ca330a5510f619c8c448277119c09d43fd885608b4149876f21990c4e84a876f10b504ee10383130e5e1a4c25d90df00220ff46a2843d1b86359c863813b0462144c82543fd87fa00445a9896116b10ff6008878d00060ff23c6c0031a691e2e6a289611b011e2672c903f01463e02189c4670625199e21c801486270c4c10386671a8a375c6ed8dbd014a17446ee83d51bb1199e0788666887b1c84215843c8ccf199c6a24313830a004415f83950c6a0c4c233810e8f0f397c2ec90488f0b073c25c47819e5a13f4793477f89fa2f1a3bdc37109ad1dae25c86bc8ed308bc84188b30b5d1d9e35b86da896b12d403747658eca3dfc27e8f788ecb1414280905e8ebf1d7c7b385031efd1d7e282850720791c6638c8f8a8ebb1414280906c8eb73dcc27e8f6c8d531d1c3548f8a8e9b1d3428184ff20d91d3682584fd20891d1e282850720951d161dd90b10d6e124a3a0ced1162206d4638471996323b540da8c7483bf1ad434f822d03bd1c461188f8a8e072efc0518baa84c309840f046e989fe13f47284673885219cc840444da13a1132294c5290bc10ebe00882bf075d1b760e8860c87bf0eec1ef46d7839e1b6c34586b70ade03d40e246c9839e0ef41ed46c1885210f441643f78bb23c3a103c20707ee12c2332c38d207512c60018c0687ef428417890a306ae081c0088665098615742ac83f701b612c43b3869512da262a34ac0071a5512c606d869509621b5c1de81d30db60b2435b86dd038e43543988a590bae2ae234ac00719550fde3b3869507ee262c1ed87050dde1b0446d81d3208d0fde82583f720e11a567258e610dd23512332c207002213ec26086950d9a199234ac2070d2a428c1ab86c88dd310a455246c989f6119c25d909d1a8a1b066ee88db1b791a5626084fb0022449c332467b80062fea332c66508ce19a617e8d808ba30fdc17889188963036c258450988ce35121fbc3bb12da142217dc2a5095a0ab411f83f6840f19a4008867b008a428c850835705e21a54261855905f63c746b482071e350bee1ab86c106e20bec2e883bd05921b7486a898b1e5917466ba84fd1add0bee17d85d11ae11b0636086c9077a0b2436e90d514b2262c2158f148d9335d42818d668d831b041de85d91e2a3c4c361c1d307b51b066ba8d671ae210b4192911b0a111a5678b84fb0d820bec34a46c189f60bec27d8d751ace10b484b46b98a0214146f14695898213ec00886cd0ccd19ee0228e048ce70d5c4f246698022157426184fb224e19943338467008a3c5a333cd6d0ace3602332cd4508ce394a206c40d0799198e1b990a28caf0ef41814645a2460512317c72f0cc20ef435c90d88c5b1a2c35b8a7c89ab1a2c35b80e309aa071a30dc1cf1636251408281e909ef13dc2b7460d89721cba2e8c3bb060517161b982ee8b673e442ad8f8c8b5337042ad8dc48b4f361424d800719190b1e17582ef05e20f5c1634289851216a2272c37f121600ac18984eb05d513661de8f6d09b20b2c19a896309c9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x443648d61098213ec28184fd1ace35bc0048c7b031e2c1c1bc87ad161208fa260c6fd0a3635ca206c40d098214542c190490b7e40fa206c40d0f123b4a206c55907f2103481f45a58b4a0eec1ed81d31ada1736005809e8b4b027c0058f288a6f169465640a78a6e029a2d4c5050acd146e2ac851b21b1135e2ac84d721b1027e04f85a7821a36c20d0c50f034115fe2ac91148a370edc284d0c101cf429c3b980e7038d135e1db90c10e5e1dcc25c80e781ce177a0d0c633088a062c0d0814c84ff06243d6827e84a70cf40c487ad029208fc0a7892b04a509fe19e8945034309fc11f409f885a043452c90d5013e43040adc5051ec1027e2168a5921aa04340d0810d02b610b452c87050cda004419b8fab013e31820d0c5bb2181056e7d586c91d69027e11890e8813b10b44c582330e0a2924336908721d2025421b813d013e02740d086090d4a056a26ac5050ac90e2e22b838a89a31c944b79093122d124e24990190a0e3d92249c5050a063d6a233c42d0856406220fc35b0bb10f661f0835b12290f06216901887170e2c1e641d7930a2134860809b067e1bec3c184910b9a17544c381d712610ebe1f081710a06435a1c0c00719e50c7637485031cc50b161de870b0dc21cbc52c831d05950436052810d1c42364c1628fb509360172162c3bd00220e047e88589058a3f521c0c42b14b21c0484990b90cb20ef455180110ba20b2c27f833506723f3c62b8381053a3a621cbc4ff0a063f621b8cfd50a223ed2162c5030ce50a56244861e851b10ac38586f5123d081e0038cd48277184c14a4113a1ae2962086c0a5021a364c7e7857f1e7d04360528d9309ae0dc47da8d93021a3cfa052c397058a004410380a50276415c0f881131ca6414c14680a5058a04ec27f871b093640da1cbc2c5014a04ec163c70f0e350b160528f17014a04ec00881131ca6301c162828d000207a44a28d1a858b029409d84fb0602000468d428da1520d8c146413b814a04ec7bb4297882e43a209dc13b014a0b1c1628501052e414a163c13b0226029416382c509f6141c28087651d9239543a5822d072d0b1e09d80a5058e141c57c827b206d0b1e05282c585fa394a09dc0a51e2e029409d8f76852f141c27d80d9014a0afc1ec903684cf073c13341df878225c209dc1130276073c25c81de84cf08b413341df814a394c57c855720a61cbc13d8507206d066e020894c82770294162813b1cde029477180a500220f544b0841f0a0e3c2a09dc13b014a3b1c008819b075d04ee16280a5052e04ec0ef8e8282770a5c16280110226029416384fb0eca04ec261855b08ce2eec000865288cf004411683d5072f0e3482d42c7802202944b08f76852f0b1405282bf052e0b1c74186a71d750b1e03f80a502260b1c3af87b70e3e08b42838664858f00444b0871e858b0294729428d846241542c4905883bf155c764413b89fe141c7bc41139b8e029608980a503be081c09d81cf051a1d9c53f428d839e1b6c26b862d09aa0d5c27d87868277044c05281df0276081c14681f100221b6c35b90c3129a001c1628231058e126c3878ebd0be23b5c2c48eda858f33042c48cbc858b119c00882c51bee37d42c484fd1bf50a366fc84d7000e0d5c65f849b0e1e3b0c35c8ed8822702940ef813b040e1b5c0088ed303e20a3426182c70db61adc51890c3129a3a2c2ad8112858f379c162857f1be90b1626b837f000e324a146c4fb08cd08a628384ff1b05029611481df051a0b146a283970a12124c00384d1014a0b1c6df849b19150b1e38782c71905134628480070022130c09885a9093613442d345098a2a36f21cbc0110be22a3c1cb84fb0926001c284870f1bbe16246f14509991a13462c48c9087fb140c36043978a062a3a146c22903be0a340f88d4507fa146c1cb85090afa35f406d84d08afb140417e43979b7e0e5c389451b9a8a00441638509098635f411685af0e8a16a21fec1f11a8a0ff46c0450989f619a2146c1df040e361c6a582fd051a141c6e141df8afa146c0ef82070c0a073c26b86db06ae18b426a84fb0a1e144c7878f270a123cac84a8f2c8c0b146c09d8e728ba710ac27f90d88b13156c893457d8a3635b2206c5890b0611ec20644938776074431684928a37077c09d82070afa0ef4302851b0e061c64118842d13161c1438591090d6e07240f48633128a174c39a874189fa237239ac70d1975174e30285d31db11c663028ed48e2b33040008b9c8e07146c302813b1bf629042958df50ba713f4233451b8276081c00882bf0a26449c2ad83d103c618141de8a691da209c429581d302fa3b3c26b89e911e6119c47b851b11f116c60008b9a8afb077c6a2878d058a15f46ee80a51bad15f611485270022144c893855b06021c5464642c5840e376a114c13b1ab1080e85385012181077e114857d077a04ec2e981df040639ca0efc5d30b620c6c30282c51d0e0044116838d03be13ec280850509863b6c2ad8ed6858b0ef436f90df14b2262c1d8841707ae0bb417882c5066a0cc42888ed48ba7174c70384670a0237f22e9c6051be516c62e985b10e06073c26b86db06ae1adc0e3822d1dc23ba435cc4ff0bb116c630286b91d0216c474446b98c0a028c2bf8ebe8ba7174c70185b11c0d174e3028df50c0a16c46f742298afa1dec2be83bd0276) (ReplayFast.packedGroup 6 0x2eaa1c5c00b1e55077e0008bb6832f065c26b822d067e0064288800f077a004409bc4710d3e1ad409b419780220064288833f2252003c26b83bd021a40bc0cb8a9107f63d7c23887550716077c7b1438b803214443a5800e832f0434008838b00220434812824700321444894902f077a11c43aa8197205a077e0e981de832f07645668921046e065a1c5cacd07f50cfe08681d79e1203a60018bee801f03a419f800f09ae0ef41c581d709a2141c75e41d783ae0e2e074833f001e135c1de810d1cfe128c758418d8a0e0bf2074c4d7077a006428884710d6a06c4074833f001e00441c5822d031a071c0e98009000a2e641bc853916990e2e07481d7867e003c0028b8a81d30cfc007810d1cfe08b400c851109ae0ef400884710d6a06340e38eb703a614e475c400f81d2003c26b83bd0032075c1c583e107e6057c48b438b89ae075c27d81cf071e0ef41c543f3802213ec894904883af073c39786b703ad0e2e3a883b112ea1c0438582f70cb21adc2a4838a81d3135c0e7800f077a0434074438f877a1a24343865f21be429c0388acf14b1003e26b81cf077a0064288847105fe1a2435a86610ade071c038806f045a023c0078a590e02424c1c582ca867f0cfc2cb80190a26135c1de81cf0b4a18b4038806f0e161b8448b89ca867f04342b08eb50032144c26b83bd021a073c316870b0dc229641d882cb0592108420c842b071e0fcc5628ac10e2e1bdc2d290c5067d169632e865f0d0e1ad454145618032144c26b810d08863ad22a9c4ff07b114ce34d821c89d313fc31444df85ea0f844ba44d78c4e169a260c50712c111760018b5e834314048154197847208f204fc0112251006600c809f021a391c066c005170d032e2388196813f027c00c8e2080db032c036409f88ba068427d809f077a1342036c0cd00d9129e6f38a451c260fec6fe41a1894e06841178505013e0064008872f098218f435b81c70396073c56d8dee89830ef421f44a7813e068428286568343068404f83bd003210fc72541a188ba068400c809f0362195c27e8e1706f2002464b41a1813e06c400c865709fa396c1bc81a10016002464a445d8032116e0868e3e88870ef40e7809c883b03b4077811d02cd0f7e0fe8191020506ae5488bb707f606ac7af438b866a073c31680e300e2053c010809900662ca213fc1030b5616b424484e8813f027c00c800516a506d627a81ad8382154a04fc10d003234f204ec62d05fd006604f8019013a06b46cd83bd09a213ec28085071fb23ef40d88379001233ea0d6c09f0032027400881b5071609fc27d85010a0e06b41de83df15e63b141fd84ed20861b840d58c0287bf006413f8507013a027c0da838b09f614040d683bd002206c41ef8379088613b420e4443801233021efc005184506b60088a3d1abe378c6e283fb09da375437081ac84ff09fc1c5c1b50032027c04e801107160f7c27d85010a0e110c0058f148887027c04e81b100163ccc1bc800919a50f7e00589611cf10e2e0058d74836b0064116809f036a0ef40e781c70d6a1b7c86f8966835b002437581ad192109fe2b3801884a7148c26f4019813a006404f8005178d00661c5809f013a006427d85150c52412a0dac09d1bb9006600c81a1013a002413f85331a61006604e872f0c52002434583df03120cf412987ad047e0a0c0da8393008e0064206c3a104a10f7e68b865719210e2e04e838b1e5906d600883df0cae3b1457981b518d10f7e6af8a3d036a30d217fc6e10e160bfa1c5c00b013d075e31781c6822b18b4385409f813a0434818409d813a027c282842d0226364a04fc1d7013a027c08a84fb0a0613f41c5809d013e0684004827f19e9045604e842d022a044c6bb4115813a027c216801121ae29641d98171022a0f846cc8629017614546c6438b9aee3ce47a081b106f2002466a41d7813a027c0b5c00b1de9027604e85a9013a08c404f842d098213f426b8a590e161adc00481c903d205ac7c2886319c105ae008809d098213ec27e809f09ae0ef42168a590e02424c16482f504621c2c35b81c903d200241ed81d305ee05ac05d82cb071e0cd4382866d21d2072c86a850307be043415f81a117fa06c41988481071610ec22184a708b611741f7840d07c2075a26bc4c109fa027404f84d7000a2d6226bc1a11bad13062ea84c1013a027c00884d68a6f0f8442d44d7846210b437e85610a36361a260c5d5085a43e404e84c1013d0f7e04e809f00221b241ef84d709f6141427e8537017616946c38d8307c2106c0f4800910c631f22d2c011013a135c27d86c907be141427e85370176027c21681a11bc20f841da841b0e0207a485c80091916062407e9125029114de6c281a11bbd05ae081816b10c6307a26bc09d0ace027c04e842d04621bf41ef86c90022130429b84d71b0d14de04f809d0d920f7c260842d04621bf400885368ac310b411886fd0a6f436486090a9076e039c00481e90ab2251464744c184623614854800903d22514646409d8b4a15842e685370a0a13042e883bd01391746282801112c2353a260c5050d9210b411884c08a6f173404f8231085a17442ec84fb0a0613f46b68a590e0a19b400490e91dce00447878f2703620de429b45d98b9a1694118842d098217561de85648983004426045d18b9a027c2d28231085a)) (q (ReplayFast.packedGroup 6 0xef41df8abf13be02343de800d0f2d023625280d701a2034c25680d500ca026c3e389f3011a153421c87d88b230344069882510da023404590e08ae3294406982ad054a0354549823b045a1f5447580651041158626583410b12144426f42fb894a0bea2a0c315091a137a296c5ab0a5a13ba292c0d101aa1c221b0c36115861494568436186ba0d8457444df894a0ab425682a509bd14d628089ac8a4b0d6c1af8a0089bf08ec33344d7855a0adc34244d3800227d225ac00f13a62a7c05280051591129e20b82210029128e0dc812c88ff0c24096445f88be0f3a238c93701de046c3d84469898e13d222dc1010366040a030c1bf00c1115e119822f1bd111462318570879b0f3450583ce8783114471c83c1201d11462289023085e38ea228c42b0852391a222c4cf01d5110e234860e887b058c0a244378c96196a210c1b91641107e1168a390a6110661df81d3096a2532201c183129109561df86bb218905661df914b22ba4314038856d034a09540ac86a509210fee1df86c2871b0aec309838c8327064c4ad43f3959e0eca1eac3d507bf0f7c215842d1ff10f7e7ff842f1fd90f5671b8e2d085238aa1e9c50f0f3e14f21e8c3d11bf637c42148dee87a33b2c217842d1d750e7e28a8920872b0e7c29a8b1e871b17843b9873e868b0d1408c438b8dda1cec15d4371a29a10ea1a2c43b08b22c4a19fc457080611fc120431f8852140c2ee431d8e42446c27142a7855e0d1c15383328617041428e430385b60b64201885885ef0c2c55384ee85eb0d2416c42cb87761aaa164c39d0a810b162828b26858317e418f429786360c7200cc4c50031055e282815684d3143c222424b8a0a10da11ac507202508761c1853c8363070431a41ab837209a40b74197882a16420b5c00317d5057e28085770c7a14c204ec1890d360d1404e406f877601ba0a1c4c907f5043628883c481971adc292406f8a2a01ba04fc22d1519027658d818907be1b52037c1d10139014e282813e803315644ff400f801e3884037800f013e00641de805309be3962029c00f021a397a00cc00f00de043404f80530032004469f8d431a960f8426f81370776351c29c8d48813f027c26b83bd09a604340378053001e006400882bf028627f40af82c500161adc0658785072a37dc6fc894d07c207a44b786330a0e129a0afce4f07c20ec4385800b1c061e141ca8dee8287135c1de810d00de014c00780190022050c162800b02d61e14210810d00de003c6fc815f1be905ae086806f001e381c704815f87c204da0a1ce4d1c9e0f844b783b10a021c043858e1121721adc0058a831c0610846f7413789fe0d6c25d896f0dce26a41608640821b004400c9129013f003c0378d45077a13ec2684053821a003c0298e1b1a720ef400c8511013e38941f0897505ee2dd209ac5110841014e26b80190a220044007805300de032c1de813509be108472c41358a2244a472f40cb801e3814005806f801e116a036c00116f1014e0078df300a6135c1de80190a22073c17f868b0d6e04da029c0110032144409a912909ae0ef400785cb057e050c0658de71bf20f841d887010e16196439186b70b120f4c0368df707a2074c4668ab90ad606c43a8807100de071c0f481eb03de18ac22885b70496040c02982348197006428884d7077a032a0a1c4d700321444007810d1bda110c70741358286135c1de80190a22003c6f281cf05fe110c34586b701c6071c6fe81350605050e00584d7077a0064288800f021a37b40e782ff08861a2c35b8e0f026f038c0e381350cad003e09b814302be003c0b583bd0c8636320b5c00f026e050c0af80190b960044251837122523eec1f0897505ee2f320a1c15f026e05ac1de80190a22003c23881430361031e28080c682bf057c0cb800f021a3cdc0028bb2832f04dc0078197077a2a8c7da800b00123bd467985d3043a3f3a0cbc00f144236340058d630c5213fc6ca8009043a31fa0afc00f026e3cfc0af816b077a004400c85112252003c7e984df1f91057e0af80190a22003c4fc8009154633cc0c48b1b12b61b520b5c00f1b25057e007816a826f04347d5800f826e003c26b8019021a00440af84fb0a26142c0d5819707aa41120d5cf6b1f0a107c7b0415f867e04dc00784d7077a00640868011225210840af822d032e0e3414b838b0e9641020afc0110032135c007833f084244a409b83bd03560fcc0af800505960b2417a8bbc8597135c1de800f026e004400c833f225210840d583f306fa135c1de815f05960b2419c82f518d90fce81f838b89be41220d5c01109ae003c19f8137077a0434809842b14b21c0484982cb067206ac008800f021a0df4630433f867e04dc1c58637032f003c26b80110856141c0cb438b867e00641c5851308310e2e00c801122520cfc20c833f026e003c26b801106fa0e2c1f0800b0ea210f4787433d8a260df214bc74b2029065e1058a58826f003c26b83bd07e6065c11680110032144409b41978022006426b800f0a220fcc2109129032e0ef414b8f8909be3e0214bc0110032135c007851107e610840cb83bd06fa15841f084df00121d441d88c6d1a420cd4382833d066219b411082968ac3004400c85112252065c2a4c005183510861fd811f13f20ab4076874b03c1106600585da87e7065c005838f800a) (ReplayFast.packedGroup 6 0x3dac21583b30e02437c32c90b90e460ec47c383fb03a63e2c0ac82551d0e313c26780d51f0225c42c28f8905723e121d8cf77001e3d441e383c907620fac0688127824e26ea1d8cbbf0002338414c82ee8083074c0208a7e847b0edc17582ed07ae121c7bb812705a609cc11e84c71f0e3a1c7c083b10e0242e48a58111177d134e0e88155114512de2da907e896b05dc89a43c385d60bbc18383c287370bac176839b047912ce2889156853f011c14f804e895b458c2b541978316065c31940d385de2bdc06942818c3a142c29e406389020e1201cc23f03ca0a040a4401f803e018c010801b0f51007e01c8797003e208a12dc4c721a613cc10f898f1331095e12d80bb047205ba072c25701c90ea60e084eb0751129e7f5822f1e91018e03187d100ca2312031c06900c61f4a1d1c3a301a100a61d38028894b3ad47b0815518c1123e12c8281017511fe07f8101126e1114143c287001911c687982b3151110e628683a18692035a14fc3a100c10676155829f02960514287819c883b10a4283822f11720ecc3829087221214a409f433b85520ac419d43ef87d20bba085cd4f0216355a1e1c3eb01a10eee0848b56873f08c41168bc686d70dac06842cb85963d341df8d788717151c7aa43839fea10ac719436d8d3e0d86338809486a70d4c0e781d51f990d4e6e981d11b2104ae1a981cf02550d4e6c981d11bb10cfe0aa8c448407080c0e34327800e2d22192c2ab05620782147c2ef15ee1204068409d864a123c147809d0a661892192c48f051e144c2878622861f13f41af838b0649035618485f51332121c06a430386062f540ea8b5a860707440e78b6a85f70e6c18782d881ab131c16c834d01a90b962149096802f144406d400d801a005a169c00d06050ade0068470856b00341cf42b3801a0cfa153c00d054d0abe006841c828700340a142ad801a14aa152c00d07850a66006836c85170034169427b801a0a2a13bc00d04f509ce0068b0e848b00341224271801a0a620b3c00d02cd093e006892082ff00340bf4241801a0aba11ec00d04ed089600688d68403003446741e7801a22a20ddc00d11c506a60068272826b003445f412d801a093a06ec00d04e1035e00688c681ab003415a40d3801a205a068c00d048102ee006823c809b140c214804c805300a40dd409189fe2542046c4cb0175022e0e5894a81070d6c46d40778ce243a2039c18b1159019e0e8851c80a30ef44ba403d866a4512006c00d154500e640687bb00ce204200ac1551209004e0e784f6801b004c00680230a820bea009c013001a0b7c25984a501a212b406a83ef00ee02040f48023079e00e41ab803d001e00545918abf07c20b6c17882e50dca429c86a81c9094e01ca00ac03d095a12cc1e782fb094a01440e4894d0442288c00a913705b9014616f84a501ae034415684b7054a1ad435690df217201cc20b80150476144c33b83870316449c07f81490bd204140a7853d01a62a841c1403d855a0acc0f084ad09660f3c06b80d115fe28ac0e985710cee024201cc00d01a2035c0248091001a0b7c03b805101aa034425984a507de020417d802303d2004c0078039026a144419783330986105c2f6807301061c2c35b81c5007a135c363808b045a29744a68a1a8073003416f80d501a212cc25283ef0102003c03b80d7009212b400983cf05f6008c0f484df0872449c00a85e9044208240e486af0d6a1b8c86f807300720b6c17880dd011a297c2158aee811b0b7c0d4909f06c227d2028c00d05be035c06884b3009212b400983cf004612dc046805081bb2c8c52e8aed07c21c82069c0dd143a427c538405180a2003c048c009140d020e06b80d30392020c35a854d21be12d40398ab4811b0c5c16d408b8e562992041c2b3055a0adc15281c90d6a19c486f807314a227b48748a2a80e70ed41d983e116460efc51d4013802601ca03bc4b3094a0acc06882a501aa0fbc100808080e7003425a8051800a2732006caf9001a003c17d8561157500f651181cf14cd00e6525842b1565004e2b082fa801b2be425982b3055a12b41e781e10026289451b8a1b001a0acc06b80d1056e003c51181e7099e24dc00e89bf05e204140968a2f0a4a28ec2da84e10e6e13b450f867709a5003651b82ad0566078406b82b701aa28740e885910776288c4df801d145e04bc08887a5001a1f3a00ec309225d004e15682b303c212b425983cf15f2129406b80d101aa00e45268a5d03a60efc3d587d710da00f400e8a4100a210e400a8221038e1ab485c801301c1014606b80d300de286452589f70a9a020a00ec0d70f56034c41284b7095a441c4f3801d11e20d4c4e18a1900ed00f626f8a1900e500e625684b3079e2be406b80d101a60ab415280d5011a073c0e98a6f15aa00e4031806901361f2c4f9808b220e08ec3ee403983a6073c53784ad09660f3c06b80d3055a0a9401e879b0072105c215801515da08ec50c9107142627cc02889de8073034c06887f901ae1e6c25284ad109e10e450c8039142500f615682b303c212b425983cf094a035c06880d3056e03541de8067157e1e4c3dc877d03ce133c49b847f01de02443e28439064e28643e0803d1425024606a80d301a21ee41568091044a0eb429d81410b161f0a046c2ad0566078425684b3079e035c06980d50b22))) (q (q (ReplayFast.packedGroup 6 0x1f4177806300f201d416882cf097a03740be805f099e132c0f18115015204ac0678141003e36546c785f11b19090e2c081270cd612f406e817d07ce017c26784cb03c6131c08a832f06de0a2c1e682cf060e0cc420b850d044a090c01c812f01120fd47e68d9106a63efc12a8c5487eb04ac6c983f502222f421f9cfd71b2a3f0c12a8c58879b0cbc1b78581079a0bb200fc12b003e315a1f3ce21022b0f9c2c084cb022a3ca40018c18834707c4009411587e604540d1810903a214740f481f1084a121e0018b66884b074425f83bf0ade1a2434390df0e62167c4e7856b084a397a08ac1d107e6160426384bd1e3e373c72c83bf090e40fc27385ad022a3e02243c0070a550fce25881a287cf03c40d14385851a08c42cc41a380460fcc2b881a31ec2008c33582e79a160aee0008bee83471604265812b07ce068c2a7866b058218320d1c5d10b02132c09583e7097a177c1ab81a30bae12e40ba870b0e860b9c17682cf060e0cc41128045070a416482982bb20ad0e162c084cb0bba41a483780a120e10b9e2c0854106de0f9c17383cc83470f9c2c084cb025612e40d1838500021af469242d785ce0b5c2438828870b1af460b41a38b02132c1f3812b0bbe05a47b5860d0e9a049c1c280630916068a2efc5d10b02132c09583e7065e177c60b876b17f5177e2c084c70bbe000469045df85de0cbc2c084cb0a5a1a2434590df0bca177c0008d248bcb000469345df87ae273c35e90368ba33604335810e879b174416bc581097a0b5c1758989079a11ec0b44443854204ba135c26b08851546318855105d517762c084bd0266273c20b83d706620b3c17645d7839e040c07f830b83d20c2a2e8c3e5068e03422b8c3f30ae20f9c6eb85010a4915c62c084cb025615c41f385d70a9e174428085db9a4a000460b45d187ce099c72d8581099604ac2e845d78046174481545718ae2073c09883e70582099c25c85771cb515c62c084cb1a8a376412e8dbc8a5716042638023204a153c69043e78b02131c156857107ce14ac13b85d70bb6073c25c86cb1c95176e133850708e617660008bfa8baf175c1f382770b02131c2b881cf055a132c25c8757008a17647b48f6f1ece1db47b845d98e1616042658f770b5a3e1a2ebc2ad1c290f9e2b882ad07ce008c7b043e7839e0f9c2eb85050c19175e011903087cf160426580230bae0f9c81745d7839e16042658023205a12e43ab84c7204a25c41df901a8ae3008c6d88581099637640e88571055a4474306457184ee36f2292c5671a890fce6b685810996131c25e81cf0bae176c7948f271e3e3c5c09383f31e56176428084ff1dce3c3c316832f06de0a2c292870b0ae2105c09945d98bb210c22edc0231e11175e0118f090bae3c5c2c084c71e3e132c7948e050856173c2ecc11117550fce1df89710eaa1d5c32f90df0d6e0fcc70245d784ee3c3a2eac1f100cd174e0008be28b9b00045ed45b78a0a141c7fc45818b0216dc00885a980022f822d3c00317cd16062d385810b9a16a22e7c5cf026517362e68011151e17c428390030e1e3d42212c3d70849174625c85768b9b16042a780111fe116de0088d048b6b2a3c70c45ad885604ca2d4c0111c61169e0088ffa8b4b001c640459f8d0e429c344865f077e0fce1f980708b0300440118fe289df167c1da43339236188a197c2eb097a0bbc1998241065d06d60078e5282e706d4277403985620aa40b98039029514d60e8852c816b175c05a86068a5b044407044c5897a14b2014c50f00510f6e0b083da80830efc020403b8a0600ea15bc4cf056d122628188b884fb140c32440bd84fa02f21e9c17d07a511b62df8559098a1604132846c874f16b424485aa873b15dc31e8534836f06dc07f4049809e01241ce83a716150e761ce8b1c8b230654027458b9df63a8c0a18fee88fb04bc094821302050db6116836d027d02f623e80bc8a8f002c5e54485800a3082219cd5902aa30c21d3c3a705b10316242828301890a162448284871733fc0078d0c82170e2c2a3810a86cf11642409136844b1204219836701a108060dd8343068e0894100911283f307f40fc80ba871b13f41c640af8bca02ba1e3c3c705d915c619884bd05b9125e2168497131515860ab823306d908e611c80ba8053063c0a48029009515360d482dc85f70c2417d43e787ce0ae22a3c107022235aa1ddc0c501010e2e5b283bb16a90b2e165838b1ef513d61a180d0824b001c59e40578b7e12f402b84f5038204922a0c367137514ee3bf8bc08a571b440154529a2c625c2292c34706860dbc0d4836501a114360179077006113de0058bb6873b0e741d5804886f70da419742fb898e0bb417582fb06f513b61848bb486f7131c1e342e58a060b921b5c37b06d513865fd84df8a0e2efa143c4bf020203b407f828701d5135e0c8895a88e304740fc80fc88a30bbc4dd8470813b027449343db82ba241c05d43c7890e0b4a1d8c00b1ec1035606a8f6102b300145df40d59eee003c7a88f3f1b0238541db80d504ee3e140ac84cb047a3e2c351898b07b608c421687050396073c33691091d0e43a42f0891d01de313c30981b908a20bd42a68f89060a198c02f423d8a220d020acc0d51eee003c7a88f3f1b0238547c383fb1f16144423d9151047903567bb800f1ea23cfc6c08e15076e) (ReplayFast.packedGroup 6 0x2dec27a8b80842706bc0fc8273022a0484725850d07a2324c3008df48267062c0c986150f3e0f4c099822a80db01b40048cab194a0bdc64f4115822a147c10941158a3e06bc279827303f2392c58d8945020a108c0f48533022a004c6a08d4d072a34f228fc2fb036904566fd8ded1be2045417b85331be913ce279827303f206bc2868c9900022dd2286cb1b03120a8e30a82a3055606e411f814489e706d417d850d09e504566fd8df91bda324c08a8df08a1b06bc0da81f904e60bec72585331c4e389470d8e2305ee3872279c4f31c3509ce28681b503f206bc7258e210a3e13fc295853d03a2000418582728a7b144c1a08e5c8a57144c1808341194e13bc652451f835e06d40fc8513068214341808e210a3e000436e8b828a3f1b74653450d83f206bc289830108f513462df827e83f3392c6f98e21035e07e42328d44875b044421842e3a12e437c17190d0826f0d6c09b84d1075a425a0dac1b51c6104860c581210c6513d61af82e48363237c3928221217219120cbc4f50c19049e0cb850f00aa18cc0c582ed0362049c29e41978a1e065a27ac1cf1a8113ce0048c9889df0744185c055061618ca275c00516f501b60368c9c8427084c71f44c7800a2dfa262c5030de611d225fc4ab0e5d12f61ad82e488fb1a0429a446d8d161af200cc3090031039e86a89c101cd11a60e781c487d30fb44d243a7a14a0b721cdc03b132a10fa1cacd4705ef0d6c13e427389fe2e0210bc2e506ae2a1486842138012328a0fcc5071c2906be5bf80031c09066e0018b7482470efc0e9819a8243049c07f83d308f902be1cd81ae80af16fc2ac84c7133202bc17b812307d2048402b827308d902be2fa80ff072a13ca02bc1f9017615d408140198ab216fc1fc805708d20a841098217074e16ac2628019015e188a247c3092141014e1178052891713341be447b992600045b7446b974a002459d415b82b63d92230cb3317c20ce45fd445f80023332162c15505891146245861e884b2ac405e44239c8a10560028b8486bb32a41ae8e4e87eb055462b43f387e60fd43888e1487eb08bc1168e6087e73cfc7ea82331c410fbe00780a51f810fae5d48c0502122e4a1b4c231038d02a61b480a887cf06bc3be8143079f102c18b43cd893a127c1e743a380220b621c8c4cf11390e2e3098ff686ef252c43a86d886cb31ac0aa8ec686a706e43d9434d869a06ba16dc309098e05ca120c2dd04820b6a19dc01105b50cc61a384f4853304240d142259626089410240d19f46184c7cf40c1860a0c1c068829901820122197cd2b065b000460e432b82ea092a0d8c4eb03610c3e2e3830f046608bc70c430fa2623832170c01109850b5e0008b7685a31d643968544859f260c663429d88463b8a145c5bd01c100be0178cb8850b00045c4426b85d60bbc1f583a284ab1be468d4245800e3412121ccd7041f00045da41e38002341208dc11b023a02ea0eac11b023a133415781db017506f62bb81550d1618f442e402b805606761848908810b083c042417d8ab6182c2c1416997ba00041c5416585b6117c16c414b80062f220a0c47b08160342099c48b0c4104ae0058c6082530f844604127882a239c177411586ba09f207dc2592241037610b848e81a705940ce40cf88c214d2062c011069243cc17a80c5065a2624182837306de161c06840c5802209141958450815b004487982f513a211ec20580a986ee0342018c03100220bac1f781a901a24534196405f80022e5202cc001196100e6733802380062e2a00fc0a31d19004600f8581099e35642c084cf003e008c75a80391972153c75e801105f237cc76385f1077e016476781d30e1e139c74340398b02007c267802f80022e5a00fc01f022a008c7d5401f822a388400f81150b02132c2638fc91fa2364c0958cf317a214b42a786891f6a437c2d68fc0803f007c08a8f3f022a3f040178507007200bc21581150b02132c1e58fd0807304546c9402f822a364c01c801f022a160426584cf03c607540178fb51faa3cfc13b8541065e0dbc1458fcf0a0205e47e083bf0796031c00388d3082e315c77a804511e60e4201cc1150b02132c7e8402f8b0204540ea802f085a0efc09982550e02315c32c90b900be3ed200fc0390b02133c26581e3003e0ab408a8d931dea045400f870f02120b842c084c7099e007c1568129022a132c054800317a902a62c081d5077e01d405488a080eb452c48689ce803f007c08a8728803f007c08a80751bfd02a61688a5a80eb00bc00f81151dee17c4778854f198a00045d0405f86920a7201cc1150b02131c7e44031860e0d92017c1151f81007e3358243003e0bb416b82ea803f090c2c081270cd612f406e817d07ce017c0228187099e132c0f184c7022a0b3c18382d10062041407d812f037a0aa401780a9007242140a580ad00ea10ac00f8d8c815b007c6c740758aa204ac1f98075018a02041eb90f7076901d603a85e70c1e05a447e88fb0a3e23d203ac4bf097a17bc235828501a500be1548175022a160426584cf097e12f42c7802f0a1a053c19d826b015a17dc24e83bb07ae018c2778cef1f8e3f0c7e2830f1f65018e0318fc7085e3eca031c42b085a3ef2018c581059e049c33584bd01ba05f402f8187020207dc05d806302ca00c2031c66b0b02049c12183e70202)) (q (ReplayFast.packedGroup 6 0x92a2a5c3bf0956152a24bc231092d061e0c3895a81ef18fc07b85ae888f3c5c82984471eed17562838f768ba3140c27f905e86bf0d7c84a45cf8a0613fc805403582ee00d203bc07714ed009e11780268a5b1c9486090b9214e0da473c8f250a5a2ec22e5c74704ee1d7225acf0f09fe3c9a0c7c18f1e2213f478a4451852a114417741c58a0e14147de408b83e21acc08280f90d1e1a4484390a7096a022c0e2457d82ea0d5c2be435182ea0d422c6c58d0eb6140482741a985da0bbc1b781a88b8f08cc33c45bf80022e4209ac00118050286096813502ea0d5c05045bd839e0da22dac1cf046242aa2d9c769195d16ae35b86ce8b3314143b441bd8a0206f22c6c5050eb5110e27e87688333116c080844303310d36182834c8a7b155c657451780220cf2276c5071ea1139e118842f0c31128e07684a301dd130e2819008884303b421080ee8893141c2818f588803141c27f85031f210b8627d82e087d70ce42c643778a0e140c77743238a0e3cfa186c4ff1a490a4e28385031e8d0a162838bc6824f41b409386a884a71ad434f822f027a071c045c14f0115089e1ab88da835f000460d4107899e0dda05ac4490169015e06c810680930044024401980ae0062042c4010109068e281832281bb06cc06e403d81b200f2064c0c90ca9063e28184ff1e65063628b84c282930a1465640df80062e4204fc6b7218500f601e84b0807f10ac116809f0526089c30c403d80160e54036818d007a144c1f5803f064e06bc08480df039e12fc2b781a3000613fc34390a7038e088458385451841037e193803f07d600f40c681af0212094c00180df0e1e2da206fc1090a2600446d9818f160e0ae40a482211b6a053c86190bb01bd094e215800f002213fc2c286bd03f21c9484b90df0d261c741ab83b507ae36742a282e91b520bc412980f8835f004427381af061a1c3c0018c12861b144c813818f05720524186902889cf139c6e8870f1b5d139e0078da30856004427f81f8831b002c1ca806d064e00fc1f5803d08560634084800f0022139c0fc814a89cf10ac27f84e70e1e3f3a273c4e70b9e00442c48fae89cf362c3878d94831b002c0c684ff1c3e10ac0078f9b045300440fc418d9f521c3c7e5403d801600f408484ed07d60c9c1ca806d031a10ac00885cb045210c42e7856f09f613fc34490df076a0f5c7b087070b66130a114c42b001e00446bc81f909fe08a429e852b0baa361201ec4ed07d600fc01e8d430ba2384a01ec011085616646e781cf00062ef411684e7038e0edc35a803d05b91666007900089db002c276457da1fe013a276c39507d613b4001806d002210ac0fc8507176514e621581f983f24362276c00f1e6a13b47ca452b802214e2276c507001e16d21f5c03f072a13b41f5903f021215c40d180030a8a30021f5c4ed007e0e541f58109002214ac0e781a3086215bc27d8687214e071c2be8501045a393c15c8e4c8afb00448948f708a5735f469f857d0a5513b61ca845d80062f321f5c03f072a000c5fc42d1951e01b20b5c3d705e20b44341403f801611741f5872902d60c9c27682fb0b3200fc80e45998a26063c58389fd029208842d5901e807f0bec6d681cf09fe0bec0088513225200fc81045879b5a02946d044ed88ba0fac394816b064e371c0e785990b0e000c27645878b0e3ff2276c45d0e5202945f6445d80161ca41f5816b064e13b417d851308ba16fc571445d8a26146422e44ed8e520fac0b58327001e161c00184ed035e2f8a2c3c5130e1e16f20d7c513035d13b60078b5c87d7002c1ca806d064e05ac39483eb09da0bec7ae825d203e27f42e3901c89db0fac80d80a512590fae2f3800f000613b44fe83eb04ba2f92276c5871ea63d2427f84ed1231179e17d80e882d70e540b585e705f6002c80745e78bce05ae005800f0b020bec0b545e78a3e3fb22cfc4ff182d11762cf84bf08b9177e0058aa88bbb002c07445d7801605aa2e8c1cf0a0e038221bd0c5086e42322e3c0f100062fb42e38bcf177600641618c0c8b8f2f3c5dd825d181516fe0c78b0713fa0524110814f00062f2c85f8bf28b7b063c58389fd029208847f385ab829e42fa2cfc4ff20550c360a7830c81e71a2c31e80f28b0f08b484c8003182d0fae4fe83eb1ec21c1c48483d705e226042c3459989fe03822c3c0031785160e1f087528b03000c5ee457580062f822b8c00316c115460058ac68a9f000c5d940e18e5e038485740f5839e10c407a90ae81c31a2c07a80e08a7b004429e454580220c5229ecd830572361a295c0111b7e36ec15c81091b8614e42ea8dc08a3f003c81b44f5866a27121f5c0031769041e078810707d513ce184891889a3001c0018b4283bf077c66c43c780220f1a211c007169500a61bc802912b9089614b822487cb000c5c64225866208921d3c00716710e5600580e90a220dee06d832780060c9a1aec3e512c902b61a4837b01590c360f888e085cb073c20f429786de10d4889427b861a09ea0fcc3b7074d06be25586bc80db06bc0fc806d0dfe06bc0fc806d09b609cc72583951945084e13f821f025d04ce11f8146822b1564268406d822a09cc0fc81af1c961434109806d1c8a399472b835d05c901b6286813300d9084e08a84f304e607e40d78e4b0426048414b850d08ca31dc1cac001170e) (ReplayFast.packedGroup 6 0x5d41ab838d140a0fec0af831980020a8e0228b9a82bf32f40468cbe8223006423d401f8032044438a847b02be007c18d415f97162d540bc8b38803f00042d940199d323b5427e82e1003e126c03680510032057c106c30b172d057e118894503d2106c0e483d70d6a1adc17686df051a0bc46aa85c91d4501460908eba80330b8400f849b00da0f4476a80190a1a0dda00cc23109fa13cc00c83fb1aa9007e1708051003e0a7475d401f9daa01440af82e1003e0a8c109401f87a204640f2801e80a33b5427e80511d06115c84c87691cdd0146170815f1daa13f40288364827f0bac164831880a308c4216837305d6171417883d702e20144382866d210e025c106813e86db43a488c874086cb0dcc6f58d3305d617b42e2415f85c20db414e8e831d7637c4062836502bd0db60f28ed505c20db408c83d1003e0dde1fe8212803f01b4118804508a22504309801f1d85006627e899909e60f5c760885b00323b0a1b6c373018a37cc1b68d510866057a1b6c231085a0bbc1eb81710e0a19b48748c3c82f310b427e85c702f21a7c34e836d21be429c1d9806906d10d066a7800718f10c7e16a831b8002000c656430b800639ca170c5971d690b561d38b88854700e420e82a30006178c5c742a39a9e0ef4735405980b22e3214ccb8d000639a2028cd511d06014473e425da1fe0e4a124c189088d0816102911315ce17ac1c342458a2a0c0210bc07901f9084e5c880031cd907be21486bf132a43620f5c4810af610ea0d2c42d046214da0cece7d001e3a0a0c1c613085e08cc262416ba14e0da208ac559022a045c0ff85fd0306084a0a3c231025f10b4874411583fe0452093c5ab0aed04460888edb0a023a3a088c50509fa3a22067c00b1d6100d6022802b805600f401a809f8a0601ae0018c1c806b048401a82d5005601ac27f85030a0e000c01e8bc718461c3c0038b5080d701ac0158121000600f41fe8c2480d700ac001812100560c6c035806d0462027c146406b807a305414c8b6c805700d417d806b019e00ac088850709fe3bb4798870f00023342088c0cf00d600ac7918111086235ca015c0cf00d60b8401a850709fe00ac0008d28805700ac1518f8e819f306c035c03505f6049c067806b025e00040b58146831f055451f4147839e0c6c296806c825f049c0678147025e05ae18d8503031e0ddc3878cd2825f048425d90df042e35d2093c0cf06360b8428184ff024d033e09781cf019e01ac01a8121034a0efc0b5850706c625bc2c984ac82d704841df800102d626642fa83d7139e25bc38584fb09fe12ac31c416b8002067427d84ff024205ac1228ccb0e1e3c820d2c12f019e01ac01a812103d60694283843102223c7a0f5c309133217d41eb835712d613ec1e28f28834b067427d84ff00020d042b78eea833b10c40888ee50a2612fa097c12f0636067412e806c833b04bc067806b006a04840d2850f09fe00046b7819d18f506960358d611ad611f400084ff18f61c3c6b7416b99863b9477486390a6a24240b58706828f0004035412f819e00d4090812f0a0e143a097cd710996162477340cf80d6033c0e780350242183425c84fb0a0e13fc3858757068200040a383bf139e25c41eb8999025d051e0a38ce5061634b20a3c02b06023e32067c0cf05f600d2097c12f05460c2c691412f99be00ac7c140cf9b9e01ac0908111028e074436e80cf0972147427d82210e161cdc3ab81e9159615a4080810308b60bc42fd812f05da0bac15083d711ca02e20a3c06b006a051c1518513068217920a3c14709f6141c1a08d84828f04845478d4480d7051c03585070a0613fc5d88bc7055a308a035c147024212ec86087250cbe437c853877321720f4c0e7843100d642bc0e380e3020a07a40f581ef034a092408089c717624524214843f21a245c41e583b90b2a182418f43d3824212ec86f821716d9051e01a814705c109161df81cf0636166c215806c828f137c5d584fb0682167c2778c1880ab062c02a861503720f4c2f48146806b02942ad85a70ab600d4001855b007a048418d8be9085209143878be3062601b201ac03d0242000c22481f117d22ed42148007006a457c5a083ff17c517b61de90748ab702942ad456f9e5e1c3c667431384620c4a2adc1e31e010b1e0aa85ec83c70294163855b05c213ec18081e28ab713b4170c50f02410b1e090831b058e15bc5f1806d06162a3c0e8850305c22f942ad8be88adf048427f850f86360b42163c31b024204cc5da42ab80020c32140c1d117c907f625d8d6d039e0ef44d54133814601b2090cec700af048417d8056824302947fd4057853a048416381210006015c60486bd0d1615bc5b141219e2e048414e85f70a1e062c02a86330c2a07f4155879f03720a0409945ef8a260c02090cf170bde301c14e82a30bee143c0c580550242275c319861503d206e40a3822103921ab400090b91a3214d468f45f7853a0a8c60380011a3234742368c848bdf17bc0528efc8bdf0a7460382a3000217ba151c3011636062428982a28bdf02946804447853e03fa14ec31b00da17bc14e85070bee3c5c003844704da346a2fbc22d0a0e3c5c86390568bdf3ddc18d86a700d911b6236867c8a530efc294408b82ee133c04545ed9156134a2f3c17f08950e760aa839c8a53074c29445af8d3e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f6a072c1c1022a10b4072813a817b140c118842d05ee020c378866f214e1dcc04b81c90bc209d405e867f03e904ee0e081150192029c043813b0a6636fc0d284db1b8504ee21685330b7a1ad426d90df076a0f840c1904c822b021c0e080c9014e045421585330c3624446f1411582763712072c50304510326053853305d5029e043800f006e045417080a71fd63d242498aaf1f2a129c7ee842900da12ec01f84d50ce2427486f8097012a1d8c23a872108ee09d422783890191029e00780a71e963cd47ac8503061e06dc6bc40a7801e063c1ef811903ca0c3c0e28519032a218c46a81e9014e3e5c00781ff07263e82053c5b70c523fe407280a6838b003c0e28f971f3e3e8c1ad835107fd071600785b70c523fe40728d9e831f003c70c800f0b6e392c0c7822f036e34ea0c7c00f1c6d0456170811510c6242c0f48105031e071479b820d802635ea0e2c087031e124c008806d08ce07e41069018831f04541708087031e01b414c81c500c608a479c429980da218c0f48011053210b420d823107c2072435a909d21be0ecc1db82dd066a068c57d8f708533218c7b981ff075e3e4a0c7c11510c6021c036811903ca063c0e28063053208cc11481ff00fa3eec1f089348533018c1148fbc831f218c0f4803f15f60d9208ac2e1010e0f4c08a818f1e6e11946bd418f822a063c04383d30382083600884d509760edc84e82dd066a068c809411585c2021c08a8341022a063c0438e1107a600440f74115831e021c1e981c10ed204541e8869f000a092c0ba81170b062f5a08ac233085a021c6c68427079604547dc41c1810e01b20dbc429039e071c17186b4831f021c1e98037031e40cc7d88f6515b240647238467045a12ec01f8671213a437c04b80950e660ed41d9847704ea113c1ac80c987e203220c7c08707a60b841dc806c815308cc0ab829b0129021e122843306f2003c00880a9010e3d4c79a8f591e9213f41878e0d216a10b40d28f550a363d5a043c0a9010e10cc00880ad21e613ec1db831909f6063c2b28e0a831f13ec86c8465085a34da054c00f031e02a42cc8f9c8153063c04380a9002243cc1db85050aca3882054c087031e10cc00890f3076e13541178505216a004417a90f308160edc72e8d450792073c05490e1082e2a220c7cfd506f210cc3ae856708ca3532043c0871e7e021c7b08379010e3e2c0db818f06f210cc0438f8b036e004436e8e1507e603547c3842d0ab214220dbc4fd0d31063e0c78e1702523e3a0c7ce15034a3e22043c2e50866021c62b8e210382364a043c2e508660de40c78087022d063e1178505031e06dc6318c3911a231920dbcc6f036e08320c7c22f0a0a22c40c7869d039e1dcc14c84479a7a36d46d9843b885a1d0214cc22f0a0a063c0e7850508760a64835443b9a8a069410642e588660de47ea8c750eba05546ee82e51cc110ce1758379832a218c1bc8958883b3cec0908f6681ff03fc7e243d9a07a04847e342c59f86020c7d9427980da115c212417b883a3a3a0a9cfeb1ff2402c1ec900c82a33fe47d184db0055029e1198505085a00dc07884bb0c321cf4162867121be09e40a98151012a262c0bd844f014d109e7d28fbb0a6e3eda212c41d08a2250421280a31d3a03fc74d44259d86184c75f441d9d3e028c76244018ba240f427e903880a3014474b42938b2e3aca0e2c293038a3ce21ffcfa31f420bdc7cb43d3880216321d4cb1b020a14cc3a681890752186c6d68dcd1b7214bc6e543a99f8e3f1403181b085d7165c01c4183a0923ed40d290128277186c7de40ff885e08cc309818302760d5c291817505d6268c1d480fe878b00ac6be8dc31b7e3714116890086573edc7dd8fbd0c2608cc4a041dd82e2106c38281e9210e0cac0814053839e08bc51c805281cb00dc0e784bb07f616f447686710d6226dc0ee8265012a025c884893f01ca1784212877886830f14216834107a624446c143d387a21ad42de85851e810f4684e90df0c2e236a1e2cf7309d23e421a8c351022d0ee63148fbd08ca3712101cfc7045a073c10143af87c21c8438586b703d20ebc6c484691e8d0e9e0028bb88727141c2c1438d800a2ff21b2c0051802300c282836486ef0014600436587c212ec86f8171063d0d062c68d7d08ca3ce218fc00518050c6e2328d410aae372218ccd8908ca3d1a188c00517a10c2e0028c08818f073c06342d5800a2eea151c005181d0a666f181291a8d09ce0028c1c8427001460b420d9cbe31cc7c48ddb20e6070604d8155085a15820dbcc3b18ae069463a403980723ada0b9c00517b1057e25785c3062205ca0a4ca8f1d01044e28c803882230dcc0628048807300e40174059836e07042aa40198072006402c811116de155c5c54111800214f4649405984260e540a44039803200e42898301041900e602c829900b200e402c82e10032005c036822d061642645c440599d320064170801704e6014402c85f11d0101661708019002e155c139401f911242a200cc01900b20064170801f07a2014438a831f00da04440008b9106260a8a088c06d196a0c4c18d401f8032109c00c82e1003e1c5427e811102be0c641a082d5085a00040898cb2863308c42168515025a0a940ba8357071a0c6418dc045197d057e1708019003e1c54088831f046210b428a812d054a) (ReplayFast.packedGroup 6 0xd423285671a7d018e00f85070bb1007e05282770106007c68385010ace326a00fc08304ee029402c80631ffa140400f40638022020c0528087096609dc09885d30a0209ec03181e9215e000414040878106000404340cb853a3432063c0351a2102b62808d24811f00d42ec408784ee021c086808f0a4e2f8c5968501058d023e60f81bd1669021e13b813100c607a40478087002212ca053c501182d023e29384d31659021e60f839d1669018e0cc810280ab33bc0078cea80732f3c0078bc88033017400c80551cfe0ab401c4055814a01540ce82ad00b1015636982ad00aa044c65d405580220c5404180551405006600c81df014a090c0318083802214442a082a506de0f1c0a0854c80bf003c80d401985ce00640528d05003202942d4401980ce0064008831500560bec2c4806700be34546878d1303a212e43ab876d1905017e008831500560bec2c480670a2600045b0830318022ffc2a58bf880ab16c417d805f00a2144c17d82bf010618cc02a81e9224e048c17c408382261c3203ac001177d019e1ae822480c700d429f8035177100660908d0d00022fda009c01300c600640908fc08033018c00c8013002e40da031c013008a004c27280190bde018c00b82c100ce00ac5478e2080cf3ed41608465014e35f2031ce990032004c00b84e500da0b042b38148802700642f78012807f167c5fd40138026021a00fc567032d004e0088019001e007c1bc8013007e3cdc7ca8fa50a0e020a01fc90b020a004415c852b007e39ec7a18f4507c201d46bb403f9d32018c321890b020a004415c852b06f23eec7dc83e100ea3632009c019003e242c082886303d2004c01f820d1cfd00fe485810510c607a42958379011e01b401f80672029023e758803f1bd9004e0088019057214ac485810510c607a41bc808f015a01b40098d7d1b0e0f84390870b0d6e25f46c240ad9d163a341f088cd1aa1023e1bc806d0c86193a031c37900d9007e00f8f3f003e018c7d5408383f210ac70d4063803e018c0078651011e02b47cf80831f2d02b600f80630ca2023c036908309761bbc86f80bd1f69023e0078f9d00321444056816d0ca214440568e2107ea0044894808f1fa502ae0d382dc811f00441f0894f210612ec1db908721be0cec16e813d076a0a9c1a3808f0156204a00fc01f1ec2007c0ac40bd8022138c21584f4803f007c16080a705d5007e00f800f1fc6007c00c8511015a12940d09083210e14c471f401f80320bac007801f0436003c39786b7036a08b40e381cf1b49007e0088511225202b411e80bd0a02007c8348c6f03a2055407186891bae437c84f40bda106421c05e822d116242d463840bd8976437c72f8d45213e31c40639068814f119429240878bfe406a041c1371f39018e2cb8e9280a736042808dd6803f41ac2808f88803300647e08019003e014c0c4812d00a2048430d8db8803f014c29980190106100400f8fc71f4e12ec84e82c51c39007e00c80530a66020c2008293010e007c031408780da020e1228052803f08c400f406389b614cc1d4905e80a70064031805307de3fea031c01900a601ec20e801900a601ec1ec805109ca1004036811920a60114228831b01fe3eca029c01900a6290c7d340538032018c03680a700a6218c0f480831efe3d9c1188087039102a621781a3066a02a2041c063003201b43af856680a73f040298d7f1efe3d747bc8f670b7a1ce404140538ebe08b405e84bb0ce24274065900f1b5a0f0446d857d00a5032e3af84bb213a0324041830a819300145fb40bd9b9a080c82f40a780320a4a043c4e70d6a02cc84e82270b21018e00c837905263f043b290591ca616d46e3401980c6021c4a281e9060213ec24d8019001e01b41ea80a7017a136c58d8105060213ec0c484e5001e03247cf81b11f41032624d800f03c6039205ec49b02a1029e7518e911d5e032c14640878032018c27280a7001e0f540368119061e0794022800f08a2250405e80870192078c1c58ff2819303447d040bd884a0672053c0630b8a0f5c06d84fb0032003c05380c9017a230470640c99182386205ec1dd1c61029e0079008810f3fe40f18fa280b3044c755401980c60bec286806300f613941e982d10032021c031807b09ca011417d8451023201b40f2842d017a0f4c02c80a71eda099c6df40bd86563ce2053c42d078a16f411886b11276250484385210c26092c7b8401980c60114043806300f6139400c8429023201b40f282791cf63a341898e8880333a5400c8ebe810f018c03d84e5008a0f4c04380a700562a3c71340a782f637ea043cf731f7a413c2ab8e5080f7171403d811080c7021c00780a70a66018c05e8f951f3e136c1ff40bd80c6029c043800f019202f4750861b1b3902f6299800f0b2e045405e861b1b4d02f62cb803701e201b404180bd0de207340b541158b2e003c072c61b1b3d032603180a70a66021c0078ff90b9e01b426d815280c7029c29980870022018c0648fa51f620e5c0f740c980c6032405385330c3636cc06480a700c6039408a808700da186c11884290a66136c2238db50eea4254338835704b9045605380c900c6021c30d8daa81cb186c6db4063814e14cc04381c101ca018c08a813b072e08a209dc4db0a663edc27e81291f7504562998fd91f7a13fc1ad87b509b6)) (q (ReplayFast.packedGroup 6 0x22e7fd802702c603c41c8894b064a2a6417d85de810b19ec0388085004e002c003800318162cd45f283bd06721d2427f8b4d183e1c3c5f940858016009c09887290006301c04280e9064e1c3c2cf4085877e074c86083cb06c6429c398842b011501c633d80710016009c267808509fe40b4834870f064d02160018c0b0a722e0a038c72903a6009c267813109620efc21f8003016a02dc0f88a7f08321ad4356865f0e4601c42b5856d09221d3c04240b79836307415c859e816b0efc0e9872f218242bc1e585390d6e1cc4045c1ed038e02d42b6404180162b4a013c041004e022c05b8d77006203140528d78816f009c02080b70062022c06280a51ea102de013808b00823d0c79d80c70b420f5c2e282068117009c1d8405382be0c240b2402780220104013808b001602dc071805304ee36c205bc00b011600c4013804101a2258469d834902a243cc06b80b7025d038e007819881a3014c21c8da4804f022c013800b00bf029402f40cb8b960342013c0310082002c013815101963f8c13b821a8197022c4b08041004e00c40a881b4804f010404580310016032c07f802681970d24879843901ae04bc3ae80b782ba12a42318a890066053c15e84392106258484383731c8205dc723822f0271009e86090a7004d022e04580ab857e06da045cf9d008200c41a490f3087204bc2318033029e002c06281a2808302ac04580411e963ce400580a51eb5022e02081970116032c0528194811702ac02081970e4a424c165808b014a0492045c1831e9901060558f6b0156136405584cf008204d40458d7e8083046417d8197015602dc07186a905823e040c78f8700823e2205bc0ab000602da0cbc0ab0a9d046605583b0816f04645dd40ab8cf600440d980ab0a0e258400590c121aa000c5b38bef16f60fbc0cf40ab8366065c117850712c2002c0ce80ab00062d4a055c50712c203c40018b7905f606c40de80ab153602da0dec50703e20d8c60c419d800606720d9c1b3036f000c01c41b38a0e430484190d50dde000c5e780bd16e906c615883250945069e11781978a0e065a0d1c0b71f5905ae0b58b7e833f000c5f285ad16ed060e7aa8d790b46383208cc11908562dca0bfc4cd129624dc251821f033d05ee1b68be682d71184271415d86524534097c64705b104965df84951ec104661e58bc281ef252c1a989368163133c21082630161039e1e6867505b902c644780b105b903462829030811714e469b4077885a039a018c00301a200c45e484cf176601dc04580f717a614040038b3f002e05ac5e640f7979e2d6c13b87b7179a2f5428383bf000e11bc59f408b800e2cfc045807b1799022e5ec83fd179d01de00185470063000c0688031099e2f82018c00301a200c403b8bb509ee022c5dc80170249022e27b8bbb05f62ef40458bc109fe060a045cb590f6e0ae45e18041178901de018800301a201dc0bf80f702322fec13b848d002e108c280800701162d3a08cc507026e2dfa07bc0f717ee12340ae40f78a0e0bf45bd40ab970a0ae45c04077965a2f7c0058bdb00ee2f7413b848d02f501de5ae850716ee08b453b809b08560d82018c00301a201dc01884f709b22eec5948b59178e01ec5b981e502320e7c24b842d01360edc05588388063000c0688077025e068c07b8c230a02022c0038c25033a00c45a841a384ee044407b819d981e300c09b8b86825f284403b800b025d066e2828252825f2d7c5fa8bed0a0a08bc1298671025e2de203bcbb5165a2fa41178b5d0a0a2f7c5bb842d00ed009e8028027201100c61b9803081a3000c0bf8bbf0336140406884e0833712ec5b38479180d05fe0058bee82bb09dc6048c0d05862dea0a4c9e913d62c4a0a2c149005216ec81840eb983a13f460b404f82ba03ac0d98144808f05fc05d80bf009e1034023419992c235020cbd0c10e5e429c31e8804832b002c0a940c78ca209dc063418f8aba142c484837f05722b7c1114183951e2dca0bdcbe317ce0b0c5bb416782ce03aa0b6c2570bcd05ae0cd85391555054e11a8f6082a314441d04149a026140c818414184ee050202bc057155505060038482827b002c8184063949e018c4c48a6a8277427486f876312f222d209bc4cf14f102d612680b4826b44746de40318a8200c2015c0d90055015e06c80568267036400c401380260062096c59d1331048e2508354822b0bdc5a141118222140c1424111980614145dc410da29e08aa07fcf510a0a4022072c30d1a21038e2ea9036819713b47f840c786463ed2056c0ad19c102862828c22811f00245a4405b801200145a8401980b600640028b4880b7002400cc02f0032016c68540758b0e003c6ce405b80320aea01ac413062d006601a801919e500d602d801980ea16640478075003200d468b82771a62155c655408f80ea00640478599006a04d2047c0750032023c2cc82770195023e221850108ca00045b64075803201d4063808f19c234ac05080451a51023e13b8d2480eb023c00c80750002034613b8c1681970004611407580ea0cb402280010142306a043c4fd09fe300a00cc01919e6006402d406386d60f0a00fc3391fc5006600c8d0b0576006600c8131003e018c0658087196a028c6494087803e031a031c019003e018c02880870266159c6f740878a0e16fa031c01f00c6) (ReplayFast.packedGroup 6 0x64c08d8100803301cc0118013003202740434029895e128419880d68047021c03980190046023c0148f011e120a5c2a08225060e02b400883a305a60d9c17440ad811e00a4780808700e600640118f09044a0c1c2a083c72225023e00780291e2d006601484fb010e01cc056803f011e0062056c019000a02b40008562815b01cc04384fb01b6051201fc18b04d200fc0e1891b047d023e13b808e80e7006400280b5010e006427d8073015a0682039c0b5010e09dc06583951e120de40398d0a816b021c00c84fb004602d42dc80ad81b6000405640b5810e008c05a8395003209dc76f83790002336205ac0870d4209dc0ad40878032021c16080b500e611cc03f800502a502d60438029016a141c77340b580523c3a053c4cd03b207540b340878032000405a80a7005200640678ccd0e1e021a067c2ad016b00a425a801909f60c0400080e4814f029c156801909f60c0415540a7805212d400c8073199a1c3c047c0051e11021e0028f0480e7000400c402980060062011c005003301cc00e802900321344039801d0052008c281869480e72eac047802300320ab43a6403f802601cc0c5814d113e08741044019803200fc0478023176213f405a8bac8033023c01184fb0026091c0438073031600640e184a106ea227c0864019803201cc0c581c3113e033c48d83db08e21882043c02301d500fe00e8029028200fc27e8029084600fc27e8013175900fe00980231762008c34a8029811e004c043803f00522eb424d89b0807f029c281808f002600fc5d3870f0bad029e0478013004600fc5d8870f0279021e04384fb0026036c27e802317ea002c5d84087810e008e0688013011e008c068809d811a04744f8408d848e029c15a404f848e079c0dd834304a2013c04682570569023610082a1023a076414389370422086404083bb013a0232027c247009e062433b811d042d034601183951755033e10e8542816b09dc014846a813f044c73a4023804602d404f40c7814e093a05ac08f055a00fa053c2370471027e00e8baa804700fc047809f007a00bc38781310046033a04fc08f175600662998018811f023c04f801d072a00f426f8b90813f0444053808f013e09dc27b40a78a0a023c05383d3001602d424940a78a0a023c04f82770279023e27080c7014e09dc0478bee818f13845d58379014f029c5df40bf81ee02ac12c80fb047603f4050c0bf053d027e29d85010141008e00e809f007a002c011801d007a13fc0178eb50e1e3b3a05ac01d00062e7434a800304ee300c5ec826d005502ae34b844501ba252a046c49d086a097a045c19b085204ea03bc06f1dce02ac06c8f271e2e140403b80c505a23c3a03bcbab21463c0470285011e2e0d5c0008ccd06e60fdc6b6406f816a01bc26d813280df3bd4033cf27016a02ac037806700ee144c2ae897f1e1e022c5d54077891e1e045d5807701173c7c2368d6c80ef3c341d68d6680cf01bc05a80ab011a022c03380768117150428a897f025a0b6a03bc7811e523c7c23e8baa80df02d42a280d9015601bc03b87811e0207f45d5407782423c2a037c0b50a2a01bc1fc80ab0936022c167849b00ed01be05a85450f023c5c063806f1dfe3c0c23e8ba280df01bc79440c7815602d41f485590d9a127c1f183330931023628a808c816b03640098ef5018e02d401580d900263c3a063c0b501b2004c5d5849b08bd02de5ab8bb10b7a2dc205ac0d9002602ae1c78f08811714545d4800101b6332203bc06f175e000466740718156052c2ee8071155601dc01e80c500062f641fe8bcc80e301dc1fa872f0d1601c44d78b2a80ef00741f2407182aa03ca026c409011100c6217823311b615f4125401d803a00c42ee83ef018a15d201dc23100ed00c62ee801d00e200c2013ce1d001e386200ec4870cf6177401d8729009a022c01384cd066e115400e8003004e133422a81cb091613ec19e8c0707de2fa41c28b7681171ca40018027099a02d2026c0030bba009c01d82fb099a00c42c4808b17c202dc1de8461183a01343b78488816f0fac598401d869a00742bc82da807700ec3948003004e13340788085016b2efc2608b7e8077000c013803b0117140c2cf87b7183900ee2ee872901e2009c018808b180e306c01d803103e2420c39390c7215e1bbc34682210396112c0ba80f9020a24dc0b5403b983a00ec21f833512ee1182045c4cd0ab2428c1f6857f224e0d5c144803f0b8226940bf81cb0af20b7419a83210de23074853836916fd0216266816308aa22740ed8a99037e163a029c2310129013e0b0816c804f009c243404182c6133c1c8834d12960cdc0d6832500a62a62013c041009e009c28a801106f901060208027009e01c628a837a80a71324029825a808301042ef83bf0256009c02785150aa2074c00580711fc638fc17f86610d8901c60e983bf009e009c0dd81e7066a053c21b8e3e80bf11544328260809f013c28f804f00e23fc2027c04f0016017c1f7902c80bf0214005804f0696009c0b180f1099e0e444a5810710ca0c9421e81e1100e034c0218a990bea2b4a027c00b009e017c394404f804e0214045804f0a2e0efc21f84c3079610ac71b404f810a002c04583bf004e058c07884cf0722252c083833d10ca0cdc027874d03c2098c01983351532110417d843f1c8d))) (q (q (ReplayFast.packedGroup 6 0x16004801f0026050c16f802702460084014803106860fcc05881e5002200140a78445074a018400d833b006a0c5c24f8411080a0dc42ff842d126a20e449d87af0fbe24f449983dd089e0e64032826e8037007c004802705be048c01080290026050c0188343000a053c2228061074a004407783f30162079415f82cd00462cbc0f9849f06e2006c21685fe803720e4492893b0f5e1f7c49e801b08a5008e16f812300520354009814300620b341f981e50022059419881d9081e076c2b985790046046c0fd80c304fe020414a829102ea04b2002c0130286007c16f80270012048c0108031066a00142ff403180220b6416e82c9079d00162168005166600c45b34029802600a40f381bb029e0cd42ff82ad0072315c6178c6f09b606946394039885a189c018d08d01361934002866f00a62f42010c02704e5002601380210062002418f82a31f160ab4836855320e6136c02d400980120324004803900760ab41c6403b801200841d34039806200240028011179a2d840d283fb180200ec5ff4009801212f42ff40098042002416a82ad06150026018802705be007c0098143002200e41568047090a002413e83e106ae046419a82d905ba102c18b80b5075606240254047855a136c0048af0807300840ac40319c96009c066801f002200141cd8b7a8043009c01080cd00620084725801f0026022c27540319c420086013803102e600c452180310042007c009800517ae2f3408b897b02ea16ba018c021004e007c0098011045a00c40cd80ff019619c408e8039026e01341bb40398026004400f8027006200140d38bf680630a8c0098137063d00860098039023e009c01c80211f7a04a47d94021804e007c0098047026e0f84004897b12261c8434f87050cda1bbc0028bd9085602740ab8031015200846154047826a290a01cce4b004e007c0098e211ca6022c7304027898e004c01383110072011c00f8069000a050c6008b6117f204ec5ff81d9023e2ee403ac2470a26031a034c013000a14440a8804f023e2efa023c0390622007c0098011000a2dec5fb81510a22013c02340558a26004407780ed037204740634039807217fa023c0fb177500e601c80470aa6131a023c0270a9100e6013801f007200fc20a40398426007c1888013028614ac01f800516a62df409d8b82804f0c440098011062a131c08f8158803f011c00f80270026050c0348f991f2a00e40838f970122000402a4069808e007c00783ef1f4d011e00f80050071007e00f80a5001e406c00785fe803f007c0da8047026a3d32023c1b5003e011c009860300d201d412180a302d101d600f804700ea004c3018069011a004c0a184d70806011400881d901a202ec42381db01de05f40d583d501ea13e203ac1b50026180c00f804700d201140a181351e9a35e47a78f57176a04ec7aa8001014e135c66b4069802238a403a8fdf1fba3d2408880ff085613741168671213a43a404a80f918b60264034833503020452023c01f0c06004c00880471c5203ec7a440478026050c048801f010e011a048c373002e04fa043c013003e034c16b8097041d011e66b81351935007e3018013003e00dc28a804701b63412023c0110a2a021c0098037055a050c67e804709b6076409e401f8c06007c07990d5012238a403a8fdf1fba16b47f340918c06007c7fd808d808a004c06c814301e202346cf858b1fee04ec7fa408d815a049408383831a7638bc09d8e34803f004c04482ad011a38a47ef8fe51fba316c00f8090811b00442c483d5015a3fec0928ff08113061c05340478a2a004c123808d011206243d68046812f004431e86b701d1013608b81ff02ea013450b824a809b10b40b880e5012e0f5c30880b3009a0202067c073060a0c1c008914d019d0426084813281af035c1b44123802600441a482f505920f9a08fc01101f503ae083806c817b0074036409d84660254336866f0e0a1bc405e403f802204e2012c0eb004900ee2ac803b01e500de04e8515007e00441be8029028200dc1f780898a2a048a014c0290a2a00441be804e805314540f38011048e00fc0a48029023e13c444f8215049d00a628a80110376079c01f8029040206a401b8145093e05340ec824f048e058405d8283011223fc040414d8a2a00a40dd82010352004401b803f028a127c18b8164828b0dc41c3911282831454008837d028209dc04e800117d22f245bb8bdf165a2f8c5ae8231008a10b40bd4123840a07ac589834508b2048a0a0c0090b9903d61db80f4827b3f9c7f08d9d1fbe04ec7f440eb8c9603aa038c63d0219006600c807082770064294403b803200ea09cc0190a7104de00c8136826b00642b340bd803202f2070c01901c104ce00c843082530064094412f803212da096c019211104ae00c863a824b0064226411980320c7208ac019083d044600c8a76821b0064146410780322a3a080c0190e6503fe00c820a81f700644b040f98032138a07bc0190a6103d600c90d881e7006486040eb8032420a074c0191081039600c85e081c7006425f40dd867e3b9a06bc0192165034e00c872e81a3101c3d382ec819f0a3c15982408197006458140b5800a016c5a58b45022a2d3a00ac019002902be00c8724815b006425d408f803203d2043c37d002501ce0578012804706140c980bb03ee) (ReplayFast.packedGroup 5 0x18c03b400f80320074006800f00060e5403d802f00d60bec06986b7000e007c2de8c88803f00740178c770212328200cc00d001e000c03d8380801f007400680eb08ba007400c800f01bd006605e81070019003e047857080070034007801f00420064011801d001e26f4007801d00da00f41ea80028033006479a4023801e007c006827700420e54187801d00b2034c35b81c7039e35e484c8da68043003c006801f0046052c24d8515003a008407185a48047003c00e8021007a01b41ea81b7001e00740108003807a003c2c081250d6a000c5ae85bd17d10086017870f00b1007e002800f1e01006e01f8f0e801b17740068005071d004e04d8335004900360eb8005800a0034173800d0036001400f801300223d8471f901b1b623eac11680cb026e0444809867100420de405f8c61006240ac04d90e90236049c0498417085a40b4059903100920a7c30585110171003600d801f0026050c008804500e611fc067811d01a200b401a803309ae008c08d800d017e030424e862500520adc01340338026011401a80370bb601740878001177e2dfc01981790106307201bcca31a5233cc6708d25045a04dc04b8d110eee020c21d832e806b004c13b807f00ba00cc0008ca319c204dc688403397f62efc0518b7e805b00b403f8254805b394c0098143003600b47df81351ee900b60168e53008a006c019905d1efa41847e281271b9500ce0168013003e11fc082807305e204bc82a402d8026050c022801f08fe0474068801104aa008e23f811d00e6135c08d80a703b6030415b802c801b007c26b800d004500c60c880a0805b0f2427c4029819e0114009801103b60994013c5f30abe01ec0c6400d8022004c157807308fe0034183811b04c600cc016834f008609aa011c01100260abc053801f022e008c23f810302361dc403e826305de00cc1a782708047001400f80130286004401080230272405c8088fa51b5604ec80a4023800a004c0a18d3d1c7a386c722813b1c85008600981510245006e00f80130036009c014804508fe00840118013055a176c02e810f065e0954118842d006200dc0d7823106be0db463340319a520db46174029803e009c00d8013055a0014818901b1b6240ac5f78fab085a0fec118902d011231841b68001205e136c685402780260ab400883150a260cf402a8075009e0a8408e81d903ee039c312828701fa02ac4f7402380260044044805e8043004c0088189128a135c03c811b0492115412c843c8037004c00281431c7e394c5bf8e591c4235140228e5f0276397404480011946092403c8944800b0014263400980220ac4154816f10e9)) (q (ReplayFast.packedGroup 4 0x240008aab000500260e780e10005001e6d08ea5007a073c06b8ffe800b001c0008005142a1774003c00105f6000c00e80091f7e0484003903500f63462004c00100060074006800f00120142007c001000609dc03d82f2801b0004001801d0226001c004807b1a35002605790b90002001414580571f66073c6dc40038002001478b40018002003c0028ef48003003c006800305f6001400480c51e1e005c000813700223b9a000c001001e00147394011810a0102004c00f000a381400180050012003c00d40098002003c006800305f600140088277013e005c0098131012e08b40048019002a1a7485381c70396128a00cc577188d005600780050002003413b809f00220444338822d1ada3c9c0a38679002a3cb2009c00f000a00040068277013e000c009814f03ce3b9a009c017001e0014622800f000a00040068277013e000c7738d6d002606ea00bc00f000a381200ac01719990006007800d00060bec0028019000209dc03780dd1dce007c61b80151a69007e06c8115045a073c085812a8003006406c800f001a0014787806d00e2007c006800f000a3c3c06c806d0056043435b801104da0ae46668001016d007e03380dd01ee3b9a00cc0d9001e000c006800500220314787806d0056428c1ab81010de2435426e83b71272) (ReplayFast.packedGroup 1 0x20014001801d00123e640038e2c8013000c00280010012363c00585868013000c00e800100123a5c0528a288013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29652 : (runProg 6 (evenMask 217) (s29652,get4 s29652 0) p29652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h73 h75 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29652 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5070,(R (R Z7754 u54 54) u118 118),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1408 u89 89),Z6134,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2261 48),(R Z6861 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3179 u54 54),(R Z7413 u77 77),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5263,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1600 96),(R (R Z6430 u54 54) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),(R Z7043 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3488,Z7504,Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5652,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1843,(R Z6648 u105 105),Z1843,Z1843⟩,⟨(R u49 Z2694 49),(R Z7130 u105 105),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3697,(R (R Z7592 u54 54) u118 118),Z3697,Z3697⟩⟩,⟨⟨Z1178,Z5832,Z1178,Z1178⟩,⟨Z2024,(R (R Z6789 u68 68) u77 77),Z2024,Z2024⟩,⟨Z2993,(R (R (R Z7233 u54 54) u74 74) u118 118),Z2993,Z2993⟩,⟨Z3877,(R (R Z7673 u54 54) u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z267,Z5116,(R Z7780 u105 105),Z267⟩,⟨Z1466,(R (R Z6190 u74 74) u89 89),Z1466,Z1466⟩,⟨Z2308,(R Z6879 u68 68),Z2308,Z2308⟩,⟨Z3260,(R (R (R (R Z7439 u54 54) u77 77) u89 89) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z679,Z5345,Z679,Z679⟩,⟨(R u96 Z1644 96),(R (R Z6508 u89 89) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2474 112),(R Z7076 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3525,Z7522,Z3525,Z3525⟩⟩,⟨⟨Z1022,Z5707,Z1022,Z1022⟩,⟨(R (R Z1894 u5 5) u33 33),Z6700,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2796,(R (R Z7158 u54 54) u118 118),Z2796,Z2796⟩,⟨Z3763,Z7619,Z3763,Z3763⟩⟩,⟨⟨(R u32 Z1203 32),Z5864,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2065 112),(R (R Z6807 u68 68) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,(R (R Z7250 u74 74) u105 105),Z3032,Z3032⟩,⟨Z4773,(R Z7695 u89 89),Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z334,Z5147,Z7805,Z334⟩,⟨(R Z1516 u77 77),(R Z6294 u77 77),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z6960 u89 89),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3333,(R Z7457 u77 77),Z3333,Z3333⟩⟩,⟨⟨(R u75 Z768 75),Z5417,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1723,Z6569,Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z7094,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,Z7543,Z3589,Z3589⟩⟩,⟨⟨Z1070,Z5746,Z1070,Z1070⟩,⟨(R Z1950 u54 54),(R Z6738 u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2838 u115 115),(R (R (R Z7195 u74 74) u77 77) u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3823,(R Z7639 u89 89),Z3823,Z3823⟩⟩,⟨⟨(R u96 Z1245 96),(R (R Z5964 u68 68) u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2156,(R Z6825 u68 68),Z2156,Z2156⟩,⟨Z3081,(R Z7269 u74 74),Z3081,Z3081⟩,⟨Z4913,(R (R (R (R Z7713 u54 54) u89 89) u105 105) u118 118),Z4913,Z4913⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5203,(R Z7830 u105 105),(R Z405 u68 68)⟩,⟨(R u96 Z1556 96),(R Z6344 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),(R (R Z7004 u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3420,(R (R (R Z7482 u54 54) u77 77) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5563,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u3 Z1774 3),Z6606,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7113 u54 54) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3641,Z7570,Z3641,Z3641⟩⟩,⟨⟨Z1126,Z5788,Z1126,Z1126⟩,⟨Z1996,(R (R Z6756 u68 68) u74 74),Z1996,Z1996⟩,⟨Z2946,(R Z7215 u74 74),Z2946,Z2946⟩,⟨Z3859,(R (R Z7655 u54 54) u118 118),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6024 u68 68),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2203,(R (R (R Z6843 u54 54) u68 68) u118 118),Z2203,Z2203⟩,⟨(R Z3131 u57 57),(R Z7288 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩,⟨Z5028,Z7735,Z5028,Z5028⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5077,(R (R Z7762 u54 54) u118 118),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1426 32),(R Z6144 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),(R (R Z6865 u68 68) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3184 u54 54),(R Z7421 u77 77),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5267,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1605 96),Z6444,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7048 u54 54) u74 74) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3495,Z7508,Z3495,Z3495⟩⟩,⟨⟨Z993,Z5679,Z993,Z993⟩,⟨Z1847,Z6664,Z1847,Z1847⟩,⟨(R Z2705 u54 54),Z7134,(R Z2705 u54 54),(R Z2705 u54 54)⟩,⟨Z3704,(R (R Z7600 u54 54) u118 118),Z3704,Z3704⟩⟩,⟨⟨Z1186,Z5845,Z1186,Z1186⟩,⟨(R u48 Z2032 48),(R Z6793 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2997,(R Z7237 u74 74),Z2997,Z2997⟩,⟨Z3881,(R (R Z7680 u54 54) u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z289,Z5126,Z7785,Z289⟩,⟨Z1478,(R Z6204 u74 74),Z1478,Z1478⟩,⟨Z2312,Z6889,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7444 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5375,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1648 96),(R Z6524 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2478 112),(R Z7080 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3536,(R (R Z7526 u54 54) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R Z1038 u68 68),Z5727,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1905,(R Z6719 u68 68),Z1905,Z1905⟩,⟨Z2807,(R (R Z7165 u54 54) u118 118),Z2807,Z2807⟩,⟨Z3769,(R (R Z7624 u54 54) u118 118),Z3769,Z3769⟩⟩,⟨⟨(R u32 Z1216 32),Z5868,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),(R (R Z6811 u68 68) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3046 u115 115),(R Z7255 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4829,(R Z7699 u89 89),Z4829,Z4829⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5164,(R (R Z7810 u54 54) u118 118),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),(R (R Z6308 u77 77) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),(R Z6971 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,(R Z7462 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5459,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6574 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2552 113),(R Z7100 u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3614,(R Z7548 u105 105),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5752,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1957,(R (R (R Z6743 u54 54) u68 68) u118 118),Z1957,Z1957⟩,⟨(R Z2864 u54 54),(R (R Z7199 u74 74) u77 77),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3829,Z7643,Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5980 u68 68),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2179,(R (R Z6829 u68 68) u89 89),Z2179,Z2179⟩,⟨Z3104,(R (R Z7274 u74 74) u105 105),Z3104,Z3104⟩,⟨Z4926,(R (R (R Z7718 u54 54) u89 89) u118 118),Z4926,Z4926⟩⟩⟩,⟨⟨⟨Z478,Z5230,(R (R Z7843 u54 54) u118 118),Z478⟩,⟨(R u96 Z1560 96),(R (R Z6382 u54 54) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),Z7015,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,(R Z7490 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z927,Z5597,Z927,Z927⟩,⟨(R (R Z1812 u97 97) u115 115),Z6614,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2672,Z7117,Z2672,Z2672⟩,⟨Z3654,Z7574,Z3654,Z3654⟩⟩,⟨⟨Z1138,Z5815,Z1138,Z1138⟩,⟨Z2007,(R (R Z6760 u68 68) u74 74),Z2007,Z2007⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7220 u74 74) u105 105),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3863,Z7661,Z3863,Z3863⟩⟩,⟨⟨Z1360,(R Z6044 u77 77),Z1360,Z1360⟩,⟨Z2232,(R Z6847 u68 68),Z2232,Z2232⟩,⟨Z3144,(R (R Z7400 u77 77) u89 89),Z3144,Z3144⟩,⟨Z5058,Z7739,Z5058,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5095,Z7770,(R u3 Z150 3)⟩,⟨(R u96 Z1440 96),Z6156,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z6869 u54 54) u68 68) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,(R Z7426 u77 77),Z3211,Z3211⟩⟩,⟨⟨Z634,Z5287,Z634,Z634⟩,⟨Z1624,Z6458,Z1624,Z1624⟩,⟨(R u48 Z2457 48),(R Z7052 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3503,(R Z7512 u89 89),Z3503,Z3503⟩⟩,⟨⟨Z1005,Z5692,Z1005,Z1005⟩,⟨Z1858,(R (R Z6678 u54 54) u118 118),Z1858,Z1858⟩,⟨(R u113 Z2724 113),(R (R Z7147 u54 54) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3735,Z7608,Z3735,Z3735⟩⟩,⟨⟨Z1191,Z5851,Z1191,Z1191⟩,⟨(R u48 Z2044 48),(R Z6798 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,(R (R Z7242 u74 74) u89 89),Z3006,Z3006⟩,⟨Z3886,Z7684,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5139,(R (R Z7790 u54 54) u118 118),(R (R Z296 u66 66) u69 69)⟩,⟨Z1485,(R Z6212 u74 74),Z1485,Z1485⟩,⟨Z2319,(R (R (R Z6912 u54 54) u74 74) u118 118),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7448 u54 54) u77 77) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z723 u74 74),Z5393,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z6536,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2482 112),(R Z7084 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3557,Z7531,Z3557,Z3557⟩⟩,⟨⟨Z1042,Z5732,Z1042,Z1042⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6724 u68 68) u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2821,Z7169,Z2821,Z2821⟩,⟨Z3793,Z7628,Z3793,Z3793⟩⟩,⟨⟨(R u96 Z1229 96),Z5872,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6817 u68 68),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3051 u115 115),(R (R (R Z7260 u54 54) u74 74) u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4858,(R Z7704 u89 89),Z4858,Z4858⟩⟩⟩,⟨⟨⟨Z354,Z5178,(R (R (R Z7818 u54 54) u105 105) u118 118),Z354⟩,⟨(R u32 Z1532 32),(R (R Z6322 u77 77) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),Z6979,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R Z7467 u77 77),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5505,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1752,Z6586,Z1752,Z1752⟩,⟨(R Z2574 u118 118),Z7105,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3618,(R (R Z7558 u54 54) u118 118),Z3618,Z3618⟩⟩,⟨⟨Z1096,Z5768,Z1096,Z1096⟩,⟨(R Z1971 u118 118),(R Z6747 u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2887 u118 118),(R Z7203 u74 74),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3842,(R (R Z7647 u54 54) u118 118),Z3842,Z3842⟩⟩,⟨⟨Z1316,(R Z5996 u68 68),Z1316,Z1316⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R (R (R Z6834 u54 54) u68 68) u89 89) u118 118),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3109,(R Z7279 u74 74),Z3109,Z3109⟩,⟨Z4953,(R (R (R Z7724 u54 54) u89 89) u118 118),Z4953,Z4953⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5247,(R (R Z7847 u54 54) u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),Z6394,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),(R (R Z7028 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,Z7495,Z3447,Z3447⟩⟩,⟨⟨Z936,Z5618,Z936,Z936⟩,⟨Z1818,Z6624,Z1818,Z1818⟩,⟨(R Z2676 u115 115),(R Z7122 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3666,(R Z7580 u89 89),Z3666,Z3666⟩⟩,⟨⟨(R Z1146 u118 118),Z5824,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2015,(R (R Z6780 u68 68) u77 77),Z2015,Z2015⟩,⟨Z2979,(R Z7224 u74 74),Z2979,Z2979⟩,⟨Z3869,Z7665,Z3869,Z3869⟩⟩,⟨⟨Z1375,(R (R Z6084 u54 54) u118 118),Z1375,Z1375⟩,⟨(R u48 Z2243 48),(R Z6852 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3153,(R (R Z7404 u77 77) u105 105),Z3153,Z3153⟩,⟨Z5062,(R (R Z7743 u54 54) u118 118),Z5062,Z5062⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z5101,Z7775,Z247⟩,⟨(R u96 Z1451 96),Z6168,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2302,(R (R (R Z6875 u54 54) u68 68) u118 118),Z2302,Z2302⟩,⟨Z3235,(R (R Z7434 u77 77) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z671,Z5304,Z671,Z671⟩,⟨(R u32 Z1633 32),Z6492,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2467 48),(R (R Z7071 u77 77) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3514,(R (R (R Z7517 u54 54) u89 89) u118 118),Z3514,Z3514⟩⟩,⟨⟨Z1015,Z5700,Z1015,Z1015⟩,⟨(R Z1870 u68 68),(R (R Z6686 u54 54) u118 118),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2787,(R Z7152 u105 105),Z2787,Z2787⟩,⟨Z3759,(R Z7614 u105 105),Z3759,Z3759⟩⟩,⟨⟨Z1197,Z5857,Z1197,Z1197⟩,⟨(R u48 Z2050 48),(R Z6802 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7246 u74 74) u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4757,(R (R Z7690 u89 89) u105 105),Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5143,(R Z7799 u105 105),(R u3 Z305 3)⟩,⟨Z1507,(R Z6224 u74 74),Z1507,Z1507⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6937 u77 77),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3318,(R Z7453 u77 77),Z3318,Z3318⟩⟩,⟨⟨Z740,Z5411,Z740,Z740⟩,⟨(R u96 Z1656 96),Z6548,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2487 112),(R (R Z7090 u54 54) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3566,Z7536,Z3566,Z3566⟩⟩,⟨⟨(R Z1064 u17 17),Z5742,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1931,(R Z6734 u68 68),Z1931,Z1931⟩,⟨Z2833,(R (R (R Z7191 u74 74) u77 77) u89 89),Z2833,Z2833⟩,⟨Z3801,(R Z7635 u89 89),Z3801,Z3801⟩⟩,⟨⟨(R u96 Z1238 96),Z5951,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2143,(R Z6821 u68 68),Z2143,Z2143⟩,⟨Z3075,(R (R Z7265 u74 74) u105 105),Z3075,Z3075⟩,⟨Z4904,(R Z7709 u89 89),Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z378,Z5186,(R (R (R Z7826 u54 54) u105 105) u118 118),Z378⟩,⟨(R u96 Z1546 96),(R (R (R Z6332 u54 54) u77 77) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),(R Z6988 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3412,(R (R (R Z7474 u54 54) u77 77) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z883,Z5541,Z883,Z883⟩,⟨(R (R Z1761 u66 66) u97 97),Z6599,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2647,Z7109,Z2647,Z2647⟩,⟨Z3633,Z7562,Z3633,Z3633⟩⟩,⟨⟨(R Z1119 u54 54),Z5778,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1980,(R (R Z6752 u68 68) u74 74),Z1980,Z1980⟩,⟨(R u113 Z2921 113),(R (R (R Z7210 u54 54) u74 74) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3852,Z7651,Z3852,Z3852⟩⟩,⟨⟨Z1348,(R (R (R Z6010 u54 54) u68 68) u118 118),Z1348,Z1348⟩,⟨Z2191,(R (R Z6838 u68 68) u89 89),Z2191,Z2191⟩,⟨Z3121,(R (R (R Z7284 u54 54) u74 74) u118 118),Z3121,Z3121⟩,⟨Z4986,(R Z7729 u89 89),Z4986,Z4986⟩⟩⟩,⟨⟨⟨(R u75 (R u73 Z550 73) 75),Z5259,(R u75 (R u73 Z550 73) 75),(R u75 (R u73 Z550 73) 75)⟩,⟨(R u32 Z1580 32),Z6420,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),(R Z7039 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,Z7500,Z3455,Z3455⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5637,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1825,(R (R (R Z6634 u54 54) u105 105) u118 118),Z1825,Z1825⟩,⟨Z2680,(R Z7126 u89 89),Z2680,Z2680⟩,⟨Z3675,(R Z7585 u89 89),Z3675,Z3675⟩⟩,⟨⟨Z1164,Z5828,Z1164,Z1164⟩,⟨Z2019,(R (R Z6784 u68 68) u77 77),Z2019,Z2019⟩,⟨Z2988,(R Z7228 u74 74),Z2988,Z2988⟩,⟨Z3873,(R Z7669 u105 105),Z3873,Z3873⟩⟩,⟨⟨Z1395,(R Z6112 u77 77),Z1395,Z1395⟩,⟨(R u48 Z2254 48),(R Z6857 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,(R Z7409 u77 77),Z3157,Z3157⟩,⟨Z5066,Z7747,Z5066,Z5066⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5071,(R (R Z7759 u54 54) u118 118),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1419 32),Z6136,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),(R Z6862 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3180 u54 54),(R Z7415 u77 77),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z588 u11 11),Z5264,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1601 96),(R (R Z6432 u54 54) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R Z7045 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3489,(R Z7505 u105 105),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5658,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1844,(R Z6652 u105 105),Z1844,Z1844⟩,⟨(R u49 Z2698 49),Z7131,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3699,Z7594,Z3699,Z3699⟩⟩,⟨⟨Z1180,Z5836,Z1180,Z1180⟩,⟨Z2025,(R (R Z6790 u68 68) u77 77),Z2025,Z2025⟩,⟨Z2994,(R Z7234 u74 74),Z2994,Z2994⟩,⟨Z3878,Z7674,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5118,(R Z7781 u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨Z1474,(R Z6194 u74 74),Z1474,Z1474⟩,⟨Z2309,(R Z6880 u68 68),Z2309,Z2309⟩,⟨Z3261,(R (R Z7440 u77 77) u89 89),Z3261,Z3261⟩⟩,⟨⟨Z688,Z5362,Z688,Z688⟩,⟨(R u96 Z1645 96),(R (R (R Z6514 u54 54) u89 89) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z7077 u54 54) u77 77) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,Z7523,Z3528,Z3528⟩⟩,⟨⟨Z1024,Z5710,Z1024,Z1024⟩,⟨(R (R Z1896 u5 5) u33 33),Z6702,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2797,Z7159,Z2797,Z2797⟩,⟨Z3764,Z7621,Z3764,Z3764⟩⟩,⟨⟨(R u32 Z1209 32),Z5865,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z6808 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R Z7251 u74 74),Z3035,Z3035⟩,⟨Z4779,(R Z7696 u89 89),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z336,Z5150,Z7807,Z336⟩,⟨(R (R Z1517 u77 77) u89 89),(R Z6300 u77 77),(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨Z2348,Z6961,Z2348,Z2348⟩,⟨Z3335,(R Z7458 u77 77),Z3335,Z3335⟩⟩,⟨⟨(R u75 Z769 75),Z5433,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6570,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7095,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3595,Z7544,Z3595,Z3595⟩⟩,⟨⟨Z1077,Z5748,Z1077,Z1077⟩,⟨Z1951,(R Z6740 u68 68),Z1951,Z1951⟩,⟨(R Z2839 u115 115),(R (R Z7196 u74 74) u77 77),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3825,(R Z7640 u89 89),Z3825,Z3825⟩⟩,⟨⟨Z1255,(R (R Z5970 u68 68) u77 77),Z1255,Z1255⟩,⟨Z2159,(R Z6826 u68 68),Z2159,Z2159⟩,⟨Z3086,(R Z7270 u74 74),Z3086,Z3086⟩,⟨Z4915,(R (R Z7714 u89 89) u105 105),Z4915,Z4915⟩⟩⟩,⟨⟨⟨Z471,Z5211,(R (R Z7833 u54 54) u118 118),Z471⟩,⟨(R u96 Z1557 96),(R Z6348 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),Z7005,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,(R Z7485 u77 77),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5581,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u3 Z1783 3),Z6608,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2669,Z7114,Z2669,Z2669⟩,⟨Z3644,(R Z7571 u105 105),Z3644,Z3644⟩⟩,⟨⟨Z1127,Z5811,Z1127,Z1127⟩,⟨Z1999,(R (R (R Z6757 u68 68) u74 74) u105 105),Z1999,Z1999⟩,⟨Z2958,(R (R Z7216 u74 74) u89 89),Z2958,Z2958⟩,⟨Z3860,Z7657,Z3860,Z3860⟩⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z6026 u68 68),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2223,(R Z6844 u68 68),Z2223,Z2223⟩,⟨Z3132,(R Z7289 u74 74),Z3132,Z3132⟩,⟨Z5053,(R (R Z7736 u54 54) u118 118),Z5053,Z5053⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5083,Z7765,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1430 32),Z6148,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),(R (R Z6866 u68 68) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3191,(R (R Z7423 u77 77) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z621,Z5270,Z621,Z621⟩,⟨(R u96 Z1606 96),Z6446,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R Z7049 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3496,Z7509,Z3496,Z3496⟩⟩,⟨⟨Z999,Z5681,Z999,Z999⟩,⟨Z1850,Z6672,Z1850,Z1850⟩,⟨(R u113 Z2718 113),(R (R Z7140 u54 54) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3706,(R Z7605 u105 105),Z3706,Z3706⟩⟩,⟨⟨Z1187,Z5846,Z1187,Z1187⟩,⟨(R u48 Z2038 48),(R Z6794 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2998,(R (R Z7239 u74 74) u89 89),Z2998,Z2998⟩,⟨Z3882,(R (R Z7681 u54 54) u118 118),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z293,Z5127,(R (R Z7787 u54 54) u118 118),Z293⟩,⟨Z1482,(R (R Z6206 u74 74) u105 105),Z1482,Z1482⟩,⟨Z2313,(R Z6890 u89 89),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7445 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5389,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1649 96),(R Z6528 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2479 112),(R Z7081 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3540,Z7527,Z3540,Z3540⟩⟩,⟨⟨(R Z1039 u68 68),Z5728,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1911,(R (R Z6720 u68 68) u89 89),Z1911,Z1911⟩,⟨(R Z2813 u51 51),(R (R Z7166 u54 54) u118 118),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3771,(R (R Z7625 u54 54) u118 118),Z3771,Z3771⟩⟩,⟨⟨(R u32 Z1218 32),Z5869,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R (R (R Z6813 u54 54) u68 68) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3047 u115 115),(R Z7257 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4831,(R (R (R Z7700 u54 54) u89 89) u118 118),Z4831,Z4831⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5167,(R (R Z7811 u54 54) u118 118),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),(R Z6310 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),Z6972,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3375,(R (R (R Z7463 u54 54) u77 77) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5480,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6580,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2556 113),Z7101,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,(R Z7551 u105 105),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5764,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1959,(R Z6744 u68 68),Z1959,Z1959⟩,⟨Z2865,(R (R Z7200 u74 74) u77 77),Z2865,Z2865⟩,⟨Z3830,Z7644,Z3830,Z3830⟩⟩,⟨⟨Z1307,(R (R Z5988 u68 68) u89 89),Z1307,Z1307⟩,⟨(R Z2183 u105 105),(R (R Z6830 u68 68) u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3105,(R (R Z7276 u74 74) u105 105),Z3105,Z3105⟩,⟨Z4930,(R Z7719 u89 89),Z4930,Z4930⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5236,(R (R Z7844 u54 54) u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6384 u54 54) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2399,(R (R (R Z7017 u54 54) u105 105) u118 118),Z2399,Z2399⟩,⟨Z3439,Z7491,Z3439,Z3439⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5601,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6616,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2673,(R Z7118 u89 89),Z2673,Z2673⟩,⟨Z3660,Z7575,Z3660,Z3660⟩⟩,⟨⟨(R Z1143 u118 118),Z5816,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2009,(R (R Z6761 u68 68) u74 74),Z2009,Z2009⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7221 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3864,(R (R Z7662 u54 54) u118 118),Z3864,Z3864⟩⟩,⟨⟨Z1364,Z6052,Z1364,Z1364⟩,⟨(R u75 Z2233 75),(R Z6848 u68 68),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3147,(R Z7401 u77 77),Z3147,Z3147⟩,⟨Z5059,Z7740,Z5059,Z5059⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z5096,(R (R Z7771 u54 54) u118 118),Z158⟩,⟨(R u96 Z1444 96),Z6158,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),(R Z6870 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,(R Z7428 u77 77),Z3222,Z3222⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5293,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6466 u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),(R Z7068 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3506,(R Z7513 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1008,Z5694,Z1008,Z1008⟩,⟨Z1865,(R (R Z6680 u54 54) u118 118),Z1865,Z1865⟩,⟨(R u113 Z2725 113),Z7149,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3741,Z7609,Z3741,Z3741⟩⟩,⟨⟨Z1192,Z5852,Z1192,Z1192⟩,⟨(R u48 Z2045 48),(R (R Z6799 u68 68) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),Z3009,Z3009⟩,⟨Z4733,Z7687,Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5140,Z7793,(R (R Z298 u66 66) u69 69)⟩,⟨Z1486,(R (R (R Z6214 u54 54) u74 74) u118 118),Z1486,Z1486⟩,⟨Z2329,(R Z6914 u74 74),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7450 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z724,Z5394,Z724,Z724⟩,⟨(R u96 Z1653 96),Z6538,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2483 112),Z7085,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3559,(R Z7532 u105 105),Z3559,Z3559⟩⟩,⟨⟨Z1044,Z5733,Z1044,Z1044⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z6726 u54 54) u68 68) u118 118),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2822,(R (R Z7188 u74 74) u77 77),Z2822,Z2822⟩,⟨Z3794,Z7629,Z3794,Z3794⟩⟩,⟨⟨(R u96 Z1232 96),Z5883,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6818 u68 68) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3052,(R Z7261 u74 74),Z3052,Z3052⟩,⟨Z4875,(R (R Z7705 u89 89) u105 105),Z4875,Z4875⟩⟩⟩,⟨⟨⟨Z365,Z5183,(R (R (R Z7823 u54 54) u105 105) u118 118),Z365⟩,⟨(R u32 Z1533 32),(R (R Z6324 u77 77) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),Z6980,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,(R (R (R (R Z7469 u54 54) u77 77) u105 105) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5514,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1755,Z6588,Z1755,Z1755⟩,⟨Z2628,Z7106,Z2628,Z2628⟩,⟨Z3619,(R (R Z7559 u54 54) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z1100,Z5770,Z1100,Z1100⟩,⟨(R Z1974 u118 118),(R (R (R Z6749 u68 68) u74 74) u77 77),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2890 u118 118),(R Z7205 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3847,Z7648,Z3847,Z3847⟩⟩,⟨⟨Z1317,(R (R Z6002 u68 68) u105 105),Z1317,Z1317⟩,⟨(R (R Z2187 u74 74) u105 105),(R (R Z6835 u68 68) u89 89),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3113,(R Z7280 u74 74),Z3113,Z3113⟩,⟨Z4959,(R (R (R Z7725 u54 54) u89 89) u118 118),Z4959,Z4959⟩⟩⟩,⟨⟨⟨(R u75 (R u73 Z539 73) 75),Z5253,(R (R Z7848 u54 54) u118 118),(R u75 (R u73 Z539 73) 75)⟩,⟨(R u32 Z1576 32),Z6403,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R (R Z7029 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,(R (R Z7496 u54 54) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u3 Z942 3),Z5624,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1819,Z6626,Z1819,Z1819⟩,⟨(R Z2677 u115 115),(R (R (R Z7123 u54 54) u89 89) u118 118),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3668,(R Z7582 u89 89),Z3668,Z3668⟩⟩,⟨⟨(R Z1147 u118 118),Z5825,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2016,(R (R Z6781 u68 68) u77 77),Z2016,Z2016⟩,⟨Z2982,(R Z7225 u74 74),Z2982,Z2982⟩,⟨Z3870,Z7666,Z3870,Z3870⟩⟩,⟨⟨(R Z1383 u11 11),Z6090,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2247 48),(R Z6853 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3154,(R (R (R Z7406 u54 54) u77 77) u118 118),Z3154,Z3154⟩,⟨Z5063,Z7744,Z5063,Z5063⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z5103,(R (R (R Z7777 u54 54) u105 105) u118 118),Z261⟩,⟨(R u96 Z1452 96),(R (R Z6174 u74 74) u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2304,(R (R (R Z6876 u54 54) u68 68) u118 118),Z2304,Z2304⟩,⟨Z3236,(R (R Z7435 u77 77) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z676,Z5305,Z676,Z676⟩,⟨(R u32 Z1636 32),(R Z6496 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),(R Z7072 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3521,(R Z7518 u89 89),Z3521,Z3521⟩⟩,⟨⟨Z1016,Z5702,Z1016,Z1016⟩,⟨Z1871,(R (R Z6688 u54 54) u118 118),Z1871,Z1871⟩,⟨Z2789,(R (R (R Z7153 u54 54) u105 105) u118 118),Z2789,Z2789⟩,⟨Z3760,(R Z7615 u105 105),Z3760,Z3760⟩⟩,⟨⟨Z1198,Z5859,Z1198,Z1198⟩,⟨(R u112 Z2058 112),(R Z6804 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7247 u74 74) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4761,(R Z7691 u89 89),Z4761,Z4761⟩⟩⟩,⟨⟨⟨Z308,Z5144,(R Z7800 u105 105),Z308⟩,⟨(R (R Z1513 u77 77) u89 89),(R Z6226 u74 74),(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R (R Z6941 u54 54) u77 77) u118 118),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3322,(R (R Z7454 u77 77) u105 105),Z3322,Z3322⟩⟩,⟨⟨(R Z747 u11 11),Z5412,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1657 96),(R (R Z6550 u54 54) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7091,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3572,(R Z7539 u105 105),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5743,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1945 u54 54),(R Z6735 u68 68),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2834 u115 115),(R (R Z7192 u74 74) u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3820,(R (R Z7636 u89 89) u105 105),Z3820,Z3820⟩⟩,⟨⟨(R u96 Z1241 96),(R Z5956 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,(R (R Z6822 u68 68) u105 105),Z2144,Z2144⟩,⟨Z3077,(R Z7266 u74 74),Z3077,Z3077⟩,⟨Z4906,(R Z7710 u89 89),Z4906,Z4906⟩⟩⟩,⟨⟨⟨Z379,Z5189,(R Z7827 u105 105),Z379⟩,⟨(R u96 Z1547 96),(R Z6336 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2377 112),Z6992,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3415,(R (R (R Z7479 u54 54) u77 77) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z894,Z5543,Z894,Z894⟩,⟨(R (R Z1762 u66 66) u97 97),Z6600,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2648,Z7110,Z2648,Z2648⟩,⟨Z3635,Z7563,Z3635,Z3635⟩⟩,⟨⟨(R Z1121 u54 54),Z5783,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1989,(R (R (R Z6753 u68 68) u74 74) u89 89),Z1989,Z1989⟩,⟨(R u113 Z2924 113),(R Z7211 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3854,Z7652,Z3854,Z3854⟩⟩,⟨⟨Z1351,(R (R (R Z6012 u54 54) u68 68) u118 118),Z1351,Z1351⟩,⟨Z2192,(R Z6839 u68 68),Z2192,Z2192⟩,⟨Z3125,(R (R (R Z7285 u54 54) u74 74) u118 118),Z3125,Z3125⟩,⟨Z5001,(R Z7732 u89 89),Z5001,Z5001⟩⟩⟩,⟨⟨⟨(R u75 (R u73 Z551 73) 75),Z5260,(R u75 (R u73 Z551 73) 75),(R u75 (R u73 Z551 73) 75)⟩,⟨(R u32 Z1581 32),(R Z6422 u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R Z7040 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R Z7501 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z967,Z5643,Z967,Z967⟩,⟨Z1828,(R (R (R Z6636 u54 54) u105 105) u118 118),Z1828,Z1828⟩,⟨Z2681,(R Z7127 u89 89),Z2681,Z2681⟩,⟨Z3677,Z7589,Z3677,Z3677⟩⟩,⟨⟨Z1173,Z5829,Z1173,Z1173⟩,⟨Z2020,(R (R (R Z6786 u68 68) u77 77) u105 105),Z2020,Z2020⟩,⟨Z2989,(R Z7229 u74 74),Z2989,Z2989⟩,⟨Z3874,(R Z7670 u105 105),Z3874,Z3874⟩⟩,⟨⟨(R u75 Z1403 75),Z6118,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2255 48),(R (R (R Z6858 u54 54) u68 68) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R Z7410 u77 77),Z3158,Z3158⟩,⟨Z5067,(R (R (R Z7749 u54 54) u105 105) u118 118),Z5067,Z5067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5072,(R (R Z7760 u54 54) u118 118),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1420 32),Z6140,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),(R (R Z6863 u68 68) u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R (R (R Z7418 u54 54) u77 77) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R Z590 u11 11),Z5265,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1602 96),Z6436,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),(R (R Z7046 u74 74) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3491,Z7506,Z3491,Z3491⟩⟩,⟨⟨Z989,Z5661,Z989,Z989⟩,⟨Z1845,(R (R Z6654 u54 54) u118 118),Z1845,Z1845⟩,⟨(R u49 Z2699 49),(R (R Z7132 u54 54) u118 118),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3701,Z7597,Z3701,Z3701⟩⟩,⟨⟨Z1181,Z5841,Z1181,Z1181⟩,⟨Z2027,(R (R Z6791 u68 68) u77 77),Z2027,Z2027⟩,⟨Z2995,(R Z7235 u74 74),Z2995,Z2995⟩,⟨Z3879,(R (R Z7678 u54 54) u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5120,(R (R Z7782 u54 54) u118 118),(R (R Z272 u2 2) u5 5)⟩,⟨Z1476,(R Z6198 u74 74),Z1476,Z1476⟩,⟨Z2310,(R Z6883 u68 68),Z2310,Z2310⟩,⟨Z3262,(R (R Z7442 u77 77) u89 89),Z3262,Z3262⟩⟩,⟨⟨Z695,Z5368,Z695,Z695⟩,⟨(R u96 Z1646 96),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2476 112),(R Z7078 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,(R Z7524 u105 105),Z3531,Z3531⟩⟩,⟨⟨(R Z1036 u68 68),Z5712,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6710,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2801,(R (R Z7163 u54 54) u118 118),Z2801,Z2801⟩,⟨Z3765,Z7622,Z3765,Z3765⟩⟩,⟨⟨(R u32 Z1212 32),Z5866,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),(R Z6809 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3037,(R (R (R Z7252 u54 54) u74 74) u118 118),Z3037,Z3037⟩,⟨Z4786,(R Z7697 u89 89),Z4786,Z4786⟩⟩⟩,⟨⟨⟨Z346,Z5152,(R (R Z7808 u54 54) u118 118),Z346⟩,⟨(R (R Z1518 u77 77) u89 89),(R Z6302 u77 77),(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u48 Z2349 48),(R (R Z6966 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,(R Z7459 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R Z774 u77 77),Z5436,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6571,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2550 113),(R Z7096 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3596,Z7545,Z3596,Z3596⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5749,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1954,(R (R Z6741 u68 68) u105 105),Z1954,Z1954⟩,⟨Z2840,(R (R (R (R Z7197 u54 54) u74 74) u77 77) u118 118),Z2840,Z2840⟩,⟨Z3827,(R Z7641 u89 89),Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z5972 u68 68) u77 77),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2162,(R Z6827 u68 68),Z2162,Z2162⟩,⟨Z3101,(R Z7271 u74 74),Z3101,Z3101⟩,⟨Z4916,(R (R Z7716 u89 89) u105 105),Z4916,Z4916⟩⟩⟩,⟨⟨⟨Z472,Z5217,(R (R Z7834 u54 54) u118 118),Z472⟩,⟨(R u96 Z1558 96),Z6354,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),Z7007,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,(R Z7488 u77 77),Z3434,Z3434⟩⟩,⟨⟨Z920,Z5583,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6610 u54 54) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2670,Z7115,Z2670,Z2670⟩,⟨Z3647,Z7572,Z3647,Z3647⟩⟩,⟨⟨Z1129,Z5812,Z1129,Z1129⟩,⟨Z2002,(R (R Z6758 u68 68) u74 74),Z2002,Z2002⟩,⟨Z2959,(R Z7217 u74 74),Z2959,Z2959⟩,⟨Z3861,Z7659,Z3861,Z3861⟩⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z6028 u68 68),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u75 Z2224 75),(R Z6845 u68 68),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3133,(R Z7398 u77 77),Z3133,Z3133⟩,⟨Z5056,Z7737,Z5056,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5089,Z7768,(R u3 Z146 3)⟩,⟨(R u32 Z1431 32),(R (R Z6150 u54 54) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R (R Z6867 u68 68) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3208 u118 118),(R Z7424 u77 77),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z622,Z5272,Z622,Z622⟩,⟨(R u96 Z1607 96),Z6448,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),(R Z7050 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3500,Z7510,Z3500,Z3500⟩⟩,⟨⟨Z1002,Z5684,Z1002,Z1002⟩,⟨Z1852,(R (R Z6674 u54 54) u118 118),Z1852,Z1852⟩,⟨(R u113 Z2719 113),(R Z7145 u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3708,Z7606,Z3708,Z3708⟩⟩,⟨⟨Z1188,Z5847,Z1188,Z1188⟩,⟨(R u48 Z2039 48),(R (R Z6795 u68 68) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R (R Z7240 u74 74) u89 89),Z2999,Z2999⟩,⟨Z3884,Z7682,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5137,(R (R Z7788 u54 54) u118 118),(R (R Z294 u66 66) u69 69)⟩,⟨Z1483,(R (R Z6208 u74 74) u105 105),Z1483,Z1483⟩,⟨Z2314,Z6891,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7446 u77 77) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5391,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1650 96),(R Z6532 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2480 112),Z7082,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3553,Z7528,Z3553,Z3553⟩⟩,⟨⟨(R Z1040 u68 68),Z5730,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6721 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2815,Z7167,Z2815,Z2815⟩,⟨Z3773,(R (R Z7626 u54 54) u118 118),Z3773,Z3773⟩⟩,⟨⟨(R u32 Z1219 32),Z5870,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,(R Z6814 u68 68),Z2084,Z2084⟩,⟨(R Z3049 u115 115),(R (R Z7258 u74 74) u105 105),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4848,(R Z7701 u89 89),Z4848,Z4848⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5172,Z7813,(R Z351 u67 67)⟩,⟨(R u32 Z1523 32),(R Z6314 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),Z6976,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3376,(R Z7464 u77 77),Z3376,Z3376⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5501,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,(R (R Z6582 u54 54) u118 118),Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R (R Z7102 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3616,(R (R Z7552 u54 54) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5765,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1963,(R Z6745 u68 68),Z1963,Z1963⟩,⟨(R Z2866 u54 54),(R (R Z7201 u74 74) u77 77),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3831,(R Z7645 u105 105),Z3831,Z3831⟩⟩,⟨⟨Z1309,(R Z5990 u68 68),Z1309,Z1309⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z6831 u68 68) u89 89),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3107,(R (R Z7277 u74 74) u105 105),Z3107,Z3107⟩,⟨Z4932,(R Z7720 u89 89),Z4932,Z4932⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5240,(R (R Z7845 u54 54) u118 118),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z6388,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R (R Z7022 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,Z7493,Z3445,Z3445⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5603,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6618,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2674,(R Z7120 u89 89),Z2674,Z2674⟩,⟨Z3663,Z7576,Z3663,Z3663⟩⟩,⟨⟨(R Z1144 u118 118),Z5820,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2010,(R (R Z6763 u68 68) u74 74),Z2010,Z2010⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7222 u54 54) u74 74) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3866,Z7663,Z3866,Z3866⟩⟩,⟨⟨Z1371,(R Z6074 u105 105),Z1371,Z1371⟩,⟨(R u75 Z2235 75),(R (R Z6849 u68 68) u105 105),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3150,(R Z7402 u77 77),Z3150,Z3150⟩,⟨Z5060,(R Z7741 u105 105),Z5060,Z5060⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z5097,Z7773,Z159⟩,⟨(R u96 Z1446 96),Z6160,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),(R Z6873 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3228,(R (R (R Z7429 u54 54) u77 77) u118 118),Z3228,Z3228⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5298,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),(R (R Z6474 u54 54) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),(R Z7069 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3510,(R Z7514 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1010,Z5696,Z1010,Z1010⟩,⟨(R Z1866 u68 68),(R (R Z6682 u54 54) u118 118),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2726 113),Z7150,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3756,Z7611,Z3756,Z3756⟩⟩,⟨⟨Z1193,Z5855,Z1193,Z1193⟩,⟨(R u48 Z2047 48),(R Z6800 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3018,(R (R Z7244 u74 74) u89 89),Z3018,Z3018⟩,⟨Z4751,(R Z7688 u89 89),Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5141,(R Z7797 u105 105),(R Z299 u66 66)⟩,⟨Z1490,(R (R (R Z6216 u54 54) u74 74) u118 118),Z1490,Z1490⟩,⟨Z2335,(R Z6916 u74 74),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7451 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z738,Z5400,Z738,Z738⟩,⟨(R u96 Z1654 96),(R Z6542 u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2484 112),Z7087,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3560,(R (R Z7534 u54 54) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z1051,Z5738,Z1051,Z1051⟩,⟨Z1924,(R Z6728 u68 68),Z1924,Z1924⟩,⟨Z2823,(R (R Z7189 u74 74) u77 77),Z2823,Z2823⟩,⟨Z3799,(R Z7633 u89 89),Z3799,Z3799⟩⟩,⟨⟨(R u96 Z1235 96),(R Z5887 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6819 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3054,(R Z7263 u74 74),Z3054,Z3054⟩,⟨Z4900,(R (R (R Z7707 u54 54) u89 89) u118 118),Z4900,Z4900⟩⟩⟩,⟨⟨⟨Z375,Z5184,(R (R (R Z7824 u54 54) u105 105) u118 118),Z375⟩,⟨(R u32 Z1534 32),(R Z6328 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),(R Z6986 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R (R Z7470 u77 77) u105 105),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5537,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u97 97),Z6590,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2645,(R Z7107 u89 89),Z2645,Z2645⟩,⟨Z3620,(R (R Z7560 u54 54) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z1101,Z5771,Z1101,Z1101⟩,⟨(R Z1976 u118 118),(R (R Z6750 u68 68) u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2891,(R Z7207 u74 74),Z2891,Z2891⟩,⟨Z3848,Z7649,Z3848,Z3848⟩⟩,⟨⟨Z1327,(R (R Z6004 u68 68) u105 105),Z1327,Z1327⟩,⟨(R Z2188 u74 74),(R (R Z6836 u68 68) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3114,(R Z7282 u74 74),Z3114,Z3114⟩,⟨Z4980,(R (R (R Z7726 u54 54) u89 89) u118 118),Z4980,Z4980⟩⟩⟩,⟨⟨⟨(R u75 (R u73 Z541 73) 75),Z5257,(R u75 (R u73 Z541 73) 75),(R u75 (R u73 Z541 73) 75)⟩,⟨(R u32 Z1578 32),(R Z6408 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R (R Z7030 u54 54) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3452,Z7497,Z3452,Z3452⟩⟩,⟨⟨(R u3 Z944 3),Z5627,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1821,Z6628,Z1821,Z1821⟩,⟨(R Z2678 u115 115),(R Z7124 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3670,(R (R (R Z7583 u54 54) u89 89) u118 118),Z3670,Z3670⟩⟩,⟨⟨Z1148,Z5826,Z1148,Z1148⟩,⟨Z2017,(R (R (R Z6782 u68 68) u77 77) u89 89),Z2017,Z2017⟩,⟨Z2984,(R Z7226 u74 74),Z2984,Z2984⟩,⟨Z3871,(R Z7667 u105 105),Z3871,Z3871⟩⟩,⟨⟨(R Z1385 u11 11),(R Z6102 u74 74),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2248 48),(R Z6855 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3155,(R Z7407 u77 77),Z3155,Z3155⟩,⟨Z5064,Z7745,Z5064,Z5064⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z5104,(R Z7778 u105 105),Z262⟩,⟨(R u96 Z1456 96),(R Z6178 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2305,(R (R (R Z6877 u54 54) u68 68) u118 118),Z2305,Z2305⟩,⟨Z3248,(R (R (R Z7437 u77 77) u89 89) u105 105),Z3248,Z3248⟩⟩,⟨⟨Z677,Z5306,Z677,Z677⟩,⟨(R u32 Z1642 32),(R Z6504 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R Z7073 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3522,(R Z7520 u89 89),Z3522,Z3522⟩⟩,⟨⟨Z1017,Z5704,Z1017,Z1017⟩,⟨Z1879,Z6692,Z1879,Z1879⟩,⟨Z2790,(R Z7154 u105 105),Z2790,Z2790⟩,⟨Z3761,(R Z7617 u105 105),Z3761,Z3761⟩⟩,⟨⟨Z1199,Z5861,Z1199,Z1199⟩,⟨(R u112 Z2061 112),(R Z6805 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3028,(R Z7248 u74 74),Z3028,Z3028⟩,⟨Z4763,(R (R (R Z7692 u54 54) u89 89) u118 118),Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z309,Z5145,(R Z7802 u105 105),Z309⟩,⟨(R Z1514 u89 89),(R Z6230 u74 74),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R Z2345 u77 77),(R (R Z6954 u54 54) u118 118),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3328,(R Z7455 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z749 u11 11),Z5414,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1658 96),(R (R Z6552 u54 54) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2507 113),Z7092,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3578,(R (R Z7541 u54 54) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5744,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1946,(R Z6736 u68 68),Z1946,Z1946⟩,⟨(R Z2835 u115 115),(R (R Z7193 u74 74) u77 77),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3821,(R Z7637 u89 89),Z3821,Z3821⟩⟩,⟨⟨(R u96 Z1242 96),(R Z5960 u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,(R Z6823 u68 68),Z2145,Z2145⟩,⟨Z3078,(R (R (R Z7267 u54 54) u74 74) u118 118),Z3078,Z3078⟩,⟨Z4908,(R Z7711 u89 89),Z4908,Z4908⟩⟩⟩,⟨⟨⟨Z403,Z5192,(R Z7828 u105 105),Z403⟩,⟨(R u96 Z1548 96),(R Z6338 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),(R (R Z6996 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3417,(R (R (R Z7480 u54 54) u77 77) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5560,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6602 u105 105),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7111 u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3637,Z7566,Z3637,Z3637⟩⟩,⟨⟨Z1122,Z5785,Z1122,Z1122⟩,⟨Z1990,(R (R Z6754 u68 68) u74 74),Z1990,Z1990⟩,⟨(R u113 Z2930 113),(R Z7212 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3855,(R Z7653 u105 105),Z3855,Z3855⟩⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z6016 u68 68),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2200,(R Z6840 u68 68),Z2200,Z2200⟩,⟨(R Z3126 u57 57),(R (R (R Z7286 u54 54) u74 74) u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩,⟨Z5005,Z7733,Z5005,Z5005⟩⟩⟩,⟨⟨⟨(R u75 (R u73 Z554 73) 75),Z5261,(R u75 (R u73 Z554 73) 75),(R u75 (R u73 Z554 73) 75)⟩,⟨(R u32 Z1582 32),(R Z6424 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R Z7041 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,Z7502,Z3460,Z3460⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5646,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1832,(R Z6640 u105 105),Z1832,Z1832⟩,⟨(R u49 Z2692 49),Z7128,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3680,(R Z7590 u105 105),Z3680,Z3680⟩⟩,⟨⟨Z1175,Z5830,Z1175,Z1175⟩,⟨Z2021,(R (R Z6787 u68 68) u77 77),Z2021,Z2021⟩,⟨Z2990,(R Z7230 u74 74),Z2990,Z2990⟩,⟨Z3875,(R Z7671 u105 105),Z3875,Z3875⟩⟩,⟨⟨Z1404,Z6120,Z1404,Z1404⟩,⟨(R u48 Z2259 48),(R Z6859 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3164,(R Z7411 u77 77),Z3164,Z3164⟩,⟨Z5068,(R Z7750 u105 105),Z5068,Z5068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5075,(R (R Z7761 u54 54) u118 118),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1425 32),(R Z6142 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),(R (R (R (R Z6864 u54 54) u68 68) u105 105) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3182 u54 54),(R Z7419 u77 77),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z591,Z5266,Z591,Z591⟩,⟨(R u96 Z1603 96),Z6440,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R Z7047 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3493,(R (R Z7507 u54 54) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z992,Z5671,Z992,Z992⟩,⟨Z1846,(R (R Z6656 u54 54) u118 118),Z1846,Z1846⟩,⟨(R u49 Z2700 49),Z7133,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3703,(R Z7598 u105 105),Z3703,Z3703⟩⟩,⟨⟨Z1185,Z5842,Z1185,Z1185⟩,⟨Z2028,(R (R Z6792 u68 68) u77 77),Z2028,Z2028⟩,⟨Z2996,(R Z7236 u74 74),Z2996,Z2996⟩,⟨Z3880,(R (R Z7679 u54 54) u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z288,Z5122,Z7783,Z288⟩,⟨Z1477,(R Z6202 u74 74),Z1477,Z1477⟩,⟨Z2311,Z6888,Z2311,Z2311⟩,⟨Z3264,(R (R Z7443 u77 77) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z697,Z5374,Z697,Z697⟩,⟨(R u96 Z1647 96),(R Z6520 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),(R Z7079 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3533,Z7525,Z3533,Z3533⟩⟩,⟨⟨Z1037,Z5720,Z1037,Z1037⟩,⟨Z1899,Z6712,Z1899,Z1899⟩,⟨Z2802,(R (R Z7164 u54 54) u118 118),Z2802,Z2802⟩,⟨Z3767,(R (R Z7623 u54 54) u118 118),Z3767,Z3767⟩⟩,⟨⟨(R u32 Z1215 32),Z5867,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),(R Z6810 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,(R Z7253 u74 74),Z3044,Z3044⟩,⟨Z4812,(R (R Z7698 u89 89) u105 105),Z4812,Z4812⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5160,(R (R Z7809 u54 54) u118 118),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),(R Z6304 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),Z6967,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,(R Z7460 u77 77),Z3339,Z3339⟩⟩,⟨⟨Z777,Z5453,Z777,Z777⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6572,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2551 113),Z7097,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,(R (R (R Z7547 u54 54) u105 105) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R Z1090 u81 81),Z5750,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1955,(R Z6742 u68 68),Z1955,Z1955⟩,⟨Z2846,(R (R Z7198 u74 74) u77 77),Z2846,Z2846⟩,⟨Z3828,(R Z7642 u89 89),Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5979 u68 68),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2176,(R Z6828 u68 68),Z2176,Z2176⟩,⟨Z3103,(R (R (R (R Z7273 u54 54) u74 74) u105 105) u118 118),Z3103,Z3103⟩,⟨Z4924,(R (R Z7717 u89 89) u105 105),Z4924,Z4924⟩⟩⟩,⟨⟨⟨Z475,Z5224,(R (R Z7836 u54 54) u118 118),Z475⟩,⟨(R u96 Z1559 96),Z6362,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),(R (R Z7011 u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,Z7489,Z3436,Z3436⟩⟩,⟨⟨Z922,Z5595,Z922,Z922⟩,⟨Z1796,(R (R Z6612 u54 54) u118 118),Z1796,Z1796⟩,⟨Z2671,Z7116,Z2671,Z2671⟩,⟨Z3649,(R (R Z7573 u54 54) u118 118),Z3649,Z3649⟩⟩,⟨⟨Z1133,Z5813,Z1133,Z1133⟩,⟨Z2004,(R (R (R (R Z6759 u54 54) u68 68) u74 74) u118 118),Z2004,Z2004⟩,⟨Z2962,(R Z7219 u74 74),Z2962,Z2962⟩,⟨Z3862,(R Z7660 u105 105),Z3862,Z3862⟩⟩,⟨⟨(R Z1359 u74 74),(R Z6042 u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u75 Z2225 75),(R Z6846 u68 68),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3135,(R Z7399 u77 77),Z3135,Z3135⟩,⟨Z5057,Z7738,Z5057,Z5057⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z5091,(R Z7769 u105 105),(R u3 Z149 3)⟩,⟨(R u32 Z1432 32),(R (R Z6152 u54 54) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R (R Z6868 u68 68) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3210 u118 118),(R Z7425 u77 77),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z628,Z5280,Z628,Z628⟩,⟨(R u96 Z1608 96),(R Z6452 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),(R Z7051 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3501,Z7511,Z3501,Z3501⟩⟩,⟨⟨Z1004,Z5686,Z1004,Z1004⟩,⟨Z1856,(R (R Z6676 u54 54) u118 118),Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z7146,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3733,(R (R Z7607 u54 54) u118 118),Z3733,Z3733⟩⟩,⟨⟨Z1190,Z5849,Z1190,Z1190⟩,⟨(R u48 Z2041 48),(R Z6796 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3005,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3005,Z3005⟩,⟨Z3885,Z7683,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5138,(R (R Z7789 u54 54) u118 118),(R (R Z295 u66 66) u69 69)⟩,⟨Z1484,(R Z6210 u74 74),Z1484,Z1484⟩,⟨Z2315,(R (R Z6896 u54 54) u118 118),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7447 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z721 u77 77),Z5392,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1651 96),Z6535,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2481 112),Z7083,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3555,Z7530,Z3555,Z3555⟩⟩,⟨⟨(R Z1041 u68 68),Z5731,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6722 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2817,Z7168,Z2817,Z2817⟩,⟨Z3774,Z7627,Z3774,Z3774⟩⟩,⟨⟨(R u32 Z1221 32),Z5871,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6815 u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3050 u115 115),(R Z7259 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4854,(R Z7702 u89 89),Z4854,Z4854⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5173,Z7814,(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),(R Z6320 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),(R (R Z6977 u54 54) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3393,(R Z7466 u77 77),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5503,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1750,(R (R Z6584 u54 54) u118 118),Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z7104,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3617,(R (R Z7557 u54 54) u118 118),Z3617,Z3617⟩⟩,⟨⟨Z1095,Z5767,Z1095,Z1095⟩,⟨Z1968,(R Z6746 u68 68),Z1968,Z1968⟩,⟨Z2876,(R Z7202 u74 74),Z2876,Z2876⟩,⟨Z3832,Z7646,Z3832,Z3832⟩⟩,⟨⟨Z1315,(R Z5992 u68 68),Z1315,Z1315⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R (R Z6832 u68 68) u89 89) u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3108,(R (R (R Z7278 u54 54) u74 74) u118 118),Z3108,Z3108⟩,⟨Z4939,(R (R (R Z7723 u54 54) u89 89) u118 118),Z4939,Z4939⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5242,(R (R Z7846 u54 54) u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),Z6390,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),(R (R Z7027 u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,(R Z7494 u105 105),Z3446,Z3446⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5610,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6622,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z2675 u115 115),(R (R Z7121 u89 89) u105 105),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3665,Z7577,Z3665,Z3665⟩⟩,⟨⟨(R Z1145 u118 118),Z5823,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2014,(R (R Z6779 u68 68) u77 77),Z2014,Z2014⟩,⟨Z2978,(R Z7223 u74 74),Z2978,Z2978⟩,⟨Z3868,Z7664,Z3868,Z3868⟩⟩,⟨⟨Z1373,(R Z6076 u105 105),Z1373,Z1373⟩,⟨(R Z2236 u105 105),(R (R (R Z6851 u54 54) u68 68) u118 118),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3152,(R Z7403 u77 77),Z3152,Z3152⟩,⟨Z5061,Z7742,Z5061,Z5061⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z5100,Z7774,Z161⟩,⟨(R u96 Z1450 96),Z6164,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,(R (R (R Z6874 u54 54) u68 68) u118 118),Z2295,Z2295⟩,⟨Z3234,(R Z7430 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5303,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1631 32),(R (R Z6476 u54 54) u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2466 48),(R Z7070 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3512,(R (R Z7515 u89 89) u105 105),Z3512,Z3512⟩⟩,⟨⟨Z1014,Z5697,Z1014,Z1014⟩,⟨(R Z1869 u68 68),(R (R Z6684 u54 54) u118 118),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2731 u118 118),Z7151,(R Z2731 u118 118),(R Z2731 u118 118)⟩,⟨Z3758,(R (R (R Z7613 u54 54) u105 105) u118 118),Z3758,Z3758⟩⟩,⟨⟨Z1196,Z5856,Z1196,Z1196⟩,⟨(R u48 Z2048 48),(R (R (R Z6801 u54 54) u68 68) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7245 u74 74) u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4755,(R Z7689 u89 89),Z4755,Z4755⟩⟩⟩,⟨⟨⟨Z300,Z5142,(R (R (R Z7798 u54 54) u105 105) u118 118),Z300⟩,⟨Z1501,(R Z6222 u74 74),Z1501,Z1501⟩,⟨(R Z2342 u105 105),(R Z6933 u77 77),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7452 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z739,Z5402,Z739,Z739⟩,⟨(R u96 Z1655 96),Z6546,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2485 112),(R Z7088 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3561,Z7535,Z3561,Z3561⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5741,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1925,(R (R Z6731 u68 68) u74 74),Z1925,Z1925⟩,⟨Z2828,(R (R Z7190 u74 74) u77 77),Z2828,Z2828⟩,⟨Z3800,(R Z7634 u89 89),Z3800,Z3800⟩⟩,⟨⟨(R u96 Z1236 96),(R (R Z5934 u54 54) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,(R Z6820 u68 68),Z2136,Z2136⟩,⟨Z3055,(R Z7264 u74 74),Z3055,Z3055⟩,⟨Z4903,(R Z7708 u89 89),Z4903,Z4903⟩⟩⟩,⟨⟨⟨Z377,Z5185,(R (R (R Z7825 u54 54) u105 105) u118 118),Z377⟩,⟨(R u32 Z1535 32),(R (R (R Z6330 u54 54) u77 77) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,(R (R Z7472 u77 77) u105 105),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5540,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6598,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2646,Z7108,Z2646,Z2646⟩,⟨Z3632,Z7561,Z3632,Z3632⟩⟩,⟨⟨Z1116,Z5772,Z1116,Z1116⟩,⟨Z1977,(R (R Z6751 u68 68) u74 74),Z1977,Z1977⟩,⟨(R Z2892 u118 118),(R Z7209 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3849,Z7650,Z3849,Z3849⟩⟩,⟨⟨Z1333,(R Z6008 u68 68),Z1333,Z1333⟩,⟨Z2189,(R (R Z6837 u68 68) u89 89),Z2189,Z2189⟩,⟨Z3115,(R (R (R Z7283 u54 54) u74 74) u118 118),Z3115,Z3115⟩,⟨Z4984,(R Z7727 u89 89),Z4984,Z4984⟩⟩⟩,⟨⟨⟨(R u75 (R u73 Z542 73) 75),Z5258,(R u75 (R u73 Z542 73) 75),(R u75 (R u73 Z542 73) 75)⟩,⟨(R u32 Z1579 32),Z6416,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),(R (R Z7038 u74 74) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3454,Z7498,Z3454,Z3454⟩⟩,⟨⟨(R u3 Z953 3),Z5634,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1822,(R Z6632 u105 105),Z1822,Z1822⟩,⟨(R Z2679 u115 115),(R Z7125 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3672,(R Z7584 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z1161,Z5827,Z1161,Z1161⟩,⟨Z2018,(R (R Z6783 u68 68) u77 77),Z2018,Z2018⟩,⟨Z2985,(R (R Z7227 u74 74) u89 89),Z2985,Z2985⟩,⟨Z3872,(R (R (R Z7668 u54 54) u105 105) u118 118),Z3872,Z3872⟩⟩,⟨⟨(R u75 Z1394 75),(R Z6110 u77 77),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2249 48),(R (R Z6856 u68 68) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,(R Z7408 u77 77),Z3156,Z3156⟩,⟨Z5065,Z7746,Z5065,Z5065⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z5110,(R Z7779 u105 105),Z263⟩,⟨(R u96 Z1457 96),(R Z6186 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2306,(R Z6878 u68 68),Z2306,Z2306⟩,⟨Z3258,(R (R Z7438 u77 77) u89 89),Z3258,Z3258⟩⟩,⟨⟨Z678,Z5309,Z678,Z678⟩,⟨(R u96 Z1643 96),(R (R Z6506 u89 89) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),(R (R Z7075 u77 77) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3524,(R Z7521 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z1019,Z5706,Z1019,Z1019⟩,⟨(R (R Z1893 u5 5) u33 33),Z6696,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2795,(R Z7155 u105 105),Z2795,Z2795⟩,⟨Z3762,(R (R Z7618 u54 54) u118 118),Z3762,Z3762⟩⟩,⟨⟨Z1200,Z5863,Z1200,Z1200⟩,⟨(R u112 Z2064 112),(R Z6806 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,(R Z7249 u74 74),Z3031,Z3031⟩,⟨Z4767,(R Z7693 u89 89),Z4767,Z4767⟩⟩⟩,⟨⟨⟨Z310,Z5146,(R (R Z7803 u54 54) u118 118),Z310⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6232 u74 74),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6959,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3331,(R (R (R Z7456 u54 54) u77 77) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R u75 Z767 75),Z5416,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1712,Z6558,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z7093,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3579,Z7542,Z3579,Z3579⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5745,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1948 u54 54),(R (R Z6737 u68 68) u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2836 u115 115),(R (R Z7194 u74 74) u77 77),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3822,(R (R (R Z7638 u54 54) u89 89) u118 118),Z3822,Z3822⟩⟩,⟨⟨(R u96 Z1244 96),(R (R Z5962 u68 68) u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,(R (R (R Z6824 u54 54) u68 68) u118 118),Z2146,Z2146⟩,⟨Z3080,(R Z7268 u74 74),Z3080,Z3080⟩,⟨Z4910,(R (R Z7712 u89 89) u105 105),Z4910,Z4910⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5197,(R Z7829 u105 105),(R Z404 u68 68)⟩,⟨(R u96 Z1549 96),(R Z6342 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),Z6999,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3418,(R (R (R Z7481 u54 54) u77 77) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5562,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1765,(R Z6604 u105 105),Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),Z7112,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3639,Z7569,Z3639,Z3639⟩⟩,⟨⟨Z1124,Z5787,Z1124,Z1124⟩,⟨Z1993,(R (R Z6755 u68 68) u74 74),Z1993,Z1993⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7214 u74 74),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3858,Z7654,Z3858,Z3858⟩⟩,⟨⟨(R Z1355 u89 89),(R Z6018 u68 68),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2201,(R (R Z6841 u68 68) u105 105),Z2201,Z2201⟩,⟨(R Z3130 u57 57),(R Z7287 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z5007,(R Z7734 u105 105),Z5007,Z5007⟩⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5262,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1599 96),Z6428,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3465,Z7503,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5649,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1834,(R Z6642 u105 105),Z1834,Z1834⟩,⟨(R u49 Z2693 49),Z7129,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3688,Z7591,Z3688,Z3688⟩⟩,⟨⟨Z1177,Z5831,Z1177,Z1177⟩,⟨Z2022,(R (R (R (R Z6788 u54 54) u68 68) u77 77) u118 118),Z2022,Z2022⟩,⟨Z2991,(R (R Z7231 u74 74) u105 105),Z2991,Z2991⟩,⟨Z3876,(R Z7672 u105 105),Z3876,Z3876⟩⟩,⟨⟨(R u75 Z1406 75),(R Z6128 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2260 48),(R Z6860 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3165,(R (R Z7412 u77 77) u89 89),Z3165,Z3165⟩,⟨Z5069,(R Z7753 u105 105),Z5069,Z5069⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29652 ok29652)
