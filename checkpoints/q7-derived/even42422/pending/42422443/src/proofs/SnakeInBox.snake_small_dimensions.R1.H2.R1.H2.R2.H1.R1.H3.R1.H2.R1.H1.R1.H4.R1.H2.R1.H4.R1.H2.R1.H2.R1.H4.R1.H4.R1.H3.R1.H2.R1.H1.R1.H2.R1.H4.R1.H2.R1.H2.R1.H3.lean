import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s30704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342681) (lf 8560090972305744085012) (lf 57349)) (node (lf 1319055) (lf 92361929850896) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 1116992771199516716) (lf 1597507) (lf 1597507)) (node (lf 16913375466) (lf 1062954526426628132) (lf 16913375466) (lf 16913375466))) (node (node (lf 22541666230281) (lf 117660831105040) (lf 8117477209723059650596) (lf 22541666230281)) (node (lf 92919941079177) (lf 6715371531134182948888) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020455122562727954) (lf 837769591349788726) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130745) (lf 1044942878508122180) (lf 16712130745) (lf 16712130745))) (node (node (lf 3422773267) (lf 102265520603180) (lf 127556905664586) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 9298140881439586730008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 138546787237964) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034753) (lf 101164197019656) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715631349897) (lf 107215269527616) (lf 8117513259410799607882) (lf 101715631349897)) (node (lf 16711622809) (lf 819747494782402600) (lf 16711622809) (lf 16711622809)) (node (lf 15906709733) (lf 860280996711710732) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 115458116829196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3342697) (lf 8707773011286746021908) (lf 1204363)) (node (lf 1319069) (lf 116553870049296) (lf 1319069) (lf 1319069)) (node (lf 1026937276495052932) (lf 116553870311468) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1657395039200723048) (lf 13153894463) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885902347) (lf 83567984271384) (lf 7231925408891845099558) (lf 2885902347)) (node (lf 32438613270539) (lf 83568118562840) (lf 32438613270539) (lf 32438613270539)) (node (lf 6241820741) (lf 1116992771199713334) (lf 6241820741) (lf 6241820741)) (node (lf 16846315707) (lf 1062960575552520266) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 138551552344108) (lf 8707746006181656166450) (lf 46731190542357)) (node (lf 1548453) (lf 783712100156801052) (lf 1548453) (lf 1548453)) (node (lf 51132995575837) (lf 116555749425230) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326211) (lf 8707664918298619166728) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 116559171977294) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 819747498674798632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257831) (lf 990896930777956364) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 7748479264659274694668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3342715) (lf 107763145932836) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1116998268757737488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1908873) (lf 119854284357676) (lf 1908873) (lf 1908873)) (node (lf 16980582643) (lf 891810589130145842) (lf 16980582643) (lf 16980582643))) (node (node (lf 42333143965709) (lf 107212853051420) (lf 107764085456946) (lf 42333143965709)) (node (lf 33538124898317) (lf 819738700300075032) (lf 33538124898317) (lf 33538124898317)) (node (lf 7986667603) (lf 1135009369000869946) (lf 7986667603) (lf 7986667603)) (node (lf 139105067180253) (lf 6789032397843495747592) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117108525670533) (lf 107214598144054) (lf 7748515317645549535288) (lf 117108525670533)) (node (lf 135801968320663) (lf 9150368772665060474908) (lf 135801968320663) (lf 135801968320663)) (node (lf 2105565) (lf 630578720997998600) (lf 2105565) (lf 2105565)) (node (lf 3277077) (lf 6272559594774731063308) (lf 3277077) (lf 3277077))) (node (node (lf 85837127537679366701088780) (lf 117658683834454) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11658900734477227884572) (lf 963862685006004264) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16712016101) (lf 882810540257738772) (lf 16712016101) (lf 16712016101)) (node (lf 3227973) (lf 8707773006888699510796) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 107212584452112) (lf 7231952429390097743908) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1135024762163740688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625469003) (lf 1135002771931103278) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986667575) (lf 990896933730746424) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723143) (lf 963877533110681628) (lf 120958896275516) (lf 5301723143)) (node (lf 855780147877691534) (lf 9150449835259330035736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 189124053745748) (lf 1135012667535769664) (lf 189124053745748) (lf 189124053745748)) (node (lf 2105595) (lf 8707529810309797806088) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 963877535123947578) (lf 8117477222917199183932) (lf 12282159239)) (node (lf 66524279021593) (lf 9150449837458353291292) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 891787499385962504) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 7748371178268217606156) (lf 3522847) (lf 3522847))) (node (node (lf 6936696433977169445004) (lf 83565836697616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 981877085260431400) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 12819136548) (lf 16846250187) (lf 16846250187)) (node (lf 3408207) (lf 8707628896098669903892) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 7231970434992514236436) (lf 155655)) (node (lf 1564827) (lf 954855485616750608) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 954865381221548076) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 12819185706) (lf 7584211023) (lf 7584211023))) (node (node (lf 9740061028098951421958) (lf 13087146000) (lf 8707854084876131860516) (lf 9740061028098951421958)) (node (lf 128104447402121) (lf 756688305516773400) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211795902611) (lf 864791189248278582) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315186360) (lf 909835989198389318) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10134659219) (lf 10939383852) (lf 127558113624156) (lf 10134659219)) (node (lf 12685041829) (lf 756690502258327580) (lf 12685041829) (lf 12685041829)) (node (lf 990912328639266970) (lf 1135023662652096588) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249050817) (lf 111059801817096) (lf 17249050817) (lf 17249050817))) (node (node (lf 828746454143238280) (lf 10939383884) (lf 8707908153360427843666) (lf 828746454143238280)) (node (lf 136901614182553) (lf 92364211585064) (lf 136901614182553) (lf 136901614182553)) (node (lf 15906676933) (lf 860288693293219852) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 7231925394598193938444) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3375473) (lf 8707854076080038838292) (lf 1597587)) (node (lf 1335331) (lf 138546786959376) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 136347495530540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255332435) (lf 13288333382) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476770955) (lf 954870333587488792) (lf 101166478721066) (lf 11476770955)) (node (lf 102816082649227) (lf 1116976278525018136) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785989) (lf 1116992771199991862) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298289549712696230074) (lf 1044950569250971730) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981044251920580612) (lf 107214061273134) (lf 7748542335944778924082) (lf 10182981044251920580612)) (node (lf 1499191) (lf 85767007600668) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 119854284357710) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 7231970428395444469768) (lf 3326217) (lf 3326217))) (node (node (lf 12550627467) (lf 119859854393422) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 837761897184313384) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577781927) (lf 1062954524816015372) (lf 16577781927) (lf 16577781927)) (node (lf 3244349) (lf 7453367388276404027404) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 120957285662756) (lf 13221568645)) (node (lf 15369314469) (lf 117653516156944) (lf 15369314469) (lf 15369314469)) (node (lf 99740291233317385855918146) (lf 1135043453861691436) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980582629) (lf 1044940128856637490) (lf 16980582629) (lf 16980582629))) (node (node (lf 81000834017453136196747268) (lf 878304192388087836) (lf 103366441533496) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 9297978751853001097240) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804116164807) (lf 9150566947541339553850) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980484285) (lf 7748263089678137262088) (lf 16980484285) (lf 16980484285))) (node (node (lf 3691192343) (lf 100066497790006) (lf 8117477220718175928376) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 819740899189112860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 738665112055087112) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 7453151215494289850380) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736230924) (lf 119857707090010) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 954855485617061928) (lf 16980091067) (lf 16980091067)) (node (lf 1117020816129425576) (lf 909832138022010900) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162439) (lf 8707908114877520871436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 13086588944) (lf 8707691955289546227748) (lf 11208302727)) (node (lf 31338833174565) (lf 6420169582758764707864) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458639373) (lf 1135002771931119662) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130743) (lf 882810542942093372) (lf 16712130743) (lf 16712130743))) (node (node (lf 95667109314694) (lf 107212853608476) (lf 111063828348996) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 963853888912982040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 9150539929242110165056) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 6789140484234552836104) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 1135014320964337722) (lf 8707854098070271393852) (lf 1253401)) (node (lf 12416639129) (lf 963856087936237596) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 945830694914506760) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 93467883945996) (lf 3260709) (lf 3260709))) (node (node (lf 8117414155484147122316) (lf 954846689523597328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 9298275998224501112872) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 882810541331480612) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 107762072190996) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 7453367392674450538516) (lf 1138821)) (node (lf 2214830105) (lf 1116985074618007568) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 105558217064492) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 891806191083634730) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268778629) (lf 734172511369134104) (lf 101166210285606) (lf 10268778629)) (node (lf 828755251310133384) (lf 756688307798474776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929206032956583854226) (lf 9298023804341949300790) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332443) (lf 990900782491205702) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013723795) (lf 117660831105068) (lf 7231952437086679138354) (lf 12013723795)) (node (lf 1466533) (lf 756690504405811228) (lf 1466533) (lf 1466533)) (node (lf 1810525) (lf 1135024762163740748) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 129751499767816) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 117658683621452) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232283) (lf 92366493286440) (lf 67624059232283) (lf 67624059232283)) (node (lf 15369543845) (lf 882782499154460684) (lf 15369543845) (lf 15369543845)) (node (lf 3227955) (lf 7453313345080875483148) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 93469494558756) (lf 1409359877)) (node (lf 417827) (lf 1116988373152940048) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 7516831788) (lf 14430036103) (lf 14430036103)) (node (lf 2056435) (lf 15570821224) (lf 2056435) (lf 2056435))) (node (node (lf 11476885643) (lf 89620399128600) (lf 127554758180906) (lf 11476885643)) (node (lf 837765199679471754) (lf 783709903146827800) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916693) (lf 7822284280641524072506) (lf 14295916693) (lf 14295916693)) (node (lf 68726792364093) (lf 1062970465587028060) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268876947) (lf 981891932828155950) (lf 8560280139982768406578) (lf 10268876947)) (node (lf 65424633159703) (lf 981870486713892892) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103053766813) (lf 9298122900026426048596) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375377) (lf 7748515291257270468616) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 138549404860494) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 7822284270745919422504) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642341) (lf 860280997248581652) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408193) (lf 8707745985290935238668) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 7231925407792333471780) (lf 11074183301)) (node (lf 30239724199943) (lf 138546787221520) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 7822284274044454305838) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040021) (lf 882810542673657912) (lf 2040021) (lf 2040021))) (node (node (lf 10470137994) (lf 89620667269148) (lf 115461069619256) (lf 10470137994)) (node (lf 1433647) (lf 9150422813661565763608) (lf 1433647) (lf 1433647)) (node (lf 118211594469526) (lf 963875879145537600) (lf 118211594469526) (lf 118211594469526)) (node (lf 1056891) (lf 6051198663690790535176) (lf 1056891) (lf 1056891))) (node (node (lf 3691175943) (lf 1135014320695902262) (lf 8707908139066776682552) (lf 3691175943)) (node (lf 35737953558553) (lf 837755297698627612) (lf 35737953558553) (lf 35737953558553)) (node (lf 942115) (lf 9127583752) (lf 942115) (lf 942115)) (node (lf 3473693) (lf 6272631652368769122316) (lf 3473693) (lf 3473693))) (node (node (lf 121508719730843) (lf 1135026965952036954) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 1134999473396236328) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315742763) (lf 990896931314827284) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 6789140490831622602772) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 105564055535632) (lf 8707709969688055742500) (lf 11208417415)) (node (lf 57728185999399) (lf 702645109854011416) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322848423038629232654) (lf 9298113871936450363438) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577781943) (lf 1044940129527726140) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 92361929850915) (lf 129755526299716) (lf 10035172900632860393480)) (node (lf 63225878437907) (lf 1134990677303197720) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961290) (lf 9298140903429819285568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023615) (lf 8707601867903835865096) (lf 2023615) (lf 2023615))) (node (node (lf 3825410069) (lf 107215269232704) (lf 7748542345840383574084) (lf 3825410069)) (node (lf 101717107875993) (lf 1134992876326453276) (lf 101717107875993) (lf 101717107875993)) (node (lf 8929278100447367282850) (lf 1044909887320743944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 7748398199865981878284) (lf 3309863) (lf 3309863))) (node (node (lf 778273) (lf 1134990677302771728) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 1116988373152940076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722466349) (lf 909832139095752740) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277139) (lf 120956211920916) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 8707745989688981749780) (lf 1138823)) (node (lf 4362346521) (lf 102258474057744) (lf 4362346521) (lf 4362346521)) (node (lf 11953940561512599404548) (lf 105560632983596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13577380161132323242088) (lf 12819300408) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 878301993096364056) (lf 115459861659686) (lf 1138699)) (node (lf 1044936279962468488) (lf 819738698689380376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5704933445) (lf 100063074943030) (lf 5704933445) (lf 5704933445)) (node (lf 16980599019) (lf 1062958376529264710) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 13087146028) (lf 8707709977384637136946) (lf 14161436819)) (node (lf 12416491669) (lf 8043537106642709839900) (lf 12416491669) (lf 12416491669)) (node (lf 68725718605901) (lf 136347495825484) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227907) (lf 7453286321284087955464) (lf 3227907) (lf 3227907))) (node (node (lf 6107389979) (lf 13087146060) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 6863008542915004121128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 909832137485139980) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 8707691942095406694412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 8707628904894762926116) (lf 2483134469)) (node (lf 1466531) (lf 954863182198259728) (lf 1466531) (lf 1466531)) (node (lf 1630345) (lf 1117009263874179116) (lf 1630345) (lf 1630345)) (node (lf 16577880243) (lf 860288695843356722) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 756694358065217564) (lf 8707709972986590625834) (lf 1155085)) (node (lf 8633913991695749628042) (lf 9297942723055982067736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295802005) (lf 954865381221695546) (lf 14295802005) (lf 14295802005)) (node (lf 114852675792889672121417788) (lf 6051162634893771505672) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 117108525703317) (lf 1135014320159031342) (lf 7748479288848530505784) (lf 117108525703317)) (node (lf 135802102669479) (lf 783712102304301084) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135028616763703452) (lf 9298276022413756923988) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490065) (lf 8707773004689676255240) (lf 3490065) (lf 3490065))) (node (node (lf 51129237020685) (lf 116561319690324) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 9150449844055423057960) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196222757368004648) (lf 860285395295158292) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522881) (lf 8560181039900245147660) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3506559) (lf 8117369123332002562084) (lf 1105927)) (node (lf 100617059377319) (lf 116555749425168) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 954858784151928878) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135043461781422292) (lf 909832140437930040) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 3154255887) (lf 107212853329948) (lf 107764756545596) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 7822284261949826400280) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120885333) (lf 1135012667535753280) (lf 8120885333) (lf 8120885333)) (node (lf 1007727) (lf 7231790284410349322248) (lf 1007727) (lf 1007727))) (node (node (lf 12282175639) (lf 107214866579514) (lf 8117450201319434911804) (lf 12282175639)) (node (lf 66524279136281) (lf 864776895462899740) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 846751503112175624) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 6936714439023520940044) (lf 3408159) (lf 3408159))) (node (node (lf 103914386137229) (lf 138551552344176) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 9150539916047970631720) (lf 532543) (lf 532543)) (node (lf 15906726091) (lf 1062954525352886292) (lf 15906726091) (lf 15906726091)) (node (lf 3293515) (lf 8707601874500905631764) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 10939383824) (lf 8117450188125295378468) (lf 1122313)) (node (lf 57727112224777) (lf 9150287705672744402968) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 1116988373153480750) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147497) (lf 909834883244310596) (lf 8121147497) (lf 8121147497))) (node (node (lf 1224996691971768328) (lf 92369916100648) (lf 127556637229126) (lf 1224996691971768328)) (node (lf 12550856883) (lf 1134990677303214104) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439179) (lf 116553870327884) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 93467615510536) (lf 8658067577) (lf 8658067577))) (node (node (lf 84122774184073) (lf 963877535526600768) (lf 8707908145663846449220) (lf 84122774184073)) (node (lf 12953526425) (lf 9150539909450900865052) (lf 12953526425) (lf 12953526425)) (node (lf 7047258149) (lf 666609717040283660) (lf 7047258149) (lf 7047258149)) (node (lf 3260715) (lf 103363488743436) (lf 3260715) (lf 3260715))) (node (node (lf 188431) (lf 85767007469584) (lf 188431) (lf 188431)) (node (lf 1153027620231151800) (lf 100060658843692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110016824868412175078228012) (lf 990896932388569124) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3178841) (lf 7305712375291212873748) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 8707664924895688933396) (lf 90117)) (node (lf 1564833) (lf 864783491727163408) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 1135007169977434156) (lf 565315) (lf 565315)) (node (lf 138554371817700) (lf 12819152934) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9739988966106397196292) (lf 119857706909712) (lf 8707773020082839044132) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 6862945483724127797272) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438020456222074355730) (lf 7822257256844736544822) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249018089) (lf 1044942872669577284) (lf 17249018089) (lf 17249018089))) (node (node (lf 5570256915) (lf 105564055535660) (lf 129755928952906) (lf 5570256915)) (node (lf 12416606373) (lf 1116976278525575192) (lf 12416606373) (lf 12416606373)) (node (lf 138003542139035) (lf 963886874261880908) (lf 138003542139035) (lf 138003542139035)) (node (lf 8657969217) (lf 103363220307976) (lf 8657969217) (lf 8657969217))) (node (node (lf 6789122479188201341064) (lf 1116999922857476160) (lf 8707809069770579001418) (lf 6789122479188201341064)) (node (lf 106115288604825) (lf 837761893560320040) (lf 106115288604825) (lf 106115288604825)) (node (lf 1908965) (lf 765688908842614796) (lf 1908965) (lf 1908965)) (node (lf 3359023) (lf 120955675049996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3244397) (lf 8117513229723985657876) (lf 1335435)) (node (lf 12953329817) (lf 119852807585808) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 117653516156972) (lf 1630279) (lf 1630279)) (node (lf 1657395039200706664) (lf 13154902084) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033517067) (lf 89620398833688) (lf 7305739406784581795878) (lf 5033517067)) (node (lf 90068884532267570048622626) (lf 954846689523761176) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241820693) (lf 954863184077553718) (lf 6241820693) (lf 6241820693)) (node (lf 16846250203) (lf 1062960569982378058) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182728842672787832836) (lf 878301994572759086) (lf 7453376416366379712562) (lf 10182728842672787832836)) (node (lf 1548437) (lf 819740897712635932) (lf 1548437) (lf 1548437)) (node (lf 68725718556701) (lf 1135023662652096590) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 7231952413996934955016) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 116561319460942) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 9150404808059149271080) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911047) (lf 990868890211549196) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 8560136003903971360780) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 108862657576996) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 1135012667535654928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127556637982856) (lf 1135026961187029036) (lf 127556637982856) (lf 127556637982856)) (node (lf 2040051) (lf 909832140035276850) (lf 2040051) (lf 2040051))) (node (node (lf 42334217707533) (lf 819744752848519196) (lf 115460666966066) (lf 42334217707533)) (node (lf 59927477723179) (lf 7822239225953552613400) (lf 59927477723179) (lf 59927477723179)) (node (lf 5839151127) (lf 963872580610670650) (lf 5839151127) (lf 5839151127)) (node (lf 17249050861) (lf 6936606350433440595976) (lf 17249050861) (lf 17249050861))) (node (node (lf 14295474325) (lf 100066497511478) (lf 8117450199120411656248) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 9297942725255005323292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810593) (lf 860268901815189512) (lf 1810593) (lf 1810593)) (node (lf 3293461) (lf 81373255860236) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 117660831318102) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 92366493548584) (lf 12953559227) (lf 12953559227)) (node (lf 136904835899561) (lf 882786897200971796) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 8707809035685718540300) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 89620666875920) (lf 7748461263454904713252) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 1135043453861691408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 954858784151945262) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130803) (lf 990893079467360312) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 981874339434151964) (lf 127555966140476) (lf 5301985295)) (node (lf 1071961176664260774) (lf 9298023787849274884120) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 189121772027928) (lf 7896161332227578953792) (lf 189121772027928) (lf 189121772027928)) (node (lf 2105591) (lf 6272631650169745866760) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 981886984287633466) (lf 8707773033276978577468) (lf 14429642887)) (node (lf 11511308765289750265880) (lf 9298023790048298139676) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892547) (lf 909832137216704520) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8560027917512914272268) (lf 3178789) (lf 3178789))) (node (node (lf 8117288054694580748428) (lf 819738698689216528) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 9150566937645734903848) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 860285396368900132) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 97866467393556) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 7305757411287486660628) (lf 155659)) (node (lf 1237135) (lf 963862685005709328) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 102262098051116) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 882810541734133802) (lf 7584210991) (lf 7584210991))) (node (node (lf 9740061028098951421956) (lf 136352529055760) (lf 8707908128071660404772) (lf 9740061028098951421956)) (node (lf 101716168319113) (lf 7822176175558769311768) (lf 101716168319113) (lf 101716168319113)) (node (lf 8929206034056162730178) (lf 7822284278442500816950) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056315) (lf 909835982755938374) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 13086867500) (lf 129757136912476) (lf 10403094675)) (node (lf 12685041813) (lf 6715371533333206204444) (lf 12685041813) (lf 12685041813)) (node (lf 1126020867820241050) (lf 981902372551442508) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105593) (lf 115457848393736) (lf 2105593) (lf 2105593))) (node (node (lf 828750302635278472) (lf 13086867532) (lf 8707908158857985982556) (lf 828750302635278472)) (node (lf 9150449853405433495704) (lf 954855485616783400) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15906676901) (lf 828739303625916428) (lf 15906676901) (lf 15906676901)) (node (lf 3506479) (lf 8707664920497642422284) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 8707908119275567382548) (lf 7158066364012550996100)) (node (lf 303139) (lf 954858784151683088) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 138546787221548) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255332403) (lf 13557555274) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 963859940656201752) (lf 103365502009386) (lf 13624254603)) (node (lf 129205167055019) (lf 1134990677302935576) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832804051) (lf 9298276005921082507318) (lf 14832804051) (lf 14832804051)) (node (lf 2072701) (lf 1062964973599031378) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046450943836164) (lf 107214061289518) (lf 8560199075189475590194) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 85767141818396) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 1135026961187029070) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 8117414143935113560072) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 10939662414) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 9297996775047603634216) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 1062926485121916940) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 7748515293456293724172) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 127554355527716) (lf 10000375941)) (node (lf 1026913085091496068) (lf 119852807847952) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99739700883462732043010058) (lf 7822239238048180518958) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980582613) (lf 1062954527366152242) (lf 16980582613) (lf 16980582613))) (node (node (lf 85771370446980) (lf 864780749122306076) (lf 107764488110136) (lf 85771370446980)) (node (lf 59926403915789) (lf 7084387477402337886232) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211661586583) (lf 9298276008120105762874) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980353213) (lf 8117197971152999383048) (lf 16980353213) (lf 16980353213))) (node (node (lf 5838675991) (lf 107214598438966) (lf 8707773031077955321912) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 7822239228152575868956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 860280996443275272) (lf 876647) (lf 876647)) (node (lf 3277083) (lf 7748299120674179547148) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 119859854573658) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 981877083783938088) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 909808494965243924) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 6272631656766815633428) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 107214061027344) (lf 7231970443788607258660) (lf 13355786375)) (node (lf 22542605918217) (lf 6715317487938654404632) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 8043735274921919152174) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880279) (lf 882808887433527356) (lf 16577880279) (lf 16577880279))) (node (node (lf 9346855575561) (lf 1116999920441557020) (lf 115461874925636) (lf 9346855575561)) (node (lf 1466419) (lf 981868287690899480) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 9298113881832055013440) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 6936714436824497684488) (lf 2056431) (lf 2056431))) (node (node (lf 2214797333) (lf 105558217064483) (lf 7453376426261984362564) (lf 2214797333)) (node (lf 16711622839) (lf 981870486714155036) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 990896930509520904) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 6936741460621285212172) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615890572) (lf 963853888912556048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222010401) (lf 864786790262095916) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129722712141) (lf 882795693293994020) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162451) (lf 108861583835156) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 7748515297854340235284) (lf 1204357)) (node (lf 2214830097) (lf 1134999473395925008) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 105558351282220) (lf 1613893) (lf 1613893)) (node (lf 131407344877742) (lf 909832139498405930) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11342520453) (lf 878287699444989976) (lf 103365233573926) (lf 11342520453)) (node (lf 1044936279962468516) (lf 9150341748868272947224) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929206034056095482002) (lf 100060793241654) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 990900776048754758) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 119857706909740) (lf 7231970451485188653106) (lf 14161207443)) (node (lf 1466517) (lf 756690504540028956) (lf 1466517) (lf 1466517)) (node (lf 51133398294605) (lf 119854284357708) (lf 51133398294605) (lf 51133398294605)) (node (lf 3187075) (lf 6936777487219280986120) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 117660831105100) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 1116985074618040360) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 891817738975625228) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 7748461250260765179916) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 6789167521225479897124) (lf 2483101701)) (node (lf 1351843) (lf 1135002771930857488) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 136347495546924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990867) (lf 15570108511) (lf 1990867) (lf 1990867))) (node (node (lf 13624369291) (lf 107212585173016) (lf 129753781469226) (lf 13624369291)) (node (lf 1053944579064422562) (lf 7822203197156533583896) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832804037) (lf 9150449853951027707962) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025499227553884) (lf 1062977068226936936) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537312403) (lf 95668451278894) (lf 8707908135768241799218) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 85769423519772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 981901274516242516) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 8117450172732132589576) (lf 3408145) (lf 3408145))) (node (node (lf 33537051025429) (lf 138551552344142) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 7896071247040891846696) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642281) (lf 12819005460) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 7453376395475658784780) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 7305712384087305895972) (lf 13221666949)) (node (lf 56628540203047) (lf 117653516173328) (lf 56628540203047) (lf 56628540203047)) (node (lf 128657491845314) (lf 9150449847353957941294) (lf 128657491845314) (lf 128657491845314)) (node (lf 2072805) (lf 882806688410271800) (lf 2072805) (lf 2072805))) (node (node (lf 85771370446980) (lf 85767007789084) (lf 120958627840056) (lf 85771370446980)) (node (lf 25841409253391) (lf 9297996766251510611992) (lf 25841409253391) (lf 25841409253391)) (node (lf 135254360342678) (lf 981890277923455040) (lf 135254360342678) (lf 135254360342678)) (node (lf 1056879) (lf 81372987424776) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 864793393975787578) (lf 7305793462074738245692) (lf 5838921751)) (node (lf 66524816023607) (lf 7822257242551085383708) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 860285394489851912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 90169349013516) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 136350381572208) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 7896161319033439420456) (lf 16980091037) (lf 16980091037)) (node (lf 7181262891) (lf 990873288258060308) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 7231862348601457147924) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 107215269134352) (lf 7305793448880598712356) (lf 13355901063)) (node (lf 57727112241161) (lf 702645109988229144) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339945998) (lf 963865985285799982) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577650871) (lf 891820491177246788) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224988445433233416) (lf 92369915838504) (lf 111063962566726) (lf 1224988445433233416)) (node (lf 11289668611578869858322) (lf 954846689524039704) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104575551798932480008470554) (lf 1116998268758130752) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958079) (lf 6272640657369000624136) (lf 1958079) (lf 1958079))) (node (node (lf 2214797321) (lf 105564055650368) (lf 8707773037675025088580) (lf 2214797321)) (node (lf 136901614297257) (lf 963856087936253980) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876069) (lf 1062954524547579912) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 8707628891700623392780) (lf 3424553) (lf 3424553))) (node (node (lf 221207) (lf 756690501989793808) (lf 221207) (lf 221207)) (node (lf 11806492703664705601568) (lf 1135002771930857516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68726792233005) (lf 909817291058266148) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293523) (lf 127553281785876) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 8707754996888236507156) (lf 1204359)) (node (lf 4362346513) (lf 105557411594256) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 1116998268757737516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132323242088) (lf 12348809272) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812045835) (lf 837759151089598488) (lf 120957419880486) (lf 1812045835)) (node (lf 1044936279962452104) (lf 837753097467297816) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5704933397) (lf 1116992771199696950) (lf 5704933397) (lf 5704933397)) (node (lf 16980599003) (lf 1062958370959122502) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 136350381572140) (lf 7305793456577180106802) (lf 7748434236364146507923)) (node (lf 1515685) (lf 756690506821730332) (lf 1515685) (lf 1515685)) (node (lf 51133398229021) (lf 138546787516492) (lf 51133398229021) (lf 51133398229021)) (node (lf 3285391) (lf 7748434226463977652232) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957988797898440714) (lf 136352529055820) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399648939) (lf 7084369471799921393704) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040927463) (lf 909804096918732812) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 7231970430594467725324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 97867541135396) (lf 4630618117)) (node (lf 1351717) (lf 1116992771199516688) (lf 1351717) (lf 1351717)) (node (lf 1908933) (lf 1135023662652096556) (lf 1908933) (lf 1908933)) (node (lf 16846315731) (lf 882810542271004722) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559947) (lf 878294296783290396) (lf 8707746001783609655338) (lf 15944059559947)) (node (lf 33538124898341) (lf 6863008534118911098904) (lf 33538124898341) (lf 33538124898341)) (node (lf 990909030104334484) (lf 981886979388571706) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020102025498287898684) (lf 6272523563778688778248) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10268876933) (lf 837769597188259894) (lf 8117414170323392626744) (lf 10268876933)) (node (lf 135802102669463) (lf 7822203199355556839452) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 1135043453861691504) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 8560280116893024223240) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569877) (lf 1117009268907638868) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 9298023796645367906344) (lf 68723570745373) (lf 68723570745373)) (node (lf 16712016103) (lf 801722103908155412) (lf 16712016103) (lf 16712016103)) (node (lf 3547567) (lf 8707754992490189996044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 8560090981101837107236) (lf 1006706695)) (node (lf 127005875364007) (lf 1117009263874179088) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688581) (lf 963865983540887598) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023543) (lf 909828286174543928) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 954852741669879836) (lf 108864268189756) (lf 5301739535)) (node (lf 96218744414351) (lf 7896071238244798824472) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167513) (lf 954868679756595264) (lf 5839167513) (lf 5839167513)) (node (lf 1007711) (lf 7453151213295266594824) (lf 1007711) (lf 1007711))) (node (node (lf 14429659287) (lf 102265520767034) (lf 8707746011679214305340) (lf 14429659287)) (node (lf 35737953443865) (lf 864776895597117468) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 882810539452432392) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 7231862344203410636812) (lf 3440927) (lf 3440927))) (node (node (lf 121506572181645) (lf 1135043458626453624) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 9298113868637915480104) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 1062930883168428052) (lf 15906726059) (lf 15906726059)) (node (lf 3342667) (lf 91269397528596) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271623) (lf 13086867472) (lf 8560172045895129923620) (lf 13745036271623)) (node (lf 57728185999369) (lf 9297861658262689251352) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 1135002771931398190) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121032761) (lf 945863686705791044) (lf 8121032761) (lf 8121032761))) (node (node (lf 1204243) (lf 1134999476013858856) (lf 129755660517446) (lf 1204243)) (node (lf 12282388627) (lf 954846691403137048) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139091) (lf 117653516173388) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 7231889363602151653384) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715094462601) (lf 981890282822516800) (lf 8707773038774536716358) (lf 101715094462601)) (node (lf 16711688377) (lf 9298113862040845713436) (lf 16711688377) (lf 16711688377)) (node (lf 7315693637) (lf 860277698176778252) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 107761535320076) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 85767141687312) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 954863182198259756) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 138554371817700) (lf 990882084351082532) (lf 138554371817700) (lf 138554371817700)) (node (lf 3211609) (lf 7453286327881157722132) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 7231952420594004721684) (lf 155653)) (node (lf 1269911) (lf 92364077334544) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 864793387331960876) (lf 581699) (lf 581699)) (node (lf 16913375460) (lf 882796792805621798) (lf 16913375460) (lf 16913375460))) (node (node (lf 9740061023700435124228) (lf 119859854393360) (lf 8707809048879858073636) (lf 9740061023700435124228)) (node (lf 101716168335497) (lf 7084306412609045069848) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 9297996782744185028662) (lf 120410953392339) (lf 120410953392339)) (node (lf 17249018041) (lf 1062957277017636932) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570453523) (lf 10939367468) (lf 127557442535506) (lf 5570453523)) (node (lf 12416606357) (lf 1134990677303492632) (lf 12416606357) (lf 12416606357)) (node (lf 138003407855819) (lf 116555749425228) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050873) (lf 107761266884616) (lf 17249050873) (lf 17249050873))) (node (node (lf 720660063086346376) (lf 1135012670153392192) (lf 8707908148962381332554) (lf 720660063086346376)) (node (lf 136902151184553) (lf 864783491727196200) (lf 136902151184553) (lf 136902151184553)) (node (lf 15638241445) (lf 12818939916) (lf 15638241445) (lf 15638241445)) (node (lf 3408175) (lf 127552744914956) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3342701) (lf 8707809040083765051412) (lf 1597579)) (node (lf 1319065) (lf 7516553232) (lf 1319065) (lf 1319065)) (node (lf 12027736550504854511682) (lf 119852807847980) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990771) (lf 13154115652) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 107212584878104) (lf 7305793449980110340134) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 981868287690637336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704818709) (lf 9150539923744552026166) (lf 5704818709) (lf 5704818709)) (node (lf 16846250171) (lf 990907373118521426) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980732527781374738436) (lf 837765199141748782) (lf 7748524321546269409330) (lf 83418980732527781374738436)) (node (lf 1351829) (lf 837755296490553372) (lf 1351829) (lf 1351829)) (node (lf 68725718491165) (lf 981902372551442510) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 7453313342881852227592) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 117658683621454) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9297978760649094119464) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 1044940126306500620) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 8707709956493916209164) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 111061680865316) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 5235114000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 136347495825452) (lf 1663051) (lf 1663051)) (node (lf 2072819) (lf 945860937054306354) (lf 2072819) (lf 2072819))) (node (node (lf 42334217805837) (lf 878301993364799516) (lf 127555295051826) (lf 42334217805837)) (node (lf 59926403964941) (lf 819738702581776408) (lf 59926403964941) (lf 59926403964941)) (node (lf 7986667543) (lf 954865383100809274) (lf 7986667543) (lf 7986667543)) (node (lf 17249050845) (lf 7231754255613330292744) (lf 17249050845) (lf 17249050845))) (node (node (lf 7822122132367603810436) (lf 954863187500105782) (lf 8560172056890246201400) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 6863008536317934354460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17181671584) (lf 666607518017028104) (lf 17181671584) (lf 17181671584)) (node (lf 3326229) (lf 7231790286609372577804) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280076) (lf 1117010368419266646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 1116985074618302504) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241449) (lf 891817739512496148) (lf 15638241449) (lf 15638241449)) (node (lf 3293509) (lf 8560280119092047478796) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 107212852920336) (lf 8117396144929766834212) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 6198808653873847435288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 95665028448302) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712130791) (lf 1044936275599810616) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 981891931620196380) (lf 129754989428796) (lf 11745222795)) (node (lf 1071961176664260750) (lf 83568118824984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 189124053745688) (lf 8043735284817523802176) (lf 189124053745688) (lf 189124053745688)) (node (lf 2105583) (lf 90169080578056) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 102265521045562) (lf 8707809062073997606972) (lf 14429905047)) (node (lf 12953526455) (lf 85767142080540) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 909801897895477256) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 8707601870102859120652) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939732) (lf 864774695634010128) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 1116985074618597416) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 828752497765449764) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 101165002326036) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 7748479269057321205780) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 981877083783626768) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 1116994970222805036) (lf 1630403) (lf 1630403)) (node (lf 7449731119) (lf 882798991828877354) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268778631) (lf 138549404860432) (lf 93469628776486) (lf 10268778631)) (node (lf 128104447385737) (lf 7895963151853741735960) (lf 128104447385737) (lf 128104447385737)) (node (lf 8043744303020015894674) (lf 864791191529979958) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615707) (lf 945864786217418822) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 116561319460908) (lf 129757942218856) (lf 12013707411)) (node (lf 1548467) (lf 6862945485923151052828) (lf 1548467) (lf 1548467)) (node (lf 1126020867820175514) (lf 117655261069388) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249018049) (lf 120955406614536) (lf 17249018049) (lf 17249018049))) (node (node (lf 828750302635262088) (lf 116559171977292) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 963862685005742120) (lf 1531963) (lf 1531963)) (node (lf 1876165) (lf 860290892316508172) (lf 1876165) (lf 1876165)) (node (lf 3522863) (lf 6936804511016068513804) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3457393) (lf 91270471270436) (lf 1089541)) (node (lf 319523) (lf 963865983540641808) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 116553870327852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7718199347) (lf 14094426194) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 963877532842246168) (lf 107763548586026) (lf 11476787339)) (node (lf 129204361715851) (lf 6862972505321892069400) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510330785941) (lf 864793388137316410) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727732019261) (lf 1062964968028889170) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10182981046451145187332) (lf 963877534318641198) (lf 8117513246216660074546) (lf 10182981046451145187332)) (node (lf 30239992635415) (lf 954848888547016732) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 1135043453861691470) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 8707709954294892953608) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 13087146062) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 864783492532666408) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 860277698713649172) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 8117450174931155845132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 129753378816036) (lf 11074117765)) (node (lf 1368103) (lf 7516815376) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 819750797209681966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2072825) (lf 1062947375842844722) (lf 2072825) (lf 2072825))) (node (node (lf 85771370446980) (lf 878307490923020316) (lf 108863999754296) (lf 85771370446980)) (node (lf 59927477723149) (lf 837753098675372056) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116066455) (lf 105558351380544) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104127525053) (lf 8559919828922833928200) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3691175955) (lf 1116999922186387510) (lf 8707809059874974351416) (lf 3691175955)) (node (lf 1515577) (lf 9150404801462079504412) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 9127321608) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 8559955859918876213260) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186381) (lf 1117012567442522202) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 92366493564968) (lf 12953559197) (lf 12953559197)) (node (lf 8255283307) (lf 945860935041040404) (lf 8255283307) (lf 8255283307)) (node (lf 3227975) (lf 90169885884436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 107214597963792) (lf 7453331372673524531236) (lf 11208351879)) (node (lf 57727112241189) (lf 6862891440528599253016) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468941) (lf 954858786031042606) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880247) (lf 891817742196850748) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143082815497) (lf 1134996726765027356) (lf 120959433146436) (lf 18143082815497)) (node (lf 63225878470707) (lf 83570400526360) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626206978131) (lf 9150548936441364922432) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056383) (lf 7231862342004387381256) (lf 2056383) (lf 2056383))) (node (node (lf 31337759285257) (lf 105564055633984) (lf 7748524331441874059332) (lf 31337759285257)) (node (lf 106115288719529) (lf 85769423781916) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990851) (lf 990866691188293640) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 7231889365801174908940) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 83570400100368) (lf 270363) (lf 270363)) (node (lf 11806208975238779568160) (lf 95662612267052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930637) (lf 891817740586237988) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195219) (lf 111060607123476) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 8117450179329202356244) (lf 1335429)) (node (lf 4362346525) (lf 95660598984720) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565911115702338) (lf 954868679756480556) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 62129856946281) (lf 1044940128319766570) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11342651529) (lf 89620398571544) (lf 107763280150566) (lf 11342651529)) (node (lf 1044928033423917192) (lf 9297915701458217795608) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1744981) (lf 954863182198439990) (lf 1744981) (lf 1744981)) (node (lf 114248065300118170422165562) (lf 1044943978019749958) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12013756563) (lf 119859854393388) (lf 7748479285549995622450) (lf 12013756563)) (node (lf 12685090965) (lf 7822176177757792567324) (lf 12685090965) (lf 12685090965)) (node (lf 68725718605909) (lf 1117012562409111628) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195139) (lf 7231925392399170682888) (lf 3195139) (lf 3195139))) (node (node (lf 3959644179) (lf 119857706909772) (lf 3959644179) (lf 3959644179)) (node (lf 67623924949035) (lf 1134999473395957800) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274567) (lf 891789698409218060) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 8117396131735627300876) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 6936741473815424745508) (lf 4630585349)) (node (lf 1368227) (lf 864791188308672528) (lf 1368227) (lf 1368227)) (node (lf 1630405) (lf 981901273039798316) (lf 1630405) (lf 1630405)) (node (lf 1990835) (lf 15839256684) (lf 1990835) (lf 1990835))) (node (node (lf 13624500363) (lf 1116999920173121560) (lf 6936804527508742930474) (lf 13624500363)) (node (lf 1053937981793255562) (lf 783709905562746904) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510330671253) (lf 9298023806540972556346) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025499227553852) (lf 1062977062656868447) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 86321931657349) (lf 1116999921649516590) (lf 7231970454783723536440) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 1116978477548273692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832803997) (lf 1117009263874408532) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 8707745983091911983112) (lf 3440913) (lf 3440913))) (node (node (lf 33537319477269) (lf 963886881576763476) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221912093) (lf 8043645199630836695080) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196226605860044900) (lf 9932890132) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473729) (lf 7748524300655548481548) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 7453286336677250744356) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 119852807864336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119860392116362) (lf 9298023799943902789678) (lf 119860392116362) (lf 119860392116362)) (node (lf 2072789) (lf 891817741928415288) (lf 2072789) (lf 2072789))) (node (node (lf 10470137988) (lf 107212853313564) (lf 127555697705016) (lf 10470137988)) (node (lf 61026049810471) (lf 864774696439644184) (lf 61026049810471) (lf 61026049810471)) (node (lf 135254360244374) (lf 105560633081920) (lf 135254360244374) (lf 135254360244374)) (node (lf 1056863) (lf 6567707497755597504520) (lf 1056863) (lf 1056863))) (node (node (lf 10268893331) (lf 878307492936286266) (lf 7453367414664683094076) (lf 10268893331)) (node (lf 31339772715033) (lf 9150422815860589019164) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 801715506838388744) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 6567779557548658819084) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638221) (lf 136352529055856) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 8043735271623384268840) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040960235) (lf 1044940126843371540) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 7453223277486374420500) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 10939367440) (lf 7453367401470543560740) (lf 13356032135)) (node (lf 31338833158153) (lf 7822122132363240767512) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339913230) (lf 9298122879135705120814) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9150697582724241866934) (lf 891820484734795844) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784716) (lf 92363473387560) (lf 115462009143366) (lf 1224996691971784716)) (node (lf 11289920813158002606098) (lf 963853888912998424) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 1135012667536048192) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058960071049406) (lf 91268592222216) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 3825410057) (lf 107215269249088) (lf 8707809066472044118084) (lf 3825410057)) (node (lf 136901614297241) (lf 981870486714171420) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315726437) (lf 1062924286098661384) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 97865930522636) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 85764859985936) (lf 221199) (lf 221199)) (node (lf 11806492703664705568800) (lf 837769590141796396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016824881924623630630956) (lf 945860936114782244) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342675) (lf 129752305074196) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 7748542319452104507412) (lf 1335431)) (node (lf 10805813401) (lf 5100634128) (lf 10805813401) (lf 10805813401)) (node (lf 97926681115943859833552900) (lf 1135012667535654956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1657386792662171752) (lf 12819333180) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885787659) (lf 878304192119652376) (lf 127554489745446) (lf 2885787659)) (node (lf 1400875) (lf 864774695634173976) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 1135007169977614390) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 945866978798223434) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 136352529055788) (lf 7453367409167124955186) (lf 1220629)) (node (lf 1515669) (lf 9150341751067296202780) (lf 1515669) (lf 1515669)) (node (lf 68725718605853) (lf 1135043453861691468) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 8117369107938839773192) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 138549404860492) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 819747496258879528) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577798375) (lf 945860934504169484) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 7305757406889440149516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 101166076067876) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 105558217064464) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613961) (lf 117655261069356) (lf 1613961) (lf 1613961)) (node (lf 16846315699) (lf 882803389875388466) (lf 16846315699) (lf 16846315699))) (node (node (lf 42332338626565) (lf 89620667007004) (lf 101167015591986) (lf 42332338626565)) (node (lf 24741897609229) (lf 7084369463003828371480) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 102262098198586) (lf 1761367) (lf 1761367)) (node (lf 16980599021) (lf 76974940848136) (lf 16980599021) (lf 16980599021))) (node (node (lf 14295441557) (lf 878307492667850806) (lf 8707709980683172020280) (lf 14295441557)) (node (lf 135801968418983) (lf 7895990175650529263644) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 105012756471820) (lf 778327) (lf 778327)) (node (lf 3391763) (lf 8707908112678497615880) (lf 3391763) (lf 3391763))) (node (node (lf 51131384569869) (lf 1135023667417153620) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658630518499585654812) (lf 92364211847208) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 136904835915945) (lf 860288693830090772) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 7748542315054057996300) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 10939293740) (lf 8707664933691781955620) (lf 1543577607)) (node (lf 6715398561535624495238) (lf 1135023662652096528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551710789) (lf 95665028431918) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147479) (lf 945860937456959544) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239499) (lf 954870333855924252) (lf 111063291478076) (lf 3154239499)) (node (lf 131403384971431) (lf 8043645190834743672856) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120885273) (lf 963875879145553984) (lf 8120885273) (lf 8120885273)) (node (lf 974959) (lf 7748299118475156291592) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 7453376421863937851452) (lf 12282159251)) (node (lf 66524816023593) (lf 7822284264148849655836) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 882780300131205128) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 7305649320498383061004) (lf 3473695) (lf 3473695))) (node (node (lf 121508719730837) (lf 702645106632753168) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 963862686750916648) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 747687704472633380) (lf 16040943819) (lf 16040943819)) (node (lf 3375437) (lf 93468420816916) (lf 3375437) (lf 3375437)))) (node (node (node (lf 22541129293831) (lf 116559171977232) (lf 8707745998485074772004) (lf 22541129293831)) (node (lf 10920940896786378440712) (lf 756688303235072024) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102157552558725185994768402) (lf 9298276001523035996206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259417144) (lf 945863680263340100) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 95668450738220) (lf 115462277578826) (lf 3422724115)) (node (lf 16308953267) (lf 9150539907251877609496) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439131) (lf 119852807864396) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067521) (lf 8707628889501600137224) (lf 8658067521) (lf 8658067521))) (node (node (lf 88520954912905) (lf 981891934036115520) (lf 8707809067571555745862) (lf 88520954912905)) (node (lf 12416524441) (lf 9298275991627431346204) (lf 12416524441) (lf 12416524441)) (node (lf 7315693605) (lf 738667311078342668) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 108861046964236) (lf 3326251) (lf 3326251))) (node (node (lf 1319067) (lf 954848888546885648) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151776) (lf 963870381587218476) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 138554371817700) (lf 1044940127917113380) (lf 138554371817700) (lf 138554371817700)) (node (lf 3277145) (lf 7748434233061047418900) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 7748461254658811691028) (lf 90119)) (node (lf 1269903) (lf 92364211552272) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 102259682132012) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1044926379995160614) (lf 1957999) (lf 1957999))) (node (node (lf 9740061028098481635332) (lf 10939662352) (lf 8560280132286187012132) (lf 9740061028098481635332)) (node (lf 128105521160359) (lf 756688305382555672) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605092925651) (lf 864791189114060854) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712016057) (lf 1062957271447494724) (lf 16712016057) (lf 16712016057))) (node (node (lf 82814444134824463330082835) (lf 13086851116) (lf 129756465823826) (lf 82814444134824463330082835)) (node (lf 1515699) (lf 9298275989428408090648) (lf 1515699) (lf 1515699)) (node (lf 1126020867820241098) (lf 1117009263874179148) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105597) (lf 108860778528776) (lf 2105597) (lf 2105597))) (node (node (lf 828750302635278484) (lf 1135014321366990912) (lf 8560280157574954451026) (lf 828750302635278484)) (node (lf 136902151184537) (lf 92364077367336) (lf 136902151184537) (lf 136902151184537)) (node (lf 1941733) (lf 860285394758287372) (lf 1941733) (lf 1941733)) (node (lf 3440943) (lf 129751768203276) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335443) (lf 3285391) (lf 8560280123490093989908) (lf 1335443)) (node (lf 1581217) (lf 136347495268368) (lf 1581217) (lf 1581217)) (node (lf 12027664488512300269574) (lf 7516815404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986896947) (lf 13289119814) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 107212584894488) (lf 7748515307749944885286) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 83570400264216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995510293) (lf 9298113876334496874550) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 1044950575089516626) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046451145187346) (lf 95668450983982) (lf 8117459203021131530290) (lf 10182981046451145187346)) (node (lf 846777896962130068) (lf 864776894657429532) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12839352759550854397980) (lf 1135024762163740750) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3293449) (lf 8707691939896383438856) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 117660831105102) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 7084387486198430908456) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 1044912086343999500) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 7305793435686459179020) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 115459727441956) (lf 11074084997)) (node (lf 11342749829) (lf 116553870311440) (lf 11342749829) (lf 11342749829)) (node (lf 50033081294923) (lf 138546787516460) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990869) (lf 990896933328093234) (lf 1990869) (lf 1990869))) (node (node (lf 81000834017446539126980612) (lf 837759151358033948) (lf 129754318340146) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 9150404799263056248856) (lf 33538124849165) (lf 33538124849165)) (node (lf 103367511432038389123694614) (lf 9298113878533520130106) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980484317) (lf 7453115184498247565320) (lf 16980484317) (lf 16980484317))) (node (node (lf 1237015) (lf 954870335600754742) (lf 8707746009480191049784) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7084369465202851627036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 860277697908342792) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 7305577262904345001996) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663780156267462668) (lf 1135024766928781398) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 1134999473396219944) (lf 12685107357) (lf 12685107357)) (node (lf 16712016041) (lf 891794096455729172) (lf 16712016041) (lf 16712016041)) (node (lf 3342661) (lf 8707854071681992327180) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 10939105296) (lf 8560118002699601379364) (lf 10134560903)) (node (lf 1384489) (lf 702645107706527768) (lf 1384489) (lf 1384489)) (node (lf 59929625468997) (lf 1116988373153202222) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712130775) (lf 1062954527768805432) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 89620667564060) (lf 108864805060676) (lf 11745222791)) (node (lf 1071961176664227982) (lf 954846689524023320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 189124053729304) (lf 954868681635692608) (lf 189124053729304) (lf 189124053729304)) (node (lf 2105535) (lf 6567779555349635563528) (lf 2105535) (lf 2105535))) (node (node (lf 7896026202252887867526) (lf 1135009371618508858) (lf 8560280145480326545468) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 954848888547278876) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 945860934235734024) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 91268860657676) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615939724) (lf 83567984181264) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 1134999473396514856) (lf 1564847) (lf 1564847)) (node (lf 9224444023324234301610) (lf 846766896274964516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490127) (lf 103364025614356) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7305793440084505690132) (lf 1106053)) (node (lf 855771900466610318) (lf 92366493253648) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1663171) (lf 1135009369000722476) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 891817740988891178) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342520455) (lf 138551552344080) (lf 97867675353126) (lf 11342520455)) (node (lf 128105521160329) (lf 8043537104443686584344) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929188018558074372242) (lf 9150449851752004452406) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615675) (lf 945864779774967878) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 117658683621420) (lf 6936804531906789441586) (lf 14161191059)) (node (lf 12013838485) (lf 7084306414808068325404) (lf 12013838485) (lf 12013838485)) (node (lf 1126020317460381850) (lf 1117010363385823308) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105537) (lf 127552476479496) (lf 2105537) (lf 2105537))) (node (node (lf 1269787) (lf 116561319460940) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 981877083783659560) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876133) (lf 882810539720867852) (lf 1876133) (lf 1876133)) (node (lf 3162419) (lf 7231952416195958210572) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3482023) (lf 7231871364596804927524) (lf 872488965)) (node (lf 352291) (lf 95665028186128) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 119852807864364) (lf 15503909063) (lf 15503909063)) (node (lf 2023667) (lf 14765514844) (lf 2023667) (lf 2023667))) (node (node (lf 13624270987) (lf 981891931351760920) (lf 120957688315946) (lf 13624270987)) (node (lf 129205167022219) (lf 7084333434206809341976) (lf 129205167022219) (lf 129205167022219)) (node (lf 14295916741) (lf 864793388271534138) (lf 14295916741) (lf 14295916741)) (node (lf 70926889492541) (lf 1044956066809110620) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86321931657363) (lf 981880387217866798) (lf 8560235103986494619698) (lf 86321931657363)) (node (lf 65424633258023) (lf 963856087935975452) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733455517) (lf 963886876006727764) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 136352529055822) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 864783492666884136) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642343) (lf 738671709124853780) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375425) (lf 8560172032700990390284) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 6789203550022498926628) (lf 13221601413)) (node (lf 30239724216359) (lf 136347495530512) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233316286277107722) (lf 864786791067549742) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2040037) (lf 846777891391242296) (lf 2040037) (lf 2040037))) (node (node (lf 9463480452) (lf 85767007526940) (lf 111063023042616) (lf 9463480452)) (node (lf 11068532865973856059404) (lf 7822257240352062128152) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135254360342726) (lf 954868679756578880) (lf 135254360342726) (lf 135254360342726)) (node (lf 9445872513899808129212) (lf 8707493781512778776584) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5838659603) (lf 1135007172595253302) (lf 8707854095871248138296) (lf 5838659603)) (node (lf 35737953558569) (lf 7084387479601361141788) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 12818907144) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 8707529812508821061644) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 1135026963804553306) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980123837) (lf 1116985074618318888) (lf 16980123837) (lf 16980123837)) (node (lf 7315742795) (lf 945837291984273428) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 6567779561946705330196) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 102265520603152) (lf 7748479277853414228004) (lf 13355835527)) (node (lf 31338833174537) (lf 7084252369413516525592) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249052438445024641036) (lf 9150539919346505515054) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577781975) (lf 891816086688284732) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 1135014318951071772) (lf 127556503011396) (lf 10035172900632860393480)) (node (lf 63225610002451) (lf 1116976278525280280) (lf 63225610002451) (lf 63225610002451)) (node (lf 67626072694811) (lf 9150566950839874437184) (lf 67626072694811) (lf 67626072694811)) (node (lf 2023663) (lf 7453223270889304653832) (lf 2023663) (lf 2023663))) (node (node (lf 1677893641) (lf 105558217089088) (lf 8707755023276515573828) (lf 1677893641)) (node (lf 106115288719513) (lf 1116978477548535836) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990819) (lf 1044940126038065160) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 7305676342096147333132) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 1116976278524854288) (lf 270351) (lf 270351)) (node (lf 11806492703664705601592) (lf 954858784151683116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930605) (lf 891802892548751396) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227987) (lf 115458653700116) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 8560172037099036901396) (lf 1597573)) (node (lf 2214797329) (lf 100059182366736) (lf 2214797329) (lf 2214797329)) (node (lf 11953868503918561476612) (lf 963875879145439276) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 70926084186217) (lf 12819251250) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 756688309476966532) (lf 107212584615960) (lf 108862791794726) (lf 756688309476966532)) (node (lf 8560118005452542083208) (lf 783709901133545496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6241820755) (lf 963870381587398710) (lf 6241820755) (lf 6241820755)) (node (lf 16980599027) (lf 1044943972181205062) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 10939662380) (lf 8117414167024857743410) (lf 14161240211)) (node (lf 1548473) (lf 7895963154052764991516) (lf 1548473) (lf 1548473)) (node (lf 51133398294557) (lf 1135026961187029068) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 7305712368694143107080) (lf 3219847) (lf 3219847))) (node (node (lf 6107127827) (lf 119859854393420) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665754) (lf 7822203205952626606120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 909804095509356556) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 8560117989505461846028) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 7231889378995314442276) (lf 1409392645)) (node (lf 1400995) (lf 100060658843664) (lf 1400995) (lf 1400995)) (node (lf 1908935) (lf 116555749425196) (lf 1908935) (lf 1908935)) (node (lf 16577880275) (lf 15838576735) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 1135014318682636312) (lf 8707691958588081111082) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 9150368770466037219352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832803989) (lf 102259816497210) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227422780) (lf 5460866824533992112136) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537345173) (lf 1135002774548742190) (lf 7453331383668640809016) (lf 10537345173)) (node (lf 101717107859607) (lf 1134992876326191132) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 1135023662652325972) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 8560199052099731406856) (lf 3457297) (lf 3457297))) (node (node (lf 33537050976269) (lf 981901280086278228) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311917) (lf 864783494948585512) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282160193960349040680) (lf 801722101760671764) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506497) (lf 8117459182130410602508) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7748434241857140441124) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 963886874261880848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128656485138570) (lf 95662746730542) (lf 128656485138570) (lf 128656485138570)) (node (lf 1876181) (lf 891813887665029176) (lf 1876181) (lf 1876181))) (node (node (lf 1171471) (lf 89620667285532) (lf 129754720993336) (lf 1171471)) (node (lf 11142328850567594852366) (lf 864774696573861912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108003719927611542) (lf 1116998268757835840) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007735) (lf 6936642379230459625480) (lf 1007735) (lf 1007735))) (node (node (lf 10268893319) (lf 102265520750650) (lf 7748515319844572790844) (lf 10268893319)) (node (lf 66524279136297) (lf 9297996768450533867548) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 860288693024784392) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 6789140486433576091660) (lf 3359007) (lf 3359007))) (node (node (lf 121506840682637) (lf 138549404860528) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 954855487496159272) (lf 1564735) (lf 1564735)) (node (lf 16846266603) (lf 1044916484390510612) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 7748371182666264117268) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 13086851088) (lf 7748515306650433257508) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 702645112269930520) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 981880383795314734) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 909834889686761540) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784712) (lf 878307491728326696) (lf 120959567364166) (lf 1224996691971784712)) (node (lf 11289920815357025861650) (lf 1116976278525296664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 9298276011418640646208) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 6567788562548890320904) (lf 2105473) (lf 2105473))) (node (node (lf 84626873552489231146975240) (lf 954870336271843392) (lf 8560280149878373056580) (lf 84626873552489231146975240)) (node (lf 12953526441) (lf 954848890426392604) (lf 12953526441) (lf 12953526441)) (node (lf 7047258181) (lf 860268902083624972) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 101164465455116) (lf 3244331) (lf 3244331))) (node (node (lf 778267) (lf 864776894657298448) (lf 778267) (lf 778267)) (node (lf 869299194305118368) (lf 864791188308672556) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 110016382146554406048989228) (lf 945846088077295652) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424599) (lf 7231925398996240449556) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 8117477200926966628372) (lf 1597575)) (node (lf 12953329821) (lf 5234851856) (lf 12953329821) (lf 12953329821)) (node (lf 14295801989) (lf 5235114028) (lf 14295801989) (lf 14295801989)) (node (lf 1657395039200723052) (lf 12617244732) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033271307) (lf 878307490654584856) (lf 129753513033766) (lf 5033271307)) (node (lf 32438747504683) (lf 83567984345112) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 954863182198456374) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 990902975072010314) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190509587) (lf 138549404860460) (lf 7748515314347014651954) (lf 46731190509587)) (node (lf 12684927125) (lf 9297915703657241051164) (lf 12684927125) (lf 12684927125)) (node (lf 68725718556749) (lf 963886874261880910) (lf 68725718556749) (lf 68725718556749)) (node (lf 3318163) (lf 8560090965708674318344) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 138551552344140) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 7822239234749645635624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257863) (lf 945832893937762316) (lf 15638257863) (lf 15638257863)) (node (lf 3178809) (lf 7453331359479384997900) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 103365099356196) (lf 4630683653)) (node (lf 10773348923201055662114) (lf 954868679756480528) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15637979273) (lf 1117010363385823276) (lf 15637979273) (lf 15637979273)) (node (lf 16309182643) (lf 891817741525762098) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 85766403620892) (lf 103366038880306) (lf 24740957921293)) (node (lf 59926403964965) (lf 819738700165857304) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839151175) (lf 1116994970222952506) (lf 5839151175) (lf 5839151175)) (node (lf 16980599005) (lf 6567671468958578475016) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537312389) (lf 100066497495094) (lf 7453367412465659838520) (lf 10537312389)) (node (lf 135801968418967) (lf 783712104586002460) (lf 135801968418967) (lf 135801968418967)) (node (lf 778319) (lf 860264503768612872) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 6051198665889813790732) (lf 3178773) (lf 3178773))) (node (node (lf 85835946946058649289785356) (lf 981902379597906006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11658900736126696767532) (lf 954855485617045544) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638257833) (lf 828743701672427540) (lf 15638257833) (lf 15638257833)) (node (lf 3195205) (lf 8117477196528920117260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 95668450910254) (lf 6936804524210208047140) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 1117010363385823248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 42336231399437) (lf 1116988373153185838) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 945857083193573432) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723147) (lf 963859940924637212) (lf 115461338054716) (lf 5301723147)) (node (lf 131403384971407) (lf 864774698855563288) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120868889) (lf 1116998268757852224) (lf 8120868889) (lf 8120868889)) (node (lf 115457138689183988937637950) (lf 8117233999950018412552) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 963872585778118714) (lf 7748542341442337062972) (lf 14429642899)) (node (lf 66524816023577) (lf 8043645193033766928412) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 891817738707189768) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 7453223273088327909388) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730829) (lf 756688302966505488) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 9150548923247225389096) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 860280998322323492) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 6567806583544469602324) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13745036271621) (lf 116561319460880) (lf 8707755005684329529380) (lf 13745036271621)) (node (lf 101716168335525) (lf 6420223625954293252120) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438002440724053245970) (lf 7084387493895012302902) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130793) (lf 990899676537126980) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570207763) (lf 100066497314860) (lf 120959835799626) (lf 5570207763)) (node (lf 16308986035) (lf 9298113859841822457880) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139083) (lf 136347495546956) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 97865662087176) (lf 8658034801) (lf 8658034801))) (node (node (lf 101715094446217) (lf 105564055928896) (lf 8560280150977884684358) (lf 101715094446217)) (node (lf 16711622825) (lf 783718697226567720) (lf 16711622825) (lf 16711622825)) (node (lf 6778560549) (lf 747674510333100044) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 111060070252556) (lf 3375405) (lf 3375405))) (node (node (lf 1319063) (lf 1116978477548142608) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 100063074762796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906717924) (lf 1044925280483532836) (lf 15906717924) (lf 15906717924)) (node (lf 3293529) (lf 8117369114535909539860) (lf 3293529) (lf 3293529)))))))
set_option maxRecDepth 524288 in
private def p30704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4952933c41124cd492e1bc924aa453174c91451fd881e47f28ffc40f23fd47b620791eca39f15f48e741eb844207aa8f4c3db23d147e620791f8a3cb10148f251b787c646da171c3e705c50ba61f382e8856308dc15842b5846e0ad2159c23705651086205842088ab103c22a4453881e114a1a2c3e506890d261f2834886970f941a5448b8822122a1d2c3e307490e7e1f1839e873b0f8c1ce4263846a098a12fc23504bd099611a8264856f08dc15b44938822124a246c4110919097611a825c86870f941a1434787ca0d1a180c23906010ae611b82b8886710342194457881e115a22cc40f08b11246208849087f30f841fc43fb87c20fea1fbc3e107ed4a562069294a51f0dd49475245846e49128e6c3e523991f6602987d8a55301b4130474990721d22172c25d04c6169417247598eb207ea953c03f08354a96910841a8ee720e43b952a382b649e40c2479b90721e6a950c06d041d4a7e03c8184a53b03f4934529b843e0ff294cc58908414a5e112818aa37f06ac8df529580ea16ac219529381ce0394015441b8806106a948c0170ab60352947c3e50cd205641a3528d8a661512945cff121c206dc7c1448f8822123a944c15b24f54a1e10a83ab250b06440e147558f761d52941c1990d2611e427a52818d3a0e7a93fc2ab073d20de41c88369daf3b5c93f8a8506a62a0293fc35f06b22e6a76bc36106ae0d7455e4ecb9dae3b2c0dd81bd1d6d3b2e76f81b71d953cae2d085c89daf3b5c76181b91e5549f60348045012d487e2c8921ea4d3100c01f81292442106a247c63f091d2e8e5d19268a4f719bc21784d4a4f346a492e92778cde135293ac225030d123e08c848e95a32b841d58ad0a4e7064c23c84f2a4e3103c2f28570a4df0894383854487430f8c1d0526d808e01a404b4c8f844a15123bec7ad0ef92e8e647835b06a22e8a647cbb906aa323a935c055084149a65638a93069e2b82933c10f0921499600b801f012d498e92d925ca4c301140a2925f8036025a92ec06904c5496e2d485a50de90bd611882f4a4b30b347a952578822043c24752558d3a0e82929c411091d49462c580d4a49f165403085b9010e207c393c80f0e4d493611a85a104bd492e1f08223079e0fea924c0d905b10e8e1f183a2a48f0f8c34e83a2a48b179405a82b685cf0f9c173524387c2087c1fb52419ed23de41618f86a47f15dc2dc523d85c648ee308860f0ae1105e2018416a47308bc04e82a6a46b10cc22143ff8e1e0ffa7dfcfbf246a3eb422e8fc6a46b3efc91a845b1f6148de2bb841aa46b11847dfcfc11f7e119c7d452339fca05bc78052318dd21b84344522f8df61ada916c15b09a5113620385d3089a48a2913c03b244d48ae0fe8205030948a611780a3054d489e2bd841c8f8b203c3e2522583fa08140c55223a38a04a23a1c80f0e8548863e387458f5a1d1290fc05501a91aa62af85610d5146a62d591a8a43b0f84387822707f5486e3879219844e0ff290bc60b07be036416b52158df61a342f685190d72187c909c845108e20aa908c60b0bde187a907c6fd07e10a962be85d1045e02748e782a5241b1dd43b1520b81460a923c7c83d0f1d06360b78fe8831306240ff818c86670f7419952098e4a1efa903c58501a9481601a8418a4071614900c04d01a947fe0558454a3fb068c0cf84548f0721443c1474f908e1d3a8fdc15b031546ce8d987de84971a6434b857081ab08cc12540d181a2004406a4261846a09828fcc0ab08ad46a611a91a8a3ef178422b845300461a7c2b851f587c20ffa8f9c5830d0e17228f8c1f501e947be0c984f6a3db02ac22c51eb8b0217642ff51e98d2606641cb41eb8a6a15120f4c1e903fa07aa8f3c35b06aa321a121c579048547962cc80630855478e04291e18eca1c9641f8724a3bf08ac12151dd90461d9a8edc2790481476638987bca3af1b3430051cf845600e48e751d58446061a8e9c21d030d474606581cb03a6083a411c8351045473e1658244a39b19cc0b283468fab1f5441e87bca39705f40bc820ea39319cc0b284d2a38f04ac8e2c7690e83209c3a051c383f6201442387588cff19fc34186f4a38308040ff82e70dde0d228dfc69b0a1546f605480caa373103c8dc51bb8b9e11842fc51b98bca02d422b51b78d4a0e7a084c10b0212083a40ec6c90c011dbe40e876ea36b0f9c17247d1901e1f428d9c85110511f2641e87d48e271c4c3e451b18f92207641e881a8fb3102c3ec4775907a1dd23f8c46121d91fbe0ad820e8e371c6c3f847cb8b2a10a238bc71710391e4e38d87928ef71c5c3e5471f8fae20d43f7444d889a1c7c3bd51af8df618823ecc58d09721082170c3e705c11c7e38f87d88f3f20f43b747918ede20f43cf47778f2220d43bb4737905e1cda302c15f02c600aa300c6050aae18020b0c16102ba00aa8d6c15702aa00aa1fec3e107f946ae06c80f6a35301d413148438f42214442143f387b20fca8d3c0bf01dd46967b482cb2165468e7a9904d058a40c28d0d1a1229611ac89f51a188ca117c8a3519f88d64552120c22b0481467633d817515dd466e37386e103420e828ccc06d00e2083a8cbc04f0841408e24c84a12045465620184a5082d464e8c89193005e00cc79f5193a3223b4401c8eb6a32300c401b803d1d71463e16682c31ed1463616182c92061) (ReplayFast.packedGroup 6 0x82c1a553958e1e15129c9c70f03d54e4634686b8a6eb4dd40e1538f9062187a9c6c16509a94e2e94982e6a71310442078508a6e70a7c90b937307314e1e0d081e4a70b1bec10985ef270702fc90253818e961fa29bfc1530cc2483a9bec07901ed4dee95180f6a6f31a3c3468cc8a6d70db48fa86e30dca4daa9bbc84d03894dd63a987a6a6e71e8c3c252e983221a3c97481c4a6e3012c8de536f909a1ada9b6c19309e94da612c82e305c21bbc9b4536b84b20b9c9b4c20b06911cbe39787c6a6cf16e49b2c7170f7d4d8e37686cea6c3013c94c535f808a0194015535d80ca025a261c7ad03261a340fd84c309e9079e0d1852d03cd4d6e09081c0a6b30fcc9abc1c526ab1d4c3db535381b603d29a8d30908354d3e2f6931ea5831c1c960531983224c629a6c19d033e00aa9a5c15b09a94c661d99318a6931cdc3ab47e1900a1f829a3c8290c3d4d160d09246a687108c23a53418dc61ba436748258e5e209209ac6fd076e04d299fc7070d3a1b3a99ecf831ef6116c7bf533b8e62182422387df08e54ce622f90f0a66f19ac37a5335888e4cce30684728c7318e437a53318c1a0b5a997c5b9265b1c5c3b2532b8dca0b9a994c03b01914c9e993846908c643a2993d0ed08be43fa992c6a507454c8e34d852b0d9d4c86388876304894c7e06c860b24094c761dc86fd07e54c6e06c80f4a6331a3c1cc53178bb60aca98ac6fd26270fcc35c9311904e1ec209ac21b01864bca097c135025e00aa987c29f07314bee38792fa8c47035c0fa8622a5df1c0c977530d85c20b9c30782b6a61707d497953098eda1f1a983c0d9053e03d490b87830e614c162958544a6071a4c22384f6a60305841a452ff81c611d297ec6a70a1d4bee111838323e94be60ac8346a57b182495e52f781b24bca97ac04b01994bce1f992c301e94bc630592efa5924bb695a861ea5ab17b437d852503261a3422386b925aa13da975c74f0eb14ba635c884d8eaa2132973c1990d260e623a8c1c50ea203d2972c20104160612971c15906914b860348260a3e347c40e252dfa5860fca96ec1a30a194b6e3048472a5b3064c28e92d78d1a13da96ac7ad10954b4e2be82cb239e4b468ee85f8a59f087409c81e2a55f1a3c42a860b053e20a43c187a1255e0b5a966c1ad0d4e1432965c1210385188e1cc829d2369187631186d30c394b2610a92c78e060fca962c6b90db2187a961c7390f6d4b0629b92b2a57f05640c352bd81b611ca95dc82d0c414ae602192b78156034a95ac7b910654ace1108544a563111c87452af83ea0e62956c6090c414aae39d880aa5471f7c39852838c1a0b6293fc0f723ee18823a8c7370ea149e638d87c2a4e71a3427a5213a4261ae2931c827102d4966105818aa49309cc82543ff87c20ffa91ec7c50eb548de04080bf01f1489e10f91f480cb0194033820ea423088c8fa520f83f62052905c0c10bda1bec109920581ea187c8fbc73b106547be00c8096a3a31a3440851c181b603da8d3c0e505c1465602591d085cb08d41724ed7846a4a8a5d1c3e72479216e11a926290b308d493c48578a7649ca42ac6fb2421214e10991a690a314ec941484f87ce49fa423c46b244d211601a9236889b028c22648418592496241fc3df249120f676b8ba290730f6490742a585960a9241ac403240920be2e9920a902314ec8f7480f840647023e5c4050f95090e11582429013103c8fb42f384620bca11ec22b04790fd61ec83f485af0f7c16b42a3845e0a8a153c22f054d11462038450884b1014212442b880a10aa19ac3dd0669095e116825684ab08b412a42d987be0b6211fc22b047d0916115824485ef08c417b43f187b20fc21f7c3d907dd0fb61ec83ec8833100c20c47bb807e465220ac40308291076201841c88ff102423f4427880a109a214c405085110b6202842c88f7102423d44838812120a23ec40908f913ce29d84f289ef14ec27b44738a7e11ca278c53b09e11d2e3dd874a8f731eec3dc478d8f761e3239dc7bb0e7507ee40881fa8ea720443a947e790221f9a3d6c81110111ce64088738801b1eb4006476d8f5a1db2397c7ad0e5d1ca63d687288f2f1eb43cb471d901e1c723ffc80f0ffd1cb6407872c8fe7203c3f9482d905e20b23f2c82f0fc91e2641787888f0320bc3c047f790721fda083c847020d209e4238844900b211c40247a3908e1e8a3b0c8510ec11c8642887209007214440147df90a21f7a3d0c8510f411e6642887988337209c0cd480d904e20323fec8270ff91eae41387aa8faf20d43eb47a9906a1ea2395c8350e551fee41f87fa8ebf20f43af4711907a1c423f5c83d0fd51b7e42b86de9033216c36f481790a61b7a40ac8590dbd204e42a86de8ec3213c36f469590821a522a9c8150aa51d7e40985528ebb20642a9475b902e154a0fdc75f03f51d5e3ae81fa8e971d840fd473d8eb607ea390c75703f5066e3a5819a820f1cf4083400d8e42003238ec71d00191c6638c800c8e2b1c5400647118e22003225ac053096a10821cbc3db072d0e661ed839889eb14ec27a44c78a7a131a238c53f08e111d629f84748897101c225444f880e113a224c407089112062048480a0471294811529988164a62940c3e3250149b6140926c87ff089c1ff525d846a49728cbc40b232d49ae205926aa4e308dc938525587c6)) (q (ReplayFast.packedGroup 6 0x10ac26e80869bf30f941f3846708d637e46bd84ab1c8b13e4055849108b2006c2af82649bdb00d42ca80610fa21c9c3e2842b010e136c20d4dad8b2a01840198dad048537361f183e71b63179405a82b89b5b1d8c3b587650e261c9c450c7170856021c26e85b882e716340b94407a65a16da0b9c173087a353a0b9c4071c0622840b94c9795de2ac6a288c9a91431f6403c843b192e228493584af288e1b9c1f286f107c22ac40b78ad5157e36b4543827f1caa36c4344919d1d2936c625f8ea70ca246726d6c267069e384c72a48a18876511c6d688a1284e2ac40b78db1097e373475382791be936c6a138e951bda3a3424d86351b613736a138061097e021c7538e451be92ac66e684bf1b8922866d68ab1114136b601980311b592ac603c843b192e511c1f283e707c2099ca24825d02de003c56a8abf08420d3c70984af1ca92286a23843b00f2325ca2d84bf097a22846ea8dad0b2a15e455884dd265d38563b682429563506492784d915cd2286030840507c60f9c0b78acd1562228404387250eca51746fe8e4901fa08f438a829f01320ac470a545d848637d431984af24a6004c210545b8dce1bc474a8dc51bda38fc018816f04f2364c54384d915de0dfc344545186a20d6466b417380f2325c0b9544d8ac20c0264bc20d04060614029944d084105ce1f284070de2380ca23820d09aa0f9c574817302de05d4a288c970842340c00784df28b6097264bc6f11c06511c10684d528a22ba47098c9728b70dfc6874c9787ca1bc47019447041a135464b83e119a21b9c101870127921e643d7928d03d60fc468883b916d151463ec8dbc880f380ca288406a8b303f409454578856153423f54558e361f3aa29c579265f4cbc12154518dce080c2598544a89f00cc121544d841a080c09e8184a3c300640674e5da3c2021a72ace55097e3972a25d1e10481384e1f283e11c2551266ea827904f636b418d8dbca83301842ca80870e461c4c21584bf095e3732744c53f01c607ea713d4471c4d278e4f1835313c9391639287650485384e328838a9bc705bc0434db184f20f8c1f2816f1b2638fc18080fb2831364e07e94189adf05bc094471d8ec61c4c3e54407a88e0f8c1f283e724d610840078011002600b40298049009e097413282670abe15842c985bf0572115c1f183e5060208343788d930e3a101c04f8db11ade378c74a8e0f1bda38fc2bc822f0ba60af412084d50ec6494c3af862d1d1935be20383e307ca0c0410686f11a8e352c6b78d530456174c15e857909aa090492987631c26359a6d8c40707c60f94180820d0de237546d68db11b7215e411585d3057a135412092530ec63734709c62d0ebd378e03083e307ca0c047098ddf1bc608bc07e871102de1c8c0434e1380c20f8c1f283010456384c3898711085603fc07e84bd24a63912709c7230ec6021406193f88e3b37247448e131ac637c47218405045e0af404e806101fa1c749fc4d939b4a35dc6c98d871b3234fc6bd8d81080a08c407e80610146090c38ec71d0ed5511e1f283e7288b16ac03a8264a887114c22a855f00320992a20c019019950fe9aa81c2a87b05d4043543b813e1dac39680c8a87315e40208499286f4d4412254358b2a10928f6c4f923d950ce3b58743286305c4094542f83be0f8c1f086cb07a950ae2c6942a980b0ecc602542d8c661962a15c4b3232d50a626e847ea84f0f8c1f281190c7e0c02a0ec5d90bf5031ea0e80c6991b33cc1ac8c8c955f0f8c1f383e115962abc14f8a9ca84b0f8c1f3941aa847306c1a88c00a8430f8c1f39316a83f02740645239871e174491c541d8e561d9aa0dc0a90561506609491c50485505e2ca80610855505604a818aa82700f40949411a38a477aa07c6e70de21a22a06c595247d502e316810508fd50263199266a80f0f941f3940580d20972a01c60b0c3d50061ed868f0ec14ffe3cc87aea7fb1c0c979c21b25e54fee3dc8818a3034c24120463d846e08d41714513882225c44ba897912fa25dc23c84470a26460231cc63d0c711ae634786b8a7f300f411e53f78182084c0e253f5844a056c2a286e309a94df62d6937d08854fce2ed85faa667038c99953f182b606129f7c22307ed4fb604391e123bd4fae29a93e98e164aca9f3c85325874b0c1fa53e583221a3c1cb53e38cc2054c19a53d7870a4f5a974c52525d14f863b6875ca7bf17b454353b7a76e2aaa9eec27520954f6e2bf841aa7b30dec9ebc70d23e94ba61d992e8a7ab413413b910ca7a73c0486a827920794f460b0802b05f60d1a9e7c60509a94f36304861ea797197c1ac867ca7930d640a493c78cbe0cd29e2cf850596412a9e1cf77059640f29e0c0c51f0d4ab62d992aca77f17bc35d44d782ca135a9dec19d03c1044e08b8113041d4eee2f885ed18914ee61868346a76f17c457853b5a5f2056418581869f7f4c9c7df53b383420f1c0f053b18dfa1a3428c9312a75f0f8c0d0820ea75b06841d153ab857a37829d4d03f1ef20af485553a787524e9614f92e6a7474d9c20c53458bb60ad23bfc3cb26890b5e14f83a9059e1dfc3c087830f6a0b5c36983f2a743086c90b87030f061ebc1fa53738d264dca9cfc2130df603049a753478ec24d1a8f8c2130e721d4c8f85349a69203d29cec04301954e6e24284d2a733017c12b539785c2) (ReplayFast.packedGroup 6 0xa7c5fd46278afe01040b983e307c2392c36483d5062e077c71c8e4704d2116c71691de8beb15fc02082bf1c750efe20e87c70eda09120cdc19b0afe01047218dc901fa0efc75082bf286d0efe2bf804102e60f8c1f086c907aa0c5c0d885f51cb1066e1df819b1c6917d609582692821066e364819a836b04140da43d78afe010412243bf857e0ef62bf8041286d06d63168480820338746f0863502e606d46c78d871aee01042bf80fd054609143b1876b0ed21d9c3b2876d0f1e1d0c3e287ab10461c5c19383bd05ee153431281011b520efc33b86871b4a09b491f43bf8b0e376432c8da10d5606ec1e041018f1e1dd469e81011a8e1174252841c877b03f412982ed894a04aa129c38f1a8e360407e840307ca0f9c1f081bb07660eac6d082b91b521b1c6488c5505da094a15cc45d0b9e17e2129c173045a0f8c1f3825304a21d7438885cb01320ae2151c2bb05923604a108da8836b37841de8e2282031eac1a680fd02e60f5c1c785d1036a0bdc17982a3054e1abc3568627065a093c16a82d30142205472481fb042204020dac0fd02e60f5c1c785d105460a9c17b83bf07820bcc2fa82d505a60284313862b0e0606d4196920e877b38fc2528db28337161ca0e4101871e1eac1de82190dfa0fd43db87af03f61d8408080a10d1a066a724c3e307c2048c1dc8ba706fa2b2a71fce3f1c8b50947044e3f8afe010415d94369c77091422e8e2d8ed61f1420e483b8f7220ea713c5490835382e38083f4981f0ee46074dfd8aae159c32c4dc18a9a0bd231ac63506223782450d429025118d6a1381731bfa15fc2be8d8f1cf63a14183830d062622847288e691b82382c134803d0c6a0aec9fc876b0e86383e24d94308bef17442fb4df9808237e48ef4e038042004c0674e01802600840664df99bf205ca6fec3131b6637f471184a50c6a05cc02082692866477a31ac0fb0c6937f61838e189bf309a470c4df18bda48126f4d3510485377e252841a91430f8c1f385db1141375616582409b8b1db411f4d53a3ba17da6a3cd811b9a36622dbc5950b6d285e31992528eb70d4450b42ef8eb6477a0b9ce0307ca0f9c0b982ef249a0a0c1448d531c46371402080351a8d37161f283e7249a0a0c6f0857f07ca0f9c2d0826500b24934133828923be1dac393943d1a9d35ae0ba8d728c6b0f8c1f286349ac701049a88240903f010440f4d5387ca0f9c92682871c310bbe0b98e0305de354ca2384429ab70d641af8bf69aaf1c9c6b94d538502501a177c17305de354c2bc85771bd1354e740857f1bf90bbe1778e308e7b1e6c39e42f1853620f2177ce0302e60bbc1788d438c9a1802178ce0302e60bbc1788d3f8caa1802178ce0302e637841778d3f07ca0f9c1f0826704ee09e412f940705e2355c2aa85611ab6354c18e838b0cb2350c0b486c701fa35ac25392689a7f34fc70181731bc20bbc2c38d4b0c8a1b1c3648e690bfe511c739840504561bb41f1820907ca0f9c2af85d90bb6099473b850d1c16016400d806901460aec24883011ab608fc73d8e3b00661d8c08287109a97161c32c85670bf534fe70181731bc20bbca23804123be1dac3b487c50f56106c20c8d3f2842383c6a58dc506260c8c6ef8e3f1cda3a441c782bb0a42147c1e04d4b8b0e127c2538e8d1d2218cc6ea4d3f9bc201048ef876b0f8a106c2528e0302e60bbc6f08d3f0b2a01048ef876b0f8a106420d87270ec61c4c6f88d631a86352c33d8dbc9ac70c741f283e71ac601a41328df58aaa157c2ff4d639bbe35ac22d829b1ac537c60308d7309b610aa6f6c34f1949377e2c383e507ce0c7436386590ac2097c1328069053537662c38dd58d8e19626d6c3810d1134fe0208d3f23bd35ce03080869acf00f40b6827527d9357e319810f0962494a6a5c285280d34fe3b287172819207e9a891de85e30f8c1f283e704ba097c00d944c85df0f8c1f282ef1a7e385c178801b0c6b18d418042f19c2e388c1f183e507ce09942b08301021a0974133942705e238047558dd90082090c24f935085e30f8c1f283e704ca158418080210abe3784178881f08ae38aa69fce811bfa3acc7248041284e0c4c753830d1baa39c424f82c9286d0bbe1778e30914302a415c42ef85de37847119447008222846b98e99280e0a141338e6704861d9438b867b281922864508e2b1b9a34fc2e88e089a7f22847158d5f0c4a18b469f82671ac534fe6e6804107ca0f9c6d68d4b1ace0afc120876b0f8a106420d846708d612546b58e451a7d36b602083e507ce01a4132855f05e209043b587c51c5a1064233846b1c5e47b46c24d5f914201042018d5f04621d743b68d6304ce090a6b1c3e507ce097412f94070032157c22b8d6291431114450881e9abf511c1f283e70b26165413280691abd228637683e30de60f941f382f10abe179c13280190561207e22e8041048a1d6e3b587c508310bc61f183e7057e0acc70442ef87c60f941f3875b04ce09e412e825f1bd2380402c80190abe164c01a82b91bbe0bbc22b8df085df1744201823107c60f9422e80a308321ef43af871105e20bbc640475b9c4e36b46f48e01103e1d6c6f8481f806a1654030845d08321ef43e387bf0e261ca4450475b806a16540308405046237346ef85d11bda207c3ad85b90c4a18b46fa8df908321ef43e387130e52))) (q (q (ReplayFast.packedGroup 6 0x1048ef51818082460212ac59904a946168c28fc908be45e2a4fc215077220e2a4ec8050f6146068c093eca937064c9bb9390a933366459a41c989b630f20e3c1c703da0722a4bc4ab23915256288930aa9270c5c1ff529b879a4a6aa48c0c1170d523e0008418a91b34d4673835319452e865db835317412ece26e8bb2a9170d8456f548980e2098aa43ca91176e0d445d054858a524c2aa41c0ab019d420e83e8f6508be420aa40ca9117ca13745ee547f9a0a17bc684547d8bde3362844c65f27f541e683c908320fa116c844547b80ea0982a3cc5ef0be22f1aa30c0e528c14ffe380821927fd51de2238fc0a8eb1b943778688a8e710e426a54718cbe05249075441801e51023e8c45d10691dc63b887d123c951be2328472a8db1e6c9f1546ba67a30fa9ffd3c927fe0fc2a34c3531531519e26e87bd0e2610aaa32c3c72531518e0188eeca8c302a417046918bda3072227c691089d42060ef80d0a0f3420483c846120e9420622e84672101517e9048834a8bb06841d0545b972a17b45c35451983230742f68c10a89f0b743094f9f9f3e11747cd544da89a41d42328f5aa89b11ac22e8f5ea893117c7d254478152033aa1bcc2b180e0eb460854338086033aa18cb91178617cc5f3542f97ce0edc5db542997760eec5875427972a2c241dc8b84a74715dc9d1419b8c5a066a2a7c0390a9d4f9e10d93e6a46f084c91b40078c6a001a6f4c5771bd1315601c8c549b2700f46c95407a78a44329dfc6fb277d4ed61b493b4a5e31c0c97852af87624aba97bc21b25ed216ea03885a9cab15ec72a43bf8afe0efa6eac0391ba9506601e91dea54f15dc9534d878b2e361a15cc57b05713a261ef8e88a4730b0c91c533581c64cd2981c1992605215e28b8856a7db15fc9f65411876a4b2273bc0331ced4f961d993e4a63b085498e41e78442079a427c22523f5211e352884e8807100c423484588062112417c22f105d363e0238d8ea81312c4a04524b8e12492aa06c37707a94fb60208418a7bb15dc41a539589f211629c6d30d05613a462bb80411d214cf6339938c8b37166c2ce86f48a5f14bc99e53818cbe0cca9acc0a9014a46d299ec48526794d46010801303ae033299ec1a30a154cc610281ff03c501be037820ea65f09ec9ee532781b611c2950c0fd238d363e1469206800f001c6c7516182e609ac6a748ada4b6098c0ab92a0915722ac456857093bb085410d821913b945668ac846708ba45828acd15908c24552989c5ef0df6187a23ac0db0c1211d2985c22727294aee059850108b10efe02083bea53302a415b4d998e1a3662935c381030d499e3f5847ea49b12fca05436f86de061a249c6330925477621185ad0885471e01e91c723bd476e000841a9dfb1f642214eb3892a3aae2c69196880f101c8ef4ea783b24bd2750c281008e035274cc0432379383e07f8e0e9d2b00f40944de9808237a2748c27723bd3a36142925c9d0b02a415a4e818e521f4a73dc05f27d916462c8926a9cef15e48ed4e738af20902738c5db056d1cbe39784189cdb4e042394e6980a64a62733c57909d700e412241b589d606d2730c5870d924fca72cc7130fd611fc23e854d088e109272ac45d0829394609487418e821f0c20b4e4b8b1212d2724c7c30f75391e41386b49c8b4c4435a4e4381c64cc271fd22102491fee27187fb0f7d38ee0ed80d09c731c0c304821b0e5738e41fa47198e561c6271cd2bb0f6938b698886b69bf3512c0454dd18bb2114a6e6c5250182084c37d83b926164d626e4c6a7035a0e8a6dec3b907662b2a6dcc547083536a637e868d26253696993933c9b433d0c7f6845f1fd13676315868f05ed3666111838723e9363611a8233052536261e492549b0f15dc450c67b04e216e23f9c7430fe6228212ac06304a9360615e8efc9aef1d8c8e74c55858e31521cdc39b24891e563f987949a8f515423d4d3d8bb617fa641c6cd0c0531560db91c704891ea62ec84568f27179422c47798eda473a376c279289d10a62ca806108511abe2ca85b88a9f488c8e744d78ce6135a2a5c24507821ea43b3419b820a0bdc0cd8244854700f41c780fd054e1de43ba87930ec60bdc2a48244800f001c6c34253a4f21072003c00706463632003c31d054601042bf82450ec61dd43c7876b0f8a094c3578c551b0237346a387c90f3e05cc37682091b120cac134854b05ea153c2a686250c5a095c6ce800724ce13a4286844f08ba36a42c9c5870bb61b1c2fd454b846e05cc0058009020a095c6ce854b0b26165c208863324ce36942748583089e15c422e85db1b5131561c792291b32128424c8da11b3a18cc3aec4f924cd1abe020857f054650da313c04127b5094e24a84b1096e10746ce8da10c5a041422d82f7071e351a080cde10c6a040424a8e23008215fc31386af1b0e35dc6c682a301fa09143b1876b0ece1db43c78743104604ac0dd82531b420bdc255862d1b391abe70e84951c7d189e71181011bc20c5c313857f1bf1189e2bf8041092a4d42080c1011c45066e3c78762820304046f086351b0a066c250819b094a50bc6e845f5842a4d620cdce45033617d46dc81730d5e0cac18b8dbc8beb15fc020817307c60f842fa862701fa1abc19583171cce1b241ea81b103be04ac730874108b61f0c20e46af87c60f941f38c831896) (ReplayFast.packedGroup 6 0x15f46ea54d18cda5342a2ec6a128b914c634d8530a94b19cca52547b8b5651ea261c53b098539b629f8e6c8fe703fc3f94513881e144a91ad52f246956261ad8c10aadb55b4ac5958919ad562e1a7835d193556261ab8c86ab0f4274134904aab0b09b4848558386b60d7457e5581a1ae432c2358f76aaff435c8658f77207a15ecac09309239d5596ab295832afe335aac1c35d06c22b52ac0c41927da00ec7ab4f6b881e3daca8a557f86b62bba8d2c04724a141c67a89070a347468cab491a5057a3e1aabec26d213d40deabe82cb058a40daabecf6d057e3d6aaa0c31723193d664e189cb08f226e27a8cf511eb140d6608954116513dae011923a9ea30b3416182c91ea13d6681a8f59057e3daa81ac2cb206955ee0bd820eaaf330a465f83af16dd098603482608a17081428542ef8afe01041775577999e0ed45b355759f0a09b47b35573a1c640fc1369092a89f0d4c5cf4ad1842a41b2181c303069529e65688a788c37186ca9d4b9997320eac585506da0da54ea2d2c5a5289d55c678090d504e642425ceca87175a0d445ce556f970a2e4c1a98b80aadb2f145d68353173955ae5c28a7d06be2e4aab4d1a3057e469295ad2b5221940d616282cd20694ad6788827920993b8e07e854e9d773aec16282cb1dc5186e95a861aaa734b1c836d2b52a71302660a8b2d07563022835d06b08be41b28dfd1bf0f51559e2c494e8aacb2a1c5e2835f1759558e1ae835717ed558613a8ef4aabf03fc24f9268aabb0f5c98493ecaab747ec18e93f0a11715ec2bb908aa2f315e42be857f22f109862d28260aab309b4a295557857e3f72aa8c04b095a545a924d2491e1e55447725249aaae4924816555784f209ac84e55559e1e09dc772555382de3fc2aa8c27904da3bd277ccf111dca0afc77c554f863a0612aa6d0b121c60aec8255543814e034a968c3ab2a852e865d08be4835f009c11c9281035d3aee75d82bf1d712b061a98ac09b033b3c6c08ef08c7f0b2c96841198c7e0462aa5c03d1db155262be91deaa8b1b2c193518da31a5512aa3d04b21620afc8865241a15a0afc820518da31a42cc15d904ca31f49048c790ab058a43928c7c2c1231e42caaa2d0ab21ca0afc81f480f901e2a72aa1c1910be954761198247005532261ac8c88a8d3203ca348aa8a0cf4544165906694d729aca8e50b984320d7ca9d50719f4a42e415e9070aa830eac1da8c06aa7f0ebc6564a6b86be29aa665d4fd199554f62c085feaa771c0c1fa51818afe4602a8fc35306be2afaa7ed51f06be53f2a9cc7030c3d54de8658de9207954d6108935a8c371c0c30d55338e06186ca98d2b5258d54be206840b088554b634681930a3a13d2a8ecb4d06a229e2665d51d11692d5666583ad07722d52665cb7d0756332aa95c52d191d0e5e2ee845283e707cc1cb5529823a0622a93c0950521549629692b2aa47050c0f452cb8a464b2aa87c1ff0a894b7629692dcaa0b541466c49f7843208444fb54a7a35a062a08cc119092128ee17c950f074128d603194a693c728ec4f1835f06b228d251dca4113de0d4451d544ba896021aa90c01500460332a66c53f299929ae537835314d5547ea7e8353113154764c183511299546e2c385faaa331c041f85517821e0512654c5a308652b7e22f9018889b0e3c2264ac5958a0d4c56f4c8d995232329e7cd5b279d48d691a85a3088533260c98191199154562ee8456aa27029c052820eaa2302c4107550f840a0d1aa86c04b01a6542e0108144aa130f0c90d530d828e0d2a073c01901ce4c32a83c4df199d541628e8cd2aa0714ac98555018a664c2aa7fc04d237951761e382ff28b953f644f8359127953ee436835910c14e5e11b823504724e5aa7cc37b07fd53de3f387b6a9eb02549b554f386f20ffaa68c36929a1184e2b085670c2553c61e6921aa60714fc9818693102d30d66168c21088e30d2a62c52329894dae1be936aa9df133c2578442a9db14a42a254eb83420f1c17c83a0a7cb08d411c8344902f201440b53758a464f941d9819126e953a62ea85fea9cf0bfc1d054e589be3112a71cb330772311aa24d1632892456aa70d02509324062a6fc017004a034a601c3511805537611393d6a9b70254a6cc37d109d0bf61b3825905f9508e12c837329494dae09e818885fb0bf41a24d5b88221034267480f9ab6508a1b6c36d26d6096440754d78b8e1a22a6ac37723e9534e1bb83cf07f1225e44a88970ae1247648d891d0ae1534617e92f8a7b307fc9ec4487890e133aa67c0e9041d53362238e6ca9671354a5984cea99702b415a54c9a6061f8499a54c78d1a064ca62c6b7109a070aa61c121038d14c629892dc8e331c6406446bb8be614940e3884d0d75530639c87a6a97f008400d80e8a97b0be48e654bb82ca0d2a908c37924215186a30930ca973096414940859d0202123b8c77104a952de0fe850a99530d7c1a88ca8a96b4b0430054b382be1242a58c25906ce0a4a9c0c20506951c960a493808e2b1c9438a54af8a561432a56c79b066952ae41c9311272146862ca9452883b010420e4f918212059a6fcc0331bf13cf68d08f991f1e11747c84f379e7a3cdc2328ecca9532fac1af8a96a94f166421651e3835a06942484dc5806639dc03091e29043371441054a582ca0d22a51c37707fd524ea49921aa943)) (q (ReplayFast.packedGroup 6 0x17ae2c8846508da595c21e8ee71e3a3c6421d84351e3e3c5c2c696490022004c2f5875f8ace115a2f5c46d1e3a15f42328f192caa3c6c07f8c551e261b2c32c8677239e1d9438b876b0ffe1d8c2ca84050afa08ac2328f1908da3c742da85eb0ebe1894b298f1b097e1382b2bc43d1e3a3c64b24801309363c6cb2ac6332ca713e42485415844a05641b89414a5c719a4971559784360ed405f95968e7b052439e8724a63f084c060931ea5930eac964565183220ecc0e255f18e1a57c26e2c2791b8948e60f2942b03c135de27c94088eeb48e43ba8d76ac9f18e4180564d8df637c2b25c5870bfd592625996478b1a1082b22c45f082d57262668432a81b18b491e43fd87fe50341fe41ef991a2c0a07cc0452b9103ce07981ef01f1590e1ee81490e955906101820d030958fe10283a0ac7b1bf40c9851d0be958ee06d93fcac73086c9bdc0db26f611d23f8c45d0fe158de57d8aa313d253c453a80bf2c722bfc1dd86fb0bde58dc8f88831279a2bcab1cd6390c9a2bf2b1ccafb13d22a8ca788a75017e084c57394a30be22a2c2d9861d10621ce407a80db15e5539e35094e6ac6f53c453a852515cd58d610281e0ac670ac4a88c0ad2a21570e134826b1e015586ab0909092db19a4344448b89f6122a452c97112da00aa451c8a5114600aa13ec5b304f935ee08295c28b8715e411f45bd8b7a170c2b84007800e35ea7c8cf91041d3dce7b282bb1ee558c61668f56ac5f58bc61583ad180d58be1db83a91981203ea34880eac5b08dc8d18904a9170d74a454cf396060d6c679562b8be217cc69b53bba77631142f98d3a95d358ac5748d0f09b62bba574c4d915d158ae5738d0309ba341ab14c55f0aae1722b13c5630ab61722b12c56b0aba17eab11c5690ab617eab10cc1118520d7c54f561f8b661862a52d33d28f65292b0ec669068d586e17d8342ac334d340f050bb812a062281bd037217641f415e8fb0819300dc0db80c8a8d30fa4a3454e1a9c2129424d9174ac2f0d3c12790908bf317442fc5615995e3d0c0dd8f78a40f01449035613897e505ab08c0a928651ad637e85ef0d6a4bb2b06c041007e3f3a996c57904f239dc99686aea3ab0e0c8ea55e98346088429681e4a6db145c9b653d9a7b258345d653d9a7b22f1c37b81ff2bd1583e06c9348ac1b1c0c5e1560b8cce133a9ecc6f90dfa2f149ec8bacabcf0decaf3560986460c5c0c3560786ee4872b02c30d2399580e31984af0cb106ae0608cfc834f06ac0d355db8086576ab00c0af08ad57fe10e8184abfb0c441d055fb8e2610929bbd3770d6d4c4635b93112a3157e698883f2a4474fe401e80fd244557de1b2921c95d3137c574448f835a4bf424795f2abeb06b4af9c6a7074157c61c3822307f54b2e1dc92ca907720ec33e536f8aba15bc32c52cb8a464dbc96555ef8b061962af0c40f0b0e5782af6cd2d09be2be2029c0530841069e0d3802aabd70e040c443f1a6aa0fc2af4c3cf07f94bf60d692fcabcf0f3c1fd469f8d3e1a8c2b855e5a8aa109aa85c0112a1519ae2ce866b0ae1000e29f853b0005578e3b68800abc317642b844518a7e14ec05185d308a1577e3b686ec8897006c0a240038f9a1c4c3eb87bd0896000c20c55cf8a7e14ecae7475d83b64bd2256c4ad0eb9577693c841aabb702ac01555d984f256f2aebc53d02de126c27195cb2bab1fac3fc55d3a8aa572a224c53f0a76173c22454358a7e14f4a1a55d18ffa138aae7c09f0895573601f849f082e49e4ae5c53b0a7a03fc23e55c9821e00aaae3c713282d5716333922c854f018421340a18eea028415381950e21570e31682f4ab831c241fc55bf89fa1244246866b269556ee3b195baab7b1f4c389876d2b77206c73b85f10b6d56e63858c8eab6f0f9433486f4ab6b09341734793816a1e4aad9c0150046033a8ccd19904c940a6814901908b6408231bc63b0c6e1bd2072c0e5236956c62d08262a633084410989e690871be4347931910861adaad7c6310c5e1bd2359c213077602fc0e245158d1a1454359538384360edc1f9528384264e0a071c0e32505198e33286630ae11ad636c86b4a44f1c341bd92268d2f086c34b55ad874e486aad5c159044a4a3c1ba8313030d56a610d80db0e06182493f52e386ea4b8a961c21b01021a5e96180f68c9716ecad4424b8d361a5c374864b0c9252cc217824aab53170412555a78c12036c93f55878872213a045c66709a90226045800101114eb61e393acab0b5614ac3827704e240b2ad2c5a70de9568e3858544ab43086ca9c4493892612eaacfc21b07e5567696180f4ab3705640c151df807a477c8e28122a5bf086c96f80eeab3318cc2455597a5be03e2ac2d0d52b0a40f2a4dc213077602fca4d55958bc2114a0f9c7b30f5e1e6c3d081f30665564e78684611e11564672193330fce1e2a976c70325da0fba096c0ff2825049e0968005024d186622386090df617b428c868d0c3220c43d687e709ee563e0fa8472ab1b03fc07e911e961b0eb45864caf837206f47f34ba796b632bc1d98ce085bb2c3c5dd83b3174d098616e8260ab1743bc7c2845f2201377e0188dde8b4b177c2d2508b8afe422aaa8c1db2aa127de10b89f6a95f1a6ca5754d38e12534a17ec66d05f9508e33494228e4b0d6439244878cd6121a946c22525194bfe30692fe9bab) (ReplayFast.packedGroup 6 0x17f401291a32a120ada452c37512fa06c44348025002e0334299852b0ab615a4205840f082217fc452890b122a24347d48906914b14cc295840b081e104405f8983139626b44cc89b9088e22924c1c0bf0a6614ac10985110052007c0128017130617c44c789971316064c06d80f50e661d3c9ad924b1145260e20584111f62260c82c898e9307102c7d8840f1f82104482c89b7088e268a434c70f10d24a6c4324869a43621a41e7888e90d3009400b81b1019621a490d855b0ad21aac2fe83c307fb1c3c11380250ad20ff415b9291234526060fe83fa92fb4c2c1ba4975879e57024b8c5f1133d24f62058411028612ea47bc56d0ab61962466c6e10a0d227e39c80f690e70dec90e47e1a5b61f844084513818259421bac97106ea23dc4ba89810c1221cc205840f0a2624f444f897d1062187c2f6898721d2233429b87f0919b25c443980250816005c46680cd01823dea4bec0db0e721f9c07a92db0182111c4be88cc913f102c2068213042e233444f8095130524f606d840b081a24f44aa80f301ea01e410988cd1307110c96085ad130e18644bec97d12ef14b4a5d495581b6117c23592db23664f3249ec6090e621ce43ef883125b6117430f451381b61bfc37d8983130e171c960952f119a01e4109897901ee4cec4be437592ea21cc1ba8513127a26044c386fb0816103cb1189710bda3cd479c93cd08be20c439c80f2927b260428989870df60dd413389750c12102c206840f0822576422189710b5a589c2f686190c421c2cadc897d105654ac28892fd104e23344aa83b30d71144e20784110a2624f44be451390e6099c4ba85132bb221cc012840b002e103c2088707251a49bc4bb853712e203344668fa9888e0304452cfbd09323ea2289c4e9130225d406d840d0e0e229496d87e90e7603dc1098217119a227c29b81eb27ea144a452c029003e009400b844711490dd64c0887304ce25d406d807924ca0dd44c3897912fa4b0446689710426111c07b92a325b525e62078411127b1a6c295850686eb26044ba86090a7e103420784110df624f44be92fd12aa0f6c347965506ea1b7c4c1865b0cba4d2c4bc56558df6595249ec98112ea1bec304868d127a0dd4b2ac82d12e217b430f493d930200a400f8025002e260c2d9861911490dd637d89750c1214fc208870b2b8a59544bc8375127a0f7433086deacab1bec20895c512f214f42078609088225c4a3a92310d1217b4adb865b279a24f4414882d07ba500436f89550d1a4bf44be55e5840a07fc0f255d990e6227c04088f6aba3199c6ad55bd881a1044addc15b09a152ee0d19388a89b18244d1543d8816103c7df898ea7df036c4d152a5881a10440a4814b25494ed622f898ea54b251c26b89b4a4d7067409981e4a3eb0dd495f5083a89a420a8bcc36106ba2b8a898c36b297944be0ad926aa25b0be41a55075875a1ae27afc70b0d11175e2eb8f5f007641d22ebc03900823ea22eac5d50bae1bd2895c37927dd358e2bf8d62941713745054f1b86d23c6c11186e323e944a691d85710bb646d2893c7050d11449626e8c44a24754548dc82e2a117129440f507d8c66124283dc0ad015e179a324d179211641f42ba907a8c8319043248570a0b704c40c3505989323f0a829c2b50562178c1d050018b4e199c2194fcf8bb63f3a17dc2fb23993ffe09b91d29ff70f349214fdf89be2a4256cd63715b11fce24d87f29f9f39c415980ad05cd207e2bf881e9e3f48840934f1b86ca088c9da93ee9e2f1c2c789c6670d113b9e33384d29dab0564a444db7a54a049a420c841209a0b1c7c34d578ce652ea6a3c31b06224732450c59711411d7e02f875e8fff351ca0b412589360492075c46b01d643023afc26f28791546255965489ff163c06a44818bc213fc22c414faba21f3a083c0af08a903b627f959481d7120423280eb0fb23fea075c43d08761544240846d0fb240047ff8ed50aea03ac7fe96132c920154aec8fce81d71544030802f0aea12042368fff1b7636dc2028477095213e42c887931f9e3f7c11582cb04f202742e88dc52b7656f438880ed01d60284a0b814f020e1d622a8c481086a1f647fc4481890212cc240846d095e1d7c2a8912c824b05bc07f8409006e04922a8c16f01fe102424a8037086a355c092c061097e1ffc2a8854d08561f4c3a28729001a049405d80829aaf12cc89347ff82de03fc01b8061097e11fc6ab87f48ebf10f478e45eb80c212fcaf2847c89031204009964689031d7c24085eb0b2210ec21a87ff225e416c0b780ff0a9d1ffe01b816f0ffe414c82b8061097e505c07f87d31aaf1d1439481250182020a240cee7090217ac2c8846524a6594c25e8d569dcf12042f5846d1e2644b492984bd1dcd3c4e77384bf086a449a3afc4810bd6164401b846508da05bc24d875f24a612f477396531aaf41542be843b086a44ac6ab91229dcf164482c857d087610d489891271aaf09e4ade94168ebf164482b82cb087610d489791251cee09e4312cd570ed51206232855908420044240849b0ebe18cc89444818ab21084008856708ca120421d8457225512062f5816f0ab2108400885670c4a1644232846d0ffe416482a8459086a13a48298481272a415a240c0ff09025154b0947ff8aea00dc1658e7704f21dac6fc87430e4e030404380090249)))) (q (q (q (ReplayFast.packedGroup 6 0x23264a58947119224e44cd88d51ee308941c081371edf58d493a48c9929615b42ad86590666252c4a3840f08223d6444985392be24bf41ba83ad11913d664bb840b0822588c4dd89d9136e22bc4e585ed026e53824ecc40b0822111c4d189ad08f217b47e1845f22e926ee205840f082224d42f68f591f7a11ac8b84935881a103c2088934928f1034207841109b623744bb92c1136e263c4de89b92c46251c4d1494b881a103c20885350a6614a446a88e511de23a4b1188d9128f17b42238935a30612fc8bd4923926a251c26c825312460ccc4c78935128e13641298799100a00ec19984170f8e1d1426e85110052007c01280170a6614a4451899f132e1be40c9813d09e9248e49a894709ba13641298923036e252c06080c510fe14cc29488610816103cb119083077a21ec442813d088e40424a5c98f0052007c01280170a66228c4cf813d07723fe41ba830724390cce199879908be201227ac68d129a1adc42581290f5a03fc27a494783da102c2078411128e271c4bc8533132626fc4da88811f52269a4a3c9931102270c9cf8dcd06da24b249ac1ed04a624d44e28947136a14cc2948993138e26fc4a589a725aa270a4a8c881273e270a4a5c3b913b1251e4a3895113b1251e20589471296444c189900892a30ee432689c6926b094c4a889351ede0dd44dd83b9075606c44b4c40f082219347d8896893770dd41dc840f0822276c4dd89791336273423c89af1116111c0608fbc9edf48741bd89bb06f2136c45a493592a2094c2998f6f06da0dd490e8f7106f6266c49a89d5273e222a7b8c37b13b53dbe24a83b9133e248c060888e92a3094c1998799100a117c4a8865113352536206841112992766439837492a320144a593b50665253680584bf2019252e208894709324454189900c928f102c208849b094a455a491c0250ad2102c2088923097e3d847d583bd076a0aec1b682b51ee1248e0128569081610347d38f5d077a0aec1da89d91edd23168b884bf22d52016205840d0822455c25f91528f3310342088f9d097e3e823acd43f2b3d130629d81fb0eb2205440284c086671034207841122ba12fc8af41ed84a6103420884d71ab61344ae895bd0dc607fc93f88c52ba2103420884d1081e356c4d782050dd2143c4e6865b028e21b419987990f5e1e743f387ad0a22248c4ed899b266a1a34223893509ee0db40f686fd07e923161298d5b0cb6103420884d72ba256f437184d103fe49fc0a3886d06661e6c1ee840f040a1ba4287856d0ab6248c46286590a6a239446c88ef0a761a3437c88130c1223a2494d5bd127224a429a88d4927300a400f8025002e228a494c4df131d23166ad86e3081a104426881ff0cb6135cae895bd24fe051c43683330f321ebc3ce8205081e1ba428788c50052007c01280171146265c4c58211032624847448928924714cc39e48c59ab61b8c206841109a207fc32d84d72ba256f493f814710da0ccc3cc87af0f3a1f9c3d6840f040a1ba42878511118a22bc45b8899114d231620784110a1e084449088c51246527c90d8374924726cc99a89d092430db4a4f9519076a2482462c939125624c444cc44723a121b620684111ab61b8cade95d109ae22644a684df128e07ac299894b10da23144a089511b9a4e7c1b68922a4ff0d3493f473d881a1044268840f1ab60814374850f028e56f426b8029003e009400b873d244222bc44c88a707ba4b044598893114621843048193088e084c06d8e6ca443103420884d1081e356c10286e90a1e56f4ae88029002e137c4e689af25820514475899b1116048406084471e911cf6206841109a208142078d5b0dd2143cade95d109ae251c4dd88a9136e0f7429d92c111ba21fc108819327de1cf24b0d2fd12b9070e2078411250e070c4b092fd137d070e10a819303853ff634686fd0d6d3fe620684111ffa12fc7fc511f84ea207a82ac4dd1375413e05f85f484a7094c1918317061a102c860911f2c1a3f8c20780ff26b6413c7aa90551c1e4884b22535b8afe49a40b890bca23f104486142538822094c24c84a506460c347fe425388161044191830d1fee126c88f41b5808215fc22d825303694cee2bf94a0a45319a41a24777820a0e3c17b877724514c860d0839ca537077c06644838a7a14ec2415291845600e404f9320a4ff0fec6655265845615f42e793e104894866208840b1f8304f425d4fb1a5fa14e24ecc36d0569261e38683f893070be41a283430dd258fa3e8c57b0fa125f61b6892892e315fc12049198c12262a486d1d90835242ea2f8086917702e4434c5e92ad1130626084f4898b205426084c5238613d21b6c37506da1c24434890d02d253c446c88ef11d21beca519265121622ea48ac217010203da486d4f129e6224a483c6ff120d1c261e787092431242e10b808101b603dc39c88310c1218842d6952e920f036c30485b324fd229619c826286db0dd44be88a506d90ff620684110a7a14fc45395bb134d0db6434836d07fa030448343fd9216036c490821312321824b26890686db21a405f81b1004a005c06585110ab615a42fe890d06da0ff47c385ef12e10ff62ad85690bfa02fc0d8840f082226b44ec894b077624544e592fd07f924561ee80db0a7e084c0c981c50e9a1c840a492fb116524360d88025002e032c948855b0ad2) (ReplayFast.packedGroup 6 0x3840f6825307fa263c19984c512f226dc43f80c11346111c47244c58362103c20889bd0a720ecc4b043fd83da03842ad8569131e320c3ab425383da03842ad856911ba4b04262898e83db038425e80df0642232407084d90ada07b44cd8dd90ead07b606f832101c21304129864d09321294192840f082240747a5894d08be07b44cf425381c2130406f83212be20dd40d8880503da0eac4b440e181c256f412940e181c2574412940e1881a103c20880e1136a22a46ad84d110da4a94374820507ba143c43f89b71372268c4c7821727de5134223889d1cda064c2eb40e181c2271445a922110d503862b68029003e156c01285690ac6005c206840f0822137c4558d5b09a221b432d86e9040a0f74459850f0dfe218445788a707fa228c22380db0c124b6c3f286df0d1a22dc39e85d705d60382279c3892175131630187568987588c3ab41ed874e0ee4af8837483871c0c31040df81be144cb11875709e6144c06f84c12c461d5c4cf81ed05d621dc4cc89190df622144cb868d10f614f428881c3131e14d446a82130326130c26241c38a26037c26096230eae267c0f682eb10ee266448c86fb110a265c346853d0a22125426c853903864a3c7b88941074e1984931922e910b21ec29e840f08224bf4294897712b2263c46a83db03221a3c26c821313364a3c9bf894090f7036c4c54757881610342088757111e231423288e91f551d5e2068411111224d422f8fc3097e3eea289c0df098207b417592c112f214cc3ab85131182221443d8447118a11ac36389348a27037c205841111ca23bc4d485131345230696080c101862302477c0df11ca111c4db84d90c9a27323abc53d133221dc4cb88d5131e262c48c8213032611e426c80db13364a3c4a083dd02a61d5c3a58737105a202c9b686d1081610349be862091d312fc7d348d9936617b44d648c58816103420784111189223e235845d11c92226205840d082245d425f916e90cb268c29a88d88a2711e47d586c708ba4162260c51110ca052c28985350a6614a4b11836d133e23544cc88772632265c4c586fb0d1a064c48c80db098213ce1ec83df12f90db61b684f311b10db61b688851112223c22385ed12690db61b68447126a239406088e90bda23ba472c40d081e10447d984bf1f790db647289d106da272a289c14b09b614f4288840f0822263c4dc894710fe268c10980c101b6182447b89b725fa25e44ae89bd07b60644975851291ef064c2238d971cd92196014801f004a005c207841110c2228c4538865115223dc9608979112622bc0608479088e3ef247bc8a9003e005c0148025114622cc25e840b082222dcb118f590bda0514a704865803e005c0148025114622cc20785350a6614a444988b72c4622bc06085ed28ed070e4cd89db2c4627542f68935088e26ba06fc1c32ba2037c2008929133510060d884012b7a00a400f8025002e228c4368211081a356c207841109a20814374850f07ba57444cd89971316267c29d81930df21a344cc88771232036ca384401ab7a00a400f8025002e14cc4518401131d037e0e180df0bae356c371840d0822134420782050dd2143c43683dd0cb622740f588e511b223a447788650a76111c37d86090d1a036c40a87e725b52276ae888f690d715b42ad84950cb1175eade92c10a66224c20088dc81bf070c6ad840d0822134420782050dd2143c43683dd028e07b417581b101c2084420080df0a6626dc4d189b90326111ca268e6d01b621fa06fc1c3036207b417580e10802356c206841109a2081420786e90a1e051c43695bd2ba2135c28884f301be27444e5888506db4e7c6e6836d126113ce4d689b310f64e7c6e6836d1255037e10883dd01bd1006206841109a208142078d5b0dd2143c24a92210a7103862068d5b081e104426882050dd2143c43683dd0cb656f4ae88511116a22bc45388b30dfe1824981889d07420e9c96a86cb116d037e205840f088e175c0c9853b0802037c403880b0fca1ee43a5933301b621ac44594fb1241037e0c98231102213cc36c8105281639b43fa80df01c200320e1c1c304a726d412988e112474b044e38977137e1a344c985110816103c4e196230bda1bec28a884b0f5a26ec278849922e5094e4e188811326269c10980c10c12036cb2680f5138e1cc44bc87df137e111c96d41c383861b2c32889c5138e1be41d385110a6a14a44708993137e1a340c98881042603049bb41c384a6070c1b6892d0a6a23844a889928387264c29a88e10ca2271432a89c7122212540f68511038614a44df41c38772085438082eb0386527c1a694c7023a0c9a0e1c19307720854205840f0f6e1ec43a98827038607149c880fd0a9e41aa488c3b9042a1c04288835f293e14a43db87b1132626fc3a987ad104e064c0e291d108ca4e42129c655138d07b612981ed1246252c47085352582271c4aa88f7244e0dd41db8910937725dc4df89bb132525564c989b512aa25dc4df89bb888e269a4aac40b081e10448af849922a9252e49181ed04a62326205840f0822252c4a388c9258225e446e889311aa239426c847911d657c443288e911b20dd4223870322e225547de48c99296102c2078411119223bc4de897713a2267c23c96231366111c8b88fbd08d624d2464c94b1192136446e8977136e263cb1189d91375)) (q (ReplayFast.packedGroup 6 0x17f48d1488f872a0cb4197920e91131bf49c1469781b61a5a43ec87110de0eac4314875875a240242fc21906b615a2428c851117a0eac480485187520ed446344798dc24aca199c21b06650f4e1ad92c285430a8431e86e507a611e495982330a6e5894ad9962c88f30a8411a802322460a8431e8235046e0b8410086e50a8a0a8431e8235046e0b8406b82010dde4e5c1e98479040e1bac1058511047208dc1d28233046a2624468895710ea24fc29f8191042621444c884d5086e10e4924829511f1214611c8237074a255c1ed898d0ade009c25e815324a61d2c287880b10a2265223cc6e50a8a548411985332c4a58b21e9c237046a0a84170863d0402035c37286070ade08cc2ae8f6b07a654842a284790a66217a23cc2a1046a08dc31e86e505c208042b7855d1ed60f4c2a2952101ae181c11984790a56217eb1291a3122e22f4433920b123d11e62ae82a1046e18f42b78f6b07a654840138233092222248d189130a7615741508235046e18f437286eb05c2081c100856f1ed608e41d283d30a8a144437793970416035c30384d310be21f423c90fd088e250c43c895b11ae0f740a982130322470c428487daa42236c43e894513420304109815311ed217e4af88df1382269434987e1888e1f821e9c6e50aba00540f5842125661bac96e8233046e14dcb1295b32346242448984470ad90a8611c82330aba008c2b58229046a08dc42f88fd111e249c49985ff0be2224ca9081d903be0f4c0d8893722164134859909f218e3fd428c851f007a03f4497812b0bae1cfc49282a10e22017ca198f10912723f42b5855d0bfe224a1e9c88f07a6548244ec56b0aba17fc11982372b66468a449c233046e468a447c8fd046608dc444918c911708cc11b93a8911315742b585fe910b08e485f4881842e02040bb487fac4a468a2ebc1ad0bad21ee11c823707924a0243bc8770932126c8024877a00e12948a0486d8e021a5a435c4ab2b711e96110853503c51e0637486e3078626041d042cf83321a4c1cc82cf0f021e92432c5a105124972430c3a1073a178c742481786ee3fea40ac6090ad120160ed80ab25e91e6624d90468eaf15fc2bb904a8e7b00fc39e4741807e03fc39ece3f08351cae37e8e2d07dd113615d844c8e2b585494545d7847208dc35383a48adb3dfc874846b220515a6381872a8ac7171c14c455bab865582289cebb1b01141e38594d689eb19a41a444d7806a242a262d10b0fe243fa206c3db0dfe1032261d15922c6456c22d9168892f1c5404344118cba205c428440f843254ea206c6092605102e8d886ae880315dc953859524790ff6383928c86eb42a481e82bf21ad0db6854903d057a3dda078c7e70f5a111cac792d681bf0f1c9c3402987664a1200bc40d0822037c00b8d5b004b134400fc6e32a1d005e06f801f2b7203c4014801f01be009400b840f08220dd4112854524de1b8406696230a0e0db4a1e84d913350dd606f921881e3007c06f840b082203c47e089b481e3007c06f856d0ab6125411285452b461c1c32c402981be4fa400f80f100510cce304953881e3037c2058411027212ea014c01f01be15b42ad926f0cb1007e06f856d0ab615a42b1801f115600a49f4893d138a137c4da402981be007c98583750ad2158c2ad856d1156102c207841111c200a424a84bb0ca2271432a8325063a0c8c189835f138e0ee489a9137221e44ec82f81b5227100a600f88e10ad2158c2ad856d1156037c014840b002e10444da81450242408c80a84972025007e06f8029002e03c41998651028a4c2c38583750a8a27741ec81fd2712007c26d814b11ba26e44db887f134651349f7898f0326533200fc029003e009400b88af1152229c1fe88a2866703c42008333116a136432a88a886671954199440181be4c2c1ba840109ba276c47589d5111637344cd440181be4c2c1ba8029003e009400b88b7112622cc4308dcd114503c606f80f1127a0ccc45484d911690cce26d905481e34fa406fc0f101be15b42ad8025002e130c06640f181be009400b80f10a6a0332078c0f1098a0ccc06f80b9004a005c06681b103be076c4bb92c1128e10044dc89bd10fe219430480db115257c41ba821b2c991006b11840b0822538446c83fd13a217b44e543fd881e104423c8447118a129480e40f1898a0ccc29e80df0172135c4cc8919080206c40ef81db0a6a25dc9608947132e267c49c868d0df60ff4af8894106ea57ac1ee866110ee01e440a821b10f61ce407844d7880213141998535133613644c744c58ada156cae88401098714d496086588983432c867845d21ad11fe81e918121950cce1998401a9be037a1fec1db03ae47d2199c535124626d2129c21d1edd07b6102818681c3575423f40df81c214d429981ed04a6037cade912b11c2271c4c98375110237344e140df84a607b429980df0ab615a4205840d081e1044328831b243a0ccc4e389db133e135ca7e84008667094c90e837503da14cc29a855b0ad2102c206840f08220ccc26b8ccb07fa10062fd8f3c87fb100446a43338ada156c2b485631156238448889c484a70c8406f41ed81be0c842608169097a14a429984950a2223240f6880506661e644cf89970076064c89583750dfa04f43a084f483db12f446484c1044a130c4cf83b906ea1c3c1bc83fa81c3) (ReplayFast.packedGroup 6 0x244c23284630bae1aec48048c9879a0072462c2a126364c1c39c896710622152037c07300dd230e2e085bb0ae1230628e949a917303048f842b5817e4bca05ac0b50bca0ad245bc369257d0b6e1d2820f05b64aa245ac6fd0be60edca5548b38d9618cc8f192549163064c939949d293d000600080090251167e02082751cba4cea2b2c5650b42167c03b802a81e3146430480f0915714a42a281ff2735229e31984af24a51a0e2d082350b061a0c33f95af0bc615c244dc0311bc5168e2d195a4802f005c8944641802e190244cc017271503e600b80f88b7b005c2de4897802e576a34fc0170d3d19ae00b866a834f005c0d34895802e5862448c0172699192e00b864a8497005c1254663802e198a447c0172601222e00b94a6910b005ca8e487d802e4f42097c017025d21d600b923a90c7005c9af485d802e2e8a0b0c01702c1214600b91ac8c0b005c302402b802e00aa2b8c0170ae1201e296930a81cb46e422a839701c91e26191912e8e5700ec20b432d87760cb2388c6fb269d127610d83f4836b12740da470d8a32226235dc6fd20e9070e30581c28d5b010c94d468b877258f232ec2332c59186e02089708b4f169cae4448b8c76122a2b7d1611bc1156e38695e689db086ca9d415d82ba586a1c9c01705a20a84949433187ba51c2197c51d298d0cb606286ba85470fa4535422985760a8a0f9c55b205a40f41378ee4835f12946db40ef83324dca06ed12101d63e22051cf6905763d4a013c0c30be2481200ec01d2582028a00ec01d004e008c00a88a71179007611c823701464a04013801d10a2232a00ec02710c608e411b80a32502231c150823507c2487411395f724960ddc00e88c311220cc445c4027804e08e411b80a32502008c00a921b10ce21f4453401d81460a84168801d004608dc00a809724de05ec29580e9035e083a013d21b054208a41c9821301b2028c11c823725020f7c11a80271aae03740f989651382064429e832d0e421ebc077432d847208d46ab89c1028e052c1a18369116107ce11c82a104260364051823725020f7c3058703258e1ebc70f8783242e07cc39081910cba258a0f9c2a10c1608e411a8d5707be051c1a5865b0ec20cbc11c823701464a044b1895f0a56052c937889a81bb08e411a80271aae0f9415082290726084c06c80a3046e4a041ef82d1003a008c274853b032606bc06e860b0e064b1c3db87af03f6051c1a5865b0ec21a4c4af814b11360894a6740dd847208d406e80efab3e0fb4380834d2452274a06ec239046e028c940896505421ebc3d093a7122d009e15082290726084c06c8239046e028c94083df046a186c077853b0326009c4b2894913a61a4c38083530cbe567c3db81f303f60cb48494027832614ec27482a10426036411c823701464a041ef856f004e182c38192c70f6e1ebc3a981fb0f061e8490b883f0d161ab449d80dd02920cb43b0889b222e13b41fe849122291ab6150860b258e1ebc3c1883f242e1e84381853b01b20f7c9d391e9111e23fa345c1930a76084c15080d9047208dc051928107be14449fb8957127e223c8f440ef8c3608a407782a104260e4c96387af0f06485c0518239046e4a043458963053e244a345c3930542182c051865d872a17a497740ef8426028c3838239046e4a044b2894913a627240c8870106a614ac2a2822501dd186e32680a2872b1c1c9914229847208dc051928112a6008c00a80cb0452240a1c9d21b07260eac1d78902872708e411b80a32502486c42889528663093c0408331071e3bda198c2a1046a08dc12780811de50cbe1ca888485ab03044824229875e222a051c0a3046608dcb12918c81df0a841fa87b71162052474489aa81bb1ebc3c187b707be036410d883f066207ea051d21b047208dc16a891f01461a2c1dc839d034222f2051c32f123e0b54051856f0aba15ac2b280dd06fa225a06ec36711fe0dfc48d834d0dfa08cc11a821910721ecc41b80dd052a16b49e540dd80f20d3410c88390f6e1ce43d98749072622141bf891b10ba099c150822911fe05249ff817704a2137c08e80fd27f200f43b1876b0f1e1c443a188671b3a037409580ef195e1caa197c2d5123e1bf405182a107be08e411a8d8d0b5a197444a82190f1248a447f891706a2182ca9d90c90c36424470d90bd0f5e1ab419787608f13197444a891f05aa08e4119891b06be432419383b926de050c45e465d814608d41199526872708cc81f42d5a436240a051d21b12060a8447980a3243615bc11c82330aba15ac11a8565046e247c480868b0dfa424c70f903f2156093c16a826911fe0fbc6ab87b70f5e243c1c994010432197444b92e312391a2e43a89028ba71184799439385420f7c11c8235046e424c85590bf049e0b54169839311fe50040fd865b2619028e1508239046e175c1cf839d11561a2c0c781a1116623ec4a789cf11da093c05185d309ee146c4ce45d38542201c3c480e31361028e45988fb1156253c150824f2436261411c8233046a08dcb0b9093205a423484785d301460a8c18e8fda916708e411b839d034222f490d88b30772240a459c8b3115623fa459c239046e0e740d0839f0d16175c90d890311e6244c45e834f115f147439548ab847208d411b839f073a1ba49c048a983fe0fea453c0cb1115228e0ad808a9127))) (q (q (ReplayFast.packedGroup 6 0x28e9d480a3058e0b048184969a84225a24b9d0c91eee0b1c81e4971908240fc7bc82cb21c9059e333816692d338249d58d8492cf15dc2ba90f092cb00fc7e64963aaa63c324b0cf7501d6431a477cc9711de547c56a48ef91de2ac24afc17102ea3b4a2d0c5a1052102c605882b692bb122426848c38d4a1a844614939874a1a8449c45a18b4246624adc5d50bfd25660ec950c8b7b1a8435285bc8cd7179c33547958f2a502a4abc6a107492556332826492a74d142ed94cb0cb925462cb85952145034ea8980d2929f01bc219494da4b6466216dc2f905b5252e1f382e3236a01b449f494980da098a4a3c3e70c1e0b7c32e82b6835f00fc0d741d183a23efa073c06901cd2516334836b224d250e38295b692830d445d2493fa4b6098a237c51b08dd24f699b866f0ae124ee51f8a5b06a628e249cc6a50ae124de0ba81711dc124c6026944691df23bc498493595be4082499cf451e9e11747a4493186b2321a497cce715f60d44651466d8ce219b42b845e18bc21bd2496c04f237924ae34086850de924a67e782e2924f39c41e48600924b0eec57143f9843a07821fbc3f707f20804995492382de3c9a03bc43700ed22962c593f28b5316a44524921864a13ca31cc6510b210cf612681730c720cf42ea857090fb19cc0b2951310f9247e103820103c924760eb81cf041d246e48d83b7076a2dea48dcceb07762d7248cc2871e55245ea1483b5076e2c7a489c18102f6544a488c3672889243e92d82649213544c067410d821a00aa482c9051eca15d47b149058af215f47e4490390a2474a480c0ff1c1e12fc933873e83df323456281ee91ff337c1a88ca091fb03f486148fba09242bc15f910a91f3434c0dc8f7691ef4f0c86b40c78596031a204c405081243d2057c0b3015e472a286c69f0a1923a62028063252106960d480cd834a00aa032c04b02f205f4a8988e9019a072c03248f38b025072477c35106be326a476c3e502b2083a475c13102760e4a35dc2f907861aea00bc589002d23a60119513009604bc06648e78942138a472c6e30a89238e383930491c3553c0c548c78a46231a46fc22511bb056c0c348db878644aa46cc279103d235e255959891ab15fc94e48d1808e13fa465c8cb02ea05bc7e848cb9dd205c4768423f8afa08fa464d32f2aa9231e37c86b6918b0644347937687e308541d583f1250d14de29b926e9177362432c40c7a39e00e406345b78eca1c5c2db48b18c5a0bda457c5590b9122a6019945284d700cc1358e7a86973cac1a5489d80664f6c904888291270b2c2359180911b4d9c20d48878932358a441c03300be09ac043487f82e200fc728487b82e249a2438c4bf10e25154a054879807e36da438c4bf23c9107699d857f26121072437c35d1bd91dde316877690d3036c30485ef2409219e01e95588eef0aec3bb4855887a124a3eec5670ab217fa3d1c727113513de2c485fe88c70184231446f8326111c23787dd0fbe200c23986d909ed1e1613b82751e6d1c360c9853b01b6470c38647819b7a29b41d68a6e85fb0c5cb02415da962096417e82470492057443a88988d770d943c08a3b068e1b84454465d8022006405880970baf0604abd456b80864d722aec3212bf914c632786430ae1118e25f816f01fe138c3fc87130fd6515a1e8c81b0d5d0f2e3059532878b11b487842d58df617b4a0142a18d1a22ba14fc21d259e04e40f640ef8bda41b2065c51d1161008e01180ef05aa2274484891f1206118c482402381de0a7c00e83cd04661574011856b046e00540658893117903be15082d50d760a7c00e83a707960f441e288bd118e03bca8188e287970a8416a80d90d76182c00e83a7046608dc1e589732b424ff445d890887970a8416a80d90d760a7c305801d074e0f2c46587032b424ff4acf87b70fce4af423288d087971aac15080d90d76182c00e83a7046608dc1e587032b424ff4acf85e901721edc8d187e7257a119448242d5913a219a14fc6bb0a620b5443c886f10ce0644150801d074e4abc14f888d1c861e143c187a30f5e0e64964869310e2540c44142d58a621aec10982d50bae02fc46245d785aa1aec150891f273e241216ac6bb0a62175c10982a101b20b5407a87310f06485c32e8903053e254a32ec3cf00390b5605f82d48baf0a8406c801d074e1c0c9fe82b505a914c615086bb0a62215406c81b10c1600741d38023002a032c2eb891f078a240cad093fd0bd2030432e45d78d7614c442a82130542175c05f931b0e621f7c43d89b1139e4cd44ce4855836200741d382a10466008c11b8015111a0f14065886710e221a497845318bae1aec29882a10d76182c06c939f270a2412298c6fb003a0e9c150888310ce1a3428e85ef242621521e5c01d074e0a844b989850796254c481829f2b22390c22287850a621e8c9d2897a8d771aec43f89d7110e239c10982a1003a0e9c46489c90bae25943478191122e02fc98794c12635232644388e70542036400e83a703261a3428e88c912fe1bf415a8916919300741d382a10786245c4b280bf261e47c43d3487f910e1aec4738213135600741508917017e4c6c39887831c860a7c1e489648d7708cc11b95b30d764b0443f46bb9192219c48289091206118c960891e88c70a8400e83a70dfa4bdcacf87b70f621f9c41393352666) (ReplayFast.packedGroup 6 0xf9419485a9066e249c6d0908301fa09143b1878f05e60e342da82d125c203a44e18503041d16d62da87bf1cf5249ea8a84810de91efeac58da10ada273465087a989be16cc53e45b5892a14a42558455195e562a246c5430a8225c4af481e103d6123422a85b50ce315b466594e10c2f11947bd45b5abd247f40f5848d186a2b14ac542618b52098437a44f5808e180460786c70f523692215c9411375106654f9589170d0d561aa89c486db3064553835b17210c0e5e18aed06b6335204bc67125c1019e0338a911bc62eda033d48b19e5011e21e8d8107fe0db46c0842b08821bbca3a8ebb008e10e403c809724da01640338303107a1062215c4391b023634493804724da025c033842b0ca2190c04584f524a60c941888abf219a4244868887710e242f2215c047012e016421c84411b020db403c95650833435c7bb90cb21aa433401d857b083216543de87bf0e261c5c3e5842b097a292406d85b509ba21b456a45b58b6a185c66b4927887211046c0836d2afe249cab28651246238fc38595b7157f2afc7288a8709b62f0271fcc0f0046199c99e93cf137201144ec89c51c7e09dc82049d9975612945d2435593b22fdc1aa8a9c9d83468c4b883c724893aeeab2957e9d1300dc7ad49b5807626d2742c039007a3d12716c1731c6238b46f04d81887a360273dcaa7187a136c61b4e71a21a3fd472ed04d10ce427a6c0c4411b020dec1a6836d00f20c5c4688971124e397450e8c271822307c30bc6170d2d39b6abe904c9ccf1354267815f0aa1360621e88d11b013976826955d21e1360618b836d12e211046c089269cb302d48d14927a80e249a457c561115d2a6654183ad152926e64dc8a9919160d5456c4b9d957e2e72728cccf15322efa3ccc7991f9939167ed849b213138feaae84a51f992dee5a98b7b075a2d72716c59704da219ca2980391e85387e84d910904da41221b6cd4306d9365e6cb90ee9c373e1482582c721c5383e81f82ef21b10db61b68ded8e1218026f1c35f17c936f65b685b316dd36de81f955d21b1256e2c386c312b536760f4871516662cd42d98b089b2f425413690409ab7341c5df85b31a09249e877955d20950db621e8c0f1ab6559486591a5207a55744b9892706d9356e1c586010caa356c5744a4993ce293c26e8a489b1b004c92f4d81984e2e1c2d98c289ab710e499e4d57862e25c2665c4a509323d2c22f901c8e7f396439f4cb5877a2b7c8224caf958a328656f90ad1ef64104417920d1ccd2b7e1de845f1ea52b1682290e9287243f245ad57504da119484f48b3a19e3ddc22f90ca915307fc0f040178046005a44cc27911510ad61da82b482bb0d9c0ae47418a3222d224fc49f0e81225600e889490bb12ac459463d8c7a2262350c02310b9169e56f8e1885ff1a8417f4559958a3862039c0730b4d116627c84a90aae116401085590921325e049808f004600aa4e1c24d1385324629e937e8eb3084c3ac46b58dfa4b2a117c3b70d69028611780a0991b1bfc9564c83876a413a08bc1172b7d210e1d9884293b7276c81e4a4186c22902607c01123dd2eae82090f105963dea5d2cfcd1fea0b2c7a14ba38086478404b49c7938e55aa2ccc4091fd24254878904121ce430487590e9007a1664316926490df21bc645835719d11976056865c957f479c55f4b9f86d658720b0c34727ca05825abcbd917620d7c5454b4f8df24c42447d3e5111d2c365ec944f17612c2e22e9148822b04541074adf82e609bc6a749b993722a2a55fcad5069e2afa562c17304d23782558ce3508d6361254cc35b069e2b0a536cb6106ae2d1a16ec2dd14d926ee4dd8ae29283250454a42dd85ba0ee41d58baa94db2c7c5868b0e85ff0bfc1cf4a6ba6aa071a41cc6fd1c8a20e2269c60509a528fe51f8ec708ba3b3a51fc46b08be3ce249ec93d0de9273e4e78a9c816702cc22a4a399f9a09b47ed49cd939a30e24edd55d219527661ad834f1531275e10a83f493ab2cd41dc8c4893a70eac60749d1826e57aa375c6eb0d9d273e55583ad153504ce099813f005527365548121166919ae374866a939704ec098802a9393558c60d834f1801271e4e38c1b06b62aa24e3c35d06c22a724d3c891134d27165c28a7d06a22e0212fc24d04be270e0b9925a83a347f40e849c1953e308c26e8c288d5332c41d78b5c8a07140c35449bf91223e424dec3a9076a2d42003c007020126ee5dd8355192126e65d88351173d232646493d2936f56bc32c49b5807e3cfa4aec15f12b926ce5e28a8709ba2f020dad0cb219e434c85e90d1036a40f24d8d5751ea526be58e8b0b06a62c3a4d6c07302b610ca1a4d0b520be0afc89e430386060d224d5c3d505f20e924d4d0711ee60b041639038934f06941ea49a58aaa158432c49a38a0211524c0d0b7057644f24bdc97b13022d3c1d88b6293433b0477482cb1e4d267e1638f98933b0b241658f8c93370b2c8a34999a19240f416490d6932b26547cf49979b0a38d41658de0932b11948cf499388a611542ab801101a90cee19d820e932342a486b82c32191263e7bb90d7059a43224c6d24121e1262e81f90e304f23c0a4c4c1650ce644b24c2c59d0ce926061d483b716ad25fe3c08a7a92fb58bc65683b119b125ee1da83bb075e32d24bcce09058638d2433c59710cd25de70482bb1bc1)) (q (ReplayFast.packedGroup 6 0x24c475380d111924b044e2910d21ae02d47fa42f981a258a4a3242cfa0ce3e5a028d21d059e48940c48cef044a23b429b82f90b3a014409d813724a2232470d89af0cf62ee450883b5017e3de22cec2f9059e33bc912822519ee083c0c480d519e514de16782f9244a33dc1128cef041e062406a8cf30c0214dc06842f9859e0624903848119e50b3e2ce92c10c02167416781e7243a3672167c59d258218042ce85a9044248743df801d132220f4ab282cf243e48040268555019e0064221887d08650b3e05c92c1243a23248c6829d288e012caf4832712be0be454a8a8f150a2a6454185f3059d26464cc8973926226422d4c481240648744ec918d107a511c025832705f258a494c459da43a1efc2ce8707194236840688051107a16a490f92510b16003c22185ff0abe175433984328b53232470d867b17722a4c58e8175076a3c0a028c973243e494402885a89b43167490e839501a236764b8918f243e3672650c59d090248741ca89d919420344ab2921f231e1e4c1944ca181a225c24ecc9992192435c90182cd1eed1676300859c933f19ec0ba8a928b53432486a8fe524663ddc86585a90aee267a2cec59d13070c944ec459d8b3a48744c18ca09b3b263c3c98d8d86525592650c91721c63f9c05a90c893074874464921f17820c444c7883d239a257c2218ca1252a260a2cec59d240e27668c6937112e1167690e859d122e3f9c87290c902e227622ced21d0b063cac2e481f30b3a487c9018311068a463c41e91b9246643247bb88b31fca06dc5384cafa46a32ba679d18d19e625c26c0c323031132be65784429a1b26b422140d5a43e014406a84430aaa26b2679ccef19e60622382c0db056919060ad933d24ee098a2efc5810bb64fcc33187050bfa166c3204237846e177c2984cf7840608340c54cf3846e012c054942510a24652677c20124b133b606280c313e5338e4ef8a1106be280a66fc95f2465332e40f8ee4998f2a4c0ba8c52996b0edc1d48ad2996703441944caf8dea168c33a4ca1a31e49141948af112fa2bb42f790e498a73c4477282cb1d792f062c7920097470b0c1649032939b15dc2bd9150933f06dc43c467f8b0617222f1c5ef160d177e2ef85e30cfd26064c09068933b26744e6899f20d12deea3e8cd485d3081c1744b3982220c02570c081042e241a4cec9cd133a58c256fc8c329d52b6e9e691b308e92b162f786fb11812afe02880d4951b1ed44168a5694b71b647234a578bde18724ecca950be62a1a4e6cf8d20be0b2c89e49c5a8f250c2066c39f07420aa40664927924e32cc1d98cf6937326e45bd8ceb076632c24ddc6470cae21d24dccb7b07720eac66349b794ae27a426e8a5a880f15e41368597080d26a652489330bc238e44a049a399be314c67794c9196525064a08cd092db25b44d184d909ba2b624d1cae109b633a24b6cced15b6137c671494789be2a324a0cad509ba335a49acf51135124ce67f8cfb09ba2b92495c60b0c122ce248dc91b187630541dc8b2c916b22d47d681bb1e89249e5aa8b60916b06f40db901491530814454486782e636cc71888671bc11236821902d091a40ea0eac1d5039a083a08acd631fd1044608881148f7f0f9441e8e18808f2e8c02347a98e1625b2351c933126a119423590108bfb161c2ea86bd0bf9185e3de87eb0c2d1a1628184528d034e542b396528c8747dc9e64617a086411c926903a8bc32bb468684dd1a310f162f08f7b078a43b22f0c5e108ce11a47c345e1a21611ac7c1456d99f21c0c34b4329865215b22eed03f1ac643622dac4a509323fba2d4d0cb0b3312947f245578c2656ba281c5dd0bc113d60249648891b21c4823448b8e922202240d6292a79011e21e804684b714d4a9140e780823a1205ac67b02e22a4a023c0e707fe234424084f5008e11040738651246251d432783290ada560460786430916468c4b880b524e20c8c89189d904b626e2245c3550e1656da240c4f501ce011cac0848112e2271a240c4f5008e039cac08067065215b422089c72346501c76085f1248a19ec9ea83c917d22c745088dcd1771039e073833b862e486a194c32926723e1a19bc3d71d0a08f2073c31b01cd0ca622e861681cf0c7421c844101ce19dc7168329008e3634607836b06765014738831712e20cdca8a845708aa1a8c49543379b4215b419b84a50c2d0cee33b8e2d0c9e008c34286810c9a0c5c328864312e221d4495833b0bc60adc3538793296636942468538867746d4100820b0a8a022c24584811b420cdc252849b21d50cde2b68cb50c2e43c2194cd4301cf0c6c07342f38d8e3692130c5d92c95039e27a8439063a01e4023838b08824cf418b89711b1a303c19d848d01ce19542958e7b08aa562c6d0856d139a1ea461a40e7808e15046078441267a0c1c4b089710c920f941948337237236842b69083007a03f412287630f1e0bcc1c682b1056e039c4a385570bc626dc130849509562b7c2cc4337808e303c6c68441091a150c4b8802307ca0cdc015935d00d2268c2d4433b8e2a07a46ce8b27166627d4ad48b2a866f003c0238c0f1b1a11044b883e50a82150c24683370a0603a42d484550a020cec49345a9ab1615b484185b5116a52045ca8a01273e2c22281c2d1224616d219bc0470a861504016800f060e25842208649181e) (q (ReplayFast.packedGroup 6 0x3b424e4d04121de09e47824911922251ea38ece7700c21c724e3c4a51ac526f67ed81b71ecd26be8c090e6935b3d4c6b18f7a933f081c10081e09333412488482791e1926460b7955e93032da453884dd16dd0446088964e92ff46fc6e8497d8c164bb24a5ccbf16de0ecc68e492799ca314465894c919b502f60ee84df017919b60db8fc48c7718ec2918521178d18ee58f851f16210d2e336834a873f1b8c493439d9b9204641cf839d0c76478a4a1c5b30c390ba600e82ff073a21d4174444b801e112a493c6e90dde24f2492c3df2c1d032606080f28017002c064490b8702011a47dc6e90dde1bc449e48f586d2011a34fc0d1027e074c484450f8d3e143a478c325031122ce14b801a913b00d402f890a90fb21f44d7486f90de2c32447c9bd2a7e2d6243eca6d06ba0d3c5a6481da1ae432c81e88931eed1fde112959a8fc70a4400d47bf97f630e41a98c148f1b544c97a464b8f1a192c537478d876a24923c0d0cb1eee11a4869475b8532006a179c2f319c51cee652835119d10d661ac835f19151c165558c0318391b0666c8c9d06a22bc234aca6706a22c8a31ec63d13c11a0e54f866598220d445fc464b876e29ea31ec75b143518a66768b11017e281230cc2ef1ea5177e791845d1e49170605f82a385462d1c537835916c116ee50d8a2706be2782240c4810b5316a4234846b229d16a67cc84671f29169659380c1143516769238dc9016516264be9436898f16242638467161516268a3914f08b6452a298d14305de41921a4c98117460d221d8ccb515c60ec456544efa28a3c8c13c9060898f450c230913e8903451c8a1846d1f1d10ae54c8a84883315f46a9824487232f4c54584dd17b10d865ab958315b20d846744355ab5e57ba179c2f306b62902179c9e506ba27ba11bc075111d04262bd929c81d303a408441dd8f0225fc57183ab15a502f65aa8926816b1b1c300401b816a17a400d80bd0e16008c0ee921f0b1208dc3d4947524621a2433185db07fe23244a58b85172228045bf860b05b20d540c48e4b2b710b6610d906c846f10ec0eec0bd004602d41ba870b00360774a0794750d1256bc33282371192578430082f3170d077605e8023016a17a400d85810b760ffc0ee818919ee4a5c76a92070bbe1804a7482e303e64b045c28b9114022e1c5848b7f0e064c7a0eec0bd016a0ffc2c085ad00460dd400d860123d653a4325894306aa22cc0ee40bd816a02f44279225031233bc67b8225252e23b424081570fba180438383fd24de1b047348cae817b006c05e921f0722232416c4391887602f600d83ff138e02d41ba860100a2432c7bb88b308d2374429590d2816b02f405a87d9031102d605a80bd243e232400d82d994fa040e3ec8cde81ab2724ab740bd816a006c221842307fe10644279225031233bc67b8225252e23b494a80d500de051cac28ca911e223d45c28b9114022e1c5c48b81171a0b9c1ec8703043614fc30480db2c7211d43308b7f0fc61fa43ef87e50fee1e343dc873b0e9620a436f84c705b24b1c07a809b0722500c16a85cd0c5213bc081805f017a003434a4419816a0ffc221801b08321c2c3d4868923520d5411b90012b0a003c00c8b87019e560220cc3ff00a2271c86595810856435a1b6d45b172102d621d85ad00360ffc05a85bb06da062494b92071daa07cc5c28b91170e28045c487030436182406d862110621ce409b80f501822c221b6c3ff016a008c2dd870b0b5a006c2ce836d06aa10641f286690c9a14c42818329017203449f48adf03b6337c4f08a9d139e58ec550459d87fe435c86581dd2b0210ae233845d01a2434c867852d23fd077650e8c11184e38e460f40b587fe006c05a8169109e48940c48cef044a4a5c476920702ae56c40f98b93170a2e045c6835321223c04865903d09b2227205ac01b07fe271cb1490d721960144ac0845d23f2433a028ca1d153e30a45c38c2715c2307a00dc0511a86006a02cc321131d006e028870b016a1a24332801b03124a5c4d68efc803702d4028870b0d1208dc46483ff2462503c3d4867703ba006c2ce88f7280e521c326832308562e942f78e5d1e22413449f857900b2359a2ced42b27d2034200dc051016a1c2c344823707fe51d43d48443200246a40078019003618f40678e5911ee0ca45ce4237a43e13fc221800f200107764648999290e193421585ef1e2243940ba83b7150902d602885bb016a0624adc92971daa10ec9038d9903e633cc0ee9081234646e419493d916222ef45028705175902d605a8321016a167402885bb132e08dc8d1459d80a2034484093e886070c0c06280c313f90c0e5b380bf148d02d602885c1243a276421d80b5231e25c48dc8abf065219344af830315aa2bc429bc9e715ca0edc2f78332816b27642d68051240603448c692c127d214b4a1281db12be02d40f98a91151e2a545438619151102d62d2868280a3014440e80b486eb52d406840b580a2360402880b506ea0c848d14375816a0dd429b921f119223dca03867b198d14de1ba80b507fe01448dc83292aca435447b831f24662bbc57685b3150d0dd605a83ff087646e46c68051064223da05ac0b50a6e2f0446495471df2267c1ba453788760ffc05a920306ea01444c690812aca58a403388fb0be247e417cc45b220502d602882f90152) (ReplayFast.packedGroup 6 0x1f9c0fd847501420f4216ac61f165627d4333870b117a0f8498586f51652092c59b85ed0df60b5456d8831084603c426784fb1661256e599895b164e2cac59486091b6e27d2077c60901dd256e1ff89f516562b841bb8b088c3f2ccc30f8b2b0dca181c4ad86ff191e2ca46d68b2d07fa14a459b8b310bda03c49c74dad8c3e1b941128c8f0dde37446d6852b02b648b4a39940927e1374630f8b2912b61bfc59589f50dde2cdc6d685ed2696108c56d4dad92b61364597461f94ce187c6d68b2c9b6f036c10b8db68c3f2ccc4ad8a671656181c59489f5042e036c30f8b372a022c9c6dbc35f2172368683687b70e721f9ca3780f48c3f299c5958b2912b62ccc37f86070bda187c418883301e21ee459890b91b4136b626f895b966a2ccc4ad8b350dca1bbc6d68b33166a1bbc5338f5f13ea2cac06d864d166e2ca410b834d0c0e1bec2f6861f20da20c45938739070a24545844da1a90a2c9a4adcda11656299c2e38b0913ea020410b85ad0c0e036c8e087310e721f7c41884730c3a110421d80d1165211744ad4da18b8e16b44fa8b2b0882006c1a683871c722c9a6ced4f516112e36023801a964b0e9c35c83c31649266e4cd8f8e97030f841f2883c8e5f00ec3979328857f3d047a782bf1e7d26d607389b4838754c40e146eb8dca1baa455c1130aa1226629484851156151437494b68a1b00e412044f78066512a182c315060907fe19c81ff02e609342ed843d11324d8406881430a1a13da44cc1ff041a1bc42ed843509aa10f40b9824d1702487c3a892491c62353c6f08b8d0b2e22642bc84dd04d52e060ff85db02e60934286c31b170113deb208e1283ff07fc19cc43b0bb507fe00b843d0bb5005e2c3831b0046176c21a86012ace13dc3ee8df50caa193438386c70d7a2a2c2ec84210a8a003c00981fd03fe0804286801720fa0ce4268829524920e42487c90f1e1d36368628eff04f240ea5afc0db0661122e2458b5e9a973fcc13c8ed296f73d4c75e82791f09070610980c1038127165bd85f31a950db64e2836c921f05bc7f943398dea0ce44874d81903e174a6b3c2ef21e1354eb15947e9a9717c467a4d43915258cc45493ae9a7f4eec68e85ef1a3134e65998521186d343640f8fcc99e7538c60c4c1d980a30724c0c98102de1a8a677c59704ad03ae75f80eb1e411b5e0aa905a86871b5c33e40978686025c97c463f8afa18fc6ea4a3fa7ea045cadd4981947e26022d0c5a10535329e6758ca706a634e2676cc951a0e0d4c6674075846a01d40154ce9859a3baa671c5f11f8d0bfe8db82fe8b571b9c9b142979fce40fc86c88d5217d062e0c585ab052d332e9ea90d68a0314040594995932a51222fec6e90dc217f25bec43b053527564ea83b7076a2df217fc2ff0ae1331e878881f209932d608380b30fdd30ae6158b291822032c6124925842e2492658cf2108ce3c722e9cf350ba63cba657c46708ba407a4c0cf351e5e256e2328ec48bb7256c2ed828b06fe0c5c18e8d3f1a9619146a586c30d8e161c01192b31bea34f4af0898089a71d5c820857921dd1226010848909a530e6825881f21dd25de4bb8e1c8bb7180418e83170636256c32286c70d7a1b0c2c380231872176c2ec92b3130303444c04c39987215c44e182948c3318647bd4ca5994a43b2654cccb1e09329640f904892b7350c4ad4b8f911e36da5c1c17f008d256e3008a8b0c020cec364895b15af4b04068498181461c546d28b2892b70e2c1f287dd1bea008c363831d12b6578438a81e90ce636944c04ac1970e2dfc5c18b8929922e3a537c9dd14dd251e5608ad68723251c1c84ca185360a4c047826593860992648c4991fad322e21d843d05352fee149844105212d8e347868d1975265e10b8ad492d31644734832691ff09dc81f45ab8b56110a410c16f1e05143e4d2942d0a1d16e62bc88210b7103a6a8580e9028923d65fd88fe90d31bec43444638936118a2ced1b90b390576011815c8cdf19bc5b1475192d2265a11cc36711e9043611c810c85b70f9416d466b84261d420e8c6ef0cd507360e681d092a750844a949018936240219ec239067921fe252887e90f7129443d470d84261c32644c3dd1921100620284008d6b086435a4c398b02300e2df857097f70d7c6444b5387522d4a5efc2e71252081c92a4bd9844222524a7d641129d223e44790349443030451044cd899a083a5e9ce0301a21dfc180494fa456110c9f8894e86e30dc4acd4bc190ea46d25bcc09116bb023401548fb8dc623ea0f9c8c91e5607ca5a5d05f077a44d21a2cb4b16f20d4c5ae401f868a007c1a144338866110a0c5cd0d03152e8e21e84b503112e0621e8b80928f251c5ef84db1525251e26c894696c710bc2674b61842603049024b5faa0a2d62245cb6116be2d8a0fcc70307ea0f4c3d981f909152e1645c87b6970310ec14a4b618a3614946784b5f8a322d7a5abc22503092d5611293f092af10d499e42e18d420b841038956969b16549d1490b86fe242a4fec9fd2a292d1e7aa940b1ec12c36877918120952c2e7e683bf1fd102f605e89b895bf12aca164acba01205bc794418d831a3c124f5c4d913d52afe3dc84ec937f04fc4df4a8b8d8e49ba536cb1d01822842520c6e32459124e9358492860b0c14afa4a059fee502c80949fda372469a4ecc035007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15545e0825c8fbb04dc4df41f384ce07ca3c6c9d10f19033600e80cc8eff1c2c34487a912a91b7e11294ec8c530f7437c865f0dbd11ce06d8193088e07043a687df100611cc36c88108b0318a4050949114010f2e2e28c02867b0844109821513c90b863648b352a7a160469e82670b5a17a4ae0833d236e25a43bf828305c220cc1e5477fab822cdc707433d966a1b0c36395c10b0253a469e8df50fba16b42f4831106260f7c0688bd30efe4da419e83cb166a160469e953d10660c445fd48338d8e099c8db896910662cde960888e9067383c86c90e1064a129c7f343cb999e34146108c59148e20cc10d83ca966b07fc599c44100352cc61338046965f2cbc38186fd1a352cbe66a86fb19b12cb68f684f90ace041c248935102252cae2c38d3c965309ec33d8175249d2c9e13c8061006613dc120932d0ec61374ae3491d8086520a038c0d11ef101b61268173288201b4038891c8b4b169406083ab14310f7e0f483de964b07a40504b238096033a17cc46705f1273e1d889ce84ff09fc92148fb89121ba437785e711f501964e88064851f0a3c0234b2184ce15bc5c1855896130c8c09b817307c60f941f08e171c3a0cac5cc8b9a95830c7470c49d18dce080c71d8544918741247c182cb221502c694c80b103c122b61c0825290a312942508ff085cb087401183f9277a2de4915419d843a008c0f281e92456029c0ce804316b9094e279821d030e08144e8940f246247d4129870b1159094e4e884f307065614461821d23ea51d4a078023030e0624048885104a610f40aa815b05ca4cc436580b50a6a285c533c36d29c2331a172d0812b71094e1c1821d030e055c105820503ca094c28880b501524d64172918d2b0a14b456049d188822742510c04f2905230e5108137043a008c34381892766010ca2388c32759288610e8137070248c49d681892c224eca431c02310c6222a266c4cd0de927d647790c892b706941d041a7834e12421ecc3dd07b22fda088c20f0746044437a4943834a491a208d1b319190f6e1ed85170d2614ec20849298e060f641a9865f27f613b234fc20b0d3e242402192e4873f0e7c267407b801201ec8ef4925850a011a490c1b7014121fe07e887e9227128c0dd8126917f1abca0b84dd1ae508e611c8e8c8b6f15e413c85b71ced22f62bc827900c213da452c4f90f2506be0b781ae913f244c6074825894a0f5c8e281268573027c15c8825265121d636286bf0c9a166c2e44565840e06742b2483399720ea466747b9ac6e341467c8d07148e2b845df4695a05232bc80a84612021193e50e8c1f17f22a7c5f6853f0c9d198e29f860916bd193e0a489248a1b0a4c0234039807250ec28645f984ce011c46445d1a83e20942fc458ba3fe02cc0f143fb944230821efc0a30e2a028219fc6090c16319a088c33f022104fe09f8056870f0a6c00d4309861212946484309a0ee126c7e942e99ebe193c33142e18b160b84a74892885c3162c17483090792229417042e98b16008c18882e927e6191443a8bde8707234400d4167ab6e059a0c5c0d9113d028659980a114ce27d41c18b2704362ca4112818b070e17b459b88e316622cac8e0844707a71cc43ef92bc870f0e0c5938703070e4f34595438793ea0e0c593821b031620c439c91c116550e0e1c1860916550e0e0508a6729320e0c0508a67070e16cc584809507a50e1e37f80a114ce1c3c5948225031627d4310883110561ce43f3882701e6323c5958511257a111c2328b3111c62cdc2e88b2507f50e0e3288b35070e0e0c59380a114ce1a543dc83df21a91ee63288b351666028453385b31b391a560508a67070e04f430fc44103110f7e1ae8d9c870f0f7c1c38b3487bf028453389f507062c9c10d8b33069a54ec3da882d07fa2cdc59485ed12860df4584438781420e0453343838142299ca4c838301424bec53343838142299c1c183fd166d0e0e5848b33165217b44a1948510622cc40788b2a8317028453380790316187c0c483fd166e0f7c1c38383290a2cd45848b3116522cccb0f8b2a87bf0284533807903164dac1ef8b350316028453383fd166e2c9c37e89f5043601e430f8189069a2c241fa87b5105a2ca459985ed1285187e0c580a1027a299a1efc651031701e41ef80a114ce2cb411285d1109e006c85d8b2f09b22cd42e389210fb2062a2e8cb37069a2ccc37d80a114ce27d45948b2b0bda4f3441987b909da0de459343df966601e40508a6713ea1c1c1ef8b09191e14ac00d8b2916562cc41a680db0c12111c23987e90fbe1ee441484ed191a2c9c1c38b3487bf01e41e9cb2d0142299c1ef8389166a13641e98b2e893b111c95e43df8142299c0c480a114ce213c59783df093a171c59a449d89b22cb21efc32505350f4e05094d914cd0f4621184ce85ab0d6c1fa40a181422cbc26e80a1165e2cd432884db1659092e33485068143187c45e895b166a1c2c3338b3313ea2cac06d80a107ce1bd41258b370df60b5411393d716522c242f6864312290b5659988bd12b62cd430f870b0cce02841f386f504962cdc37d89f51656036c10b8169164e0f4c58494230d2a03bc59440a19666256c59a89f51656182406d853f042e199c45f8b2107be0b54593870307a62c24283834d06e612749d086971c7241b459187b700f601fc2ba85d10292) (ReplayFast.packedGroup 6 0x4d1484f42e787520d64816803d04ce09bc0239585170605a448981290246387c25289bd2856425216fc3e304de0b7c1c9843d05cd0e4e1ac826704de011cac281810dca151216fc00706b25614183826704de011c01183e505be175c1c989bb06b2099c13780470752365c25284d302d210e408b83e0872713d413742e785ce0d641c9957287cb09bc173835907c655cc21e839386b2099c13780470752365c25284d302d249a443c80fb036e0e4c02189b087c70d6418b958487c3557c47e9268875309bc13383592b0a2e0c51c8ff2871f3dec0db90d886b3099c468826e867b001c484431f81fa06dc0914319843a2252187c43d04df492418c830f04f609bc84e4319a4923bd47878271061f0c6cab84303807a152a16ed44523924a5216bc2831e550b4e5758aed14e2279c5628af085832c6c15cc0bf17210ace18183fb014109ae6678ceb0bda339a121c51b0fc101de2208076841b4cf4a5e89111311082614192028407080c1ac8ac306a62b62101c73b15f9060e2be8579221905ce47a894715ed04062be826a813b0cf44fb8a6e800f027470c831b02e63784003826d030638c2003c09d1c320c5c0038de10566080c7188579020236cc04e8e19060e385c07e8e1d041a137c8e38c5503760822106ce1d000e37840808db3013a38641838e17007a080c71882430ed61d0c2bc80fd23be244c47982099c5e50ac6c24203820236cc04e8e19000e08341f1820304120f8418b8e1d247210fc6a7818502de077432a82b926c250ac2d542b98ea2361408080070406082491c89be856704046d9809d1c32001c101820905661a1c18b8e1d247210fc6a7820d07c6080c1f088e102de29e2159c10110cd060e003843f0add0406560809d813a38c41a6800702e60f8c1f283e102020acc2ac8183087e353c67b817515022a14326832b1532385c1868e1c83070acc04e8e31069a001c0b9824d03050ace04e8e310202001c1a68173049a0f9421f83110b4e353c67b8e1702ea0cac2b18a8082030274718834d000e05cc1f183e507c2040421f83111a9e33dc70b817506562af455d832128d20ea470e4183887e0a42080c34d000e05cc126843f052233dc5c0409d869a001c0b9824d041a0f8c101820907c216b4138809d1c2e0c4c188830d0526387491c82dd0c9a061c5c0409d8b5a0d34a07809d02e60bac13885ad069a0934192829316122e0204ec173065636cc2d6834d041a1b9c10183e50de21a240c3867b02e22b1a003c17307c6080c10483e507c2040470c809d0c6a36140038e1713a250941958e09064238741c78c7f17ea25e41da83b7168a321436381e4813b060c19281011c32060c1888e17013a388c2bb8db3056303f443d41839c4600ec05c809d02e6040470c82711bc21d4473987650e2e361a080ce23013a0c6c0808d8502e6378413681ff112638d2080c0b91735027618f8e1d013a05cc12683e30de60ac47e78e31056618d40b9820d07c6080c1f28e091b0a385c4e8838f020236cc18d8d8f1c32060c6a7832b02da2aea159ce2308be47ac71542b187c60f9c15880b913a2506c31a810112f205cc1f183e5063638245e08e16856302745588e22813b027418f8e2302e60f8c101820907ca0f9c70e8e091b6238ac98b942505660ac471a8d850b96159c010857b059a0c0470b82b90656386459a82cd07c60f8418c8b211bc200e431f83b918090ae616683e307ca0f845fa8bf707560eb415c409d863e1b3404e830f1c6238746d9831b1c3208341018d8f1a9e060c0b68aaf07d6186c54f817305a638741f182c105ae2b3230dc3e307ce2a5c1d48aac861f027414e831f04060824080897717a5027614e831f1c460f844e8830f164225dc6f08d850c3602743b5872d265206c44f2430f863e0c3c4e8817307c60f9470e8d851c2e0c6c1608bc1871e38641958bf48d9b1b3419286cd13a22c847118bc11bc11b362f4829d063e080c10486cd020246345e9c0b9166b07844dfc0a111e726fc6d946cd86360c7c70c86cd0622385a366ce1d02e60f8c1f2838f0656320218fc31f1c622cd44798e2301721b345584b35863e23cc05c8db31c460c846f08751166a0efa479c32102010c7e71889d11b0a2f4c71a831f0d9b388c234845f1c5e38ac36688f2863f2744711831f1bc22c843a8918097a7388c18f8de1164227445e0c8931b09001e0038b9b93a204024ebc70313ad2e66252926896bf32c478a4b5da23206dc7c5466d8cda06ec0dc8fa28cdb19b48b3421f843e078259bc2151c152cd62528e2293cb0f8c4478e1c937f06dc70e49b5809a4ada4b4c89f019d2556145804690673f9c1618fdc9023267c6a14787a95a1e1a340d3130bde1bec90944a99d7233a477843438da20d0a22cc43521f1108622c84a90842004400986808e7f17a439f823b1022501c880845d08ca20447d7873f0afa20cc3ec8f4c928715f41224833847610f421a8ecd1f7205bc0308b7b09ed2046880845d21de50ac880846122111cfe408910108c211748bb9087086a45fc21e8f3b0b2220cc813873f095e461a39fc591092a1cfa419c46108ba1f648bb4811a2021174877910108ca50ac408473f81fe00c40b784bf0e7e04a2408cf63096616422b0c01d12850b5610c82d48913004c244438386360e0a2aac413136908d61318561046a)) (q (ReplayFast.packedGroup 6 0x126433b867b1b3e369c6af8633021e045c2c1934b0ade12b46ec863f015a0742484c8d11af200d415387d30e5235cc1928d7d04ea23b618e8d8a890718b4082848291a323b44688d9091fb15dc20d48f58aee5774ae548ed91da12542578d9f01fe572c3fa8745087a35040188d6e91e710e46a048ed91a2364421e843b0b2210d46a091911b4e35f46ca8279286a05bc7408d7291a312944688d9111da350421c8d950882369c3f7c7ef254d23b64688d910a7a053c6ca816f09c61ff43e1884511bb10dc6d348d1887a10d46a08d95029f14f40b7814f054d204605580a9102122ae2208d5c913f35146ed8dcb054e11740014897806a00fc6a248058a7e14f427187f90ffa1c4c3e1880490eb0194aa848678882369a431c53f0a7a28d242ac4351c4921066f98dfb084237da41dc2cb1ced121629f853b0a7a33ec67e848519f12096a1a82a7103b3aa42208d68902338342288e78900b476c21347efa3b250d2153c53f0a7a0a9a224c45d08911f8602680d28fbb14fc66647878f0e20fa3e0c44104dd1cee75c8eed08d63bc2379c43b10390fe6830846b20d10cf61ee8cad1976330465b8cbf197a0fbc29d868d0c12422218ccc99190e28dc64982e589da53dc23a41578436567209cc137043a04e4b048318827322b410e88b705ca4b04300815702aa056c19e8139031242ec4d28a170122098cb238a670cfe561219ec15b02ae081445692c1043a0df418b817b033a48e429a89a523e610ca18cc21d2bfe0234048833d06310b9618d90bb07050a7e1fc819f05c9061e0ad947323f504e6011821d0a6a07ac09c88dd053e1b840c4818702ae055444b92dd10a91b9e21b8439129d03c6373873b01e216b46368a2b0f8231445f78a8d111103c63e08c5118da1c0c37980f115660d446258a2b042e1b9c4a28c7117de0edc44485ef0f62296ca9c47c18de61d461a683fe8de71bcc62886e7044e1d442ad8c708ea31bcc628875118c51d5e1e188728ea328ac06d822701e22acc3738c5918da1bec2f693cd10624f5c39c8915172d03c65f78c6d0dce28ac385822518b2318c06d86090ea231c49c29313167620c4a9580f118d51d463048a2b01b617c496088e3167631ac94186d104851cee3268c7084bf097c13746f5a32e110a378c13721751b9e63786e718a21bd41af835d06a62acc3788b968deb1b9c62886f398da28ac62c83fb18c51bc6a0a8c4a8dcf31b4a798ab3145631bc1ff8c6315c20ddc5cb426d8b5a09b2366c64d1a6d1a6e1f48c09076a2d4a2fbc5590d3617da214c6fb25d10216214806101091ab6380883b166d170640785c113c51a7e15f82c505963f2a10ac0a1042a084c50d46258dda00cc312468997922f5c5d8963b141119d633a8558800f001c44f4685800e2cb232ec007167104460038110899b001c266463f800e218a057c007015d18de00395108c6b001c43a439f800e0e7a30dc0071155168600385a08c27001c65a40e9800e03a22fec0070fb90d5600383548bf3001c2fe41d5800e0752281c0070a0517de00386848aaf001c2ab45db800e24f2069c00701a5175e003894c8bab001c49f406f800e01ba2b5c0070ad5168e00385a28b57001c2ea45a7800e544a2cdc0072b5d15be00387ee8ac7001c2cd4113800e044a2acc0070de9083e003820e8a174e6c242850a8a97001c0e5813303a601ba269c1a10ab9127e00386130c6d10fe7e68feb1fe63b4c0c18b26883f1c548c780a087cf25ec1f343fb8436182406d8da109d90fae6e4839503ce0f9e05089d318390f968728f7908d643621f1c5f916f223221d4cad501022eb21c9d52519a50d66109821514790c3e32286530ae10b9e20f805685bf13745384235aa0e335a0e7c37f1e2d01b64b887151649005e16f91010e7e443400b90ef2b16116c003910904de01b413380d103ae073c2ed88c90bf2584434f88ed0469005e16f873f221a10f44648007087a005a16fc2df21de0b9c886843d1e1e0c3c1ac899908da28847c24359886a43e42109105024a50ac7c2430f85be43bc3ec8ff285cf001c16f90ef087a0b9a16fc2df04c24432173c01711910b7e3ab826708d6119c7c291090156201422a8ff309f2441416f89911e1d0b7e0558047273a05a40d8849e84df001c133826f06b2561413682df221a0c3c21e8d9708d6119c4d88e1f113e1ab4173430f81f609b416f83592096551c1d4830f1b2e12941df42e786b2099c1378047075209b482580fb02d255ccaa68825036206dc9ce89b084db03ec1d4835904ce09bc023958502d20b9c4d88393061e365c26981ff006e106c3e088230f861ff413691a31cda11ac2fb83e18b66139a1c9c3a906b209bc252843d1b2d0b9e003826f0086099c1ac89692b0909b6846826d20610b7e1ac81ff2b0903ee1d480fb007a0b9a07dc00705be0d641f1957304ce09bc02395850cba0ea40c08b8320960e4c9a280fb136220440db8841014103ee137804306b20ea41338047004605a4046802b01f60c3c5cc8d968727099c2ba895320990b9e00382e705be0d641f1957304ce09bcac2865d04da0f841c9895303050f86164934522190e4e13782450ed61f1421e83a906b2365c252862685cf001c16f835907c655cc133826f2b0a19741d4902d213a00f42bc8393048a1dac3a182e701fa0c1c84743938592) (ReplayFast.packedGroup 6 0x11ac2428e8e83a3079c0dc853f0a7a09840e88cf90a0a33ea0fbc2752831079e0d581dd001906e60d5800d03ee06e40eec4a50942374a0dcc0ad03ee079c0dc95cf0f921ef4395800c837307dc0f381ab001a02b429d8e9f1b9607740dc8527101a39220fbc1f70a5206ac006847908be12946da445f815a003422f853f19f111e60fb8529001a02b429f81dd08f23a8c2358cf888f307dc295860083ef02b4006846908be11ac05a8ea283bb06ac00684a51b95073638f8482835702b429f853b03ba04e40e68a5503562dd20e6c1dd027208940e6811d0db614fc0fb81f10daa11e427288e316ca33e468094c507660e9c65b83132be911e625b84b1119a1b7a0eec1cd03ba12dc0f3853f0a7a11e40428cfa88f307340ee84b703ce11a629f853b19f9079e00680ad08be11a474f41dd839a0034056853f0a76139467e8a4503ce4b340ee930b16ca223c1918325017e11e20f3c53f19f214ec67e8ae50db607dc191852b0a5a34040f38b6489cb0034056845f08d611a475180b51d3d11e6aae8de683cf0c7435a921d0fb9077623c92dc839b13f427d8313023a0c74191832503ba0e540f395f509ca0734ac3950b086e3c5c22bcdfd08ad073627d8323064a07740f381cc89cb1b6c29f81f703e21b5429e8d1f16e6349c2728cc283bb14fc29d8793126a30ba0e6c1cd09f60744287831d0646487427e83130a7e0e54afa85d5239a07745798cdb1372327c1a88e4e83bb0c4c19195f509f60e540e681d10a1e0c7490e811d0db614fc0fb81f10daa07742ed8b5b19c22e9ca6241dd8db614fc0fb81f10daa29cc57c81dd2989176e19181cd09f607441ca853f1a02073427d81d10db614fc0fb86b516c9175636d853f03ee14f468f8b7319ba2bd435a8d268a1f14fc29e93f519f5142e2508e6289fb073427d81d109fa141629f853b19fa021644c86e30109009601284ce89fb14fc29e8cfa89f713ec2ec86552a3513ee2ec84fd0b0e13ec319925728120c8c282801d29d2176a27dc1cd09f513f62c386c30bf513ee2ec858712fe180a115c7790fe9073608e8313096e35dc11581cd237214fc733960b2b7618bc6ec8323064a24d46168c3309be2a82115c1cd01da14042a185410456041c1cb84cc845714048dc80ed074a003405686db0a7e07dc0f886d50a5a14ac3008437045611ac67c8b65196e3404272c3b3298908ae056800d00763ab47268eb50906126493c88fc839b02b429f853b0a7a349429681cc83a30034056846b08d23ac2042c6e10a15003605681d1001a0214115853f0a764b043008e87080a34a467e85ed1a5508ae6e1853f0a7613945b28cfd037206dc73f8e6b0a5233e4090822b15c9139629f84e503c627ea272c53f018a030450f41e381860282042c0ad010a073629f853d16e633ec0608a52810b14fc29d853d010a00340e881e90a7e14f496082210c0233ec0e681e2880b14b40d1822103c508ae18b88de801b074400641bd873e582c6fe40858a5a3492006c0ad087a10d421d800d092a12bc0428d451ac235a4ae98116810b02140a7811fabae3a3a042c02f0a7614f46e38dd71b9e1ffc2f585491b762ca4041c3071b7d0036006843b086a10f42c89193010635146e38dd71b5e0a9caef87d2810710ec21a80ad0106021408f81bd1d2e39bc0b782790af20b1c27b807b1bf106f615387d30e52018444d82791c65047eb238013001e164421d84351bfe37bc0a78463054e01840b784a31bee1f4c6fd907d114e1ca42a084fb12ae021c13382730baa3772042c591086a163429e80851bde053c23182a702de128c6fb87cf1bf61ff436584e50cee50b2042c435010a1f4c1538e28810b591c009800f087610d439495df1d2e053c231806102de128c754889b11063abc83e88a709f6099c703854112ae1752041c43d1aa10036056843b086a10f40de84b30b22464c04281b7001a35c46a48d611ab250d436587d30eda18048e78d74802b38543e9400d836e592400a8013096614442c695d7001a3a3c737842120fa229c27e86cb0a1e199c18b8f5e801b05bcaeb8405029e0a9c030811f0fa61f3439487d70106030405d95cf001a08ac42041bd887610d421e80ad037a16448c98085037237ec6b68e931d5e09e40b78624810b14fc6a28dc71bae36bc2bc8279010a02fc59341bd892a12bc4338d451ba6373c0de8fe70bd60c346dd45eb8a7e14ec08285eb115710d46e34867837235b4aeb8ea48b27578c27244518fb239d2144c2a7115507463ec8e24822f50d41538d70815b23446bc80ad0fb23642056c8d11af20c946be831d1b16045c0568d95223e23ca08bc4a11b4612646cf80ad1b2a23446bc84510fb61db418e83251b1635f474888dc815b23446bc80ad0f9a1f5c08b84a10932368c0e88d9e822f02b438987bd022d02b605688d11af2218c15394351afe35046d3828924f912b62a395fb0ff102b60568da3094205a429e88e70ffa1f0c08bc6271afa23441928d78815b14ec29e80ad1b4e15dc08b87f90ffa1f243f587c308a2367c24c841b000a11f2228c8d11af2074631984ad1b3611242288dab0b26360a08bc0ad1b4e23446bc81690a7a139433d88ec815b02b421b8d94815b05a44848d41015a1fe4389943510cd02b64688d7902d224246a0817f1b1605f40228423096e008c29e84e309ca))) (q (q (ReplayFast.packedGroup 6 0x106c22a86950f8e1d1409343499d9e3ae41648ec2866305bc27b42f59e7e3f642328fd4857705bc91141f182e2248a093c127025605bc0f842a78066552a14fc1cd16150a268dc832883f73c7c20141f181fa2d7a0f3c99d1d320d220eec11910b9076621d88b283a710ec1c341d1ac8e004c50b41cd9f9a3fd41648fe6839704dc14f4003800618a20dcc003125106ae001934682c3000cb21414f80060cc2097c0032691047e0018812822f000c0fd410f80061c82086c0030e9502b60018818814b000c3b04083810625948204083808200f47f440759fd23fb422e8ff480df1644645406b821a058201dc595212d005615a81f51905003624c90de8007003421b8002801b38cc0418015001a05bc6a8400d802a0034252803f0a7a1fec47e4003800638a2006c0150006003442a8e75009e10f4b238d61095e047a00ac003002a00ec4558dc28077003401d81d301a100ee00a806b001a00ec0118075014a072c037812e814b005401d800d25ea01d600680a50156029c2b783131abe01d4a1588111cfa073471e40758a7e14ec29e85091a4900ee00680b90a7607c403a80ab014e02a405681d903b600ec28483250fb237ac4088e791c1a39ac3ed82bb0efa30949608a2318863104388882e815b003405480ab0096542c08784b906260c941918e7d1cf2383471e8deb0eee39aa03ac06b015a10d4006804b021e39f4189831d1c7a01d4729410f8962545a03ac06b001a012c082862d09061fd43cb82f50656380403a8e04815b01ac00681d9003a152a035c00308a100ee31984b124ae000c00685a70996114200ac003001a0054319803b009612c492b80ad00d6169c08b815b099639bc0ec951680d7003402584b1015a18cc92b8023021e00ac18e814f23f618fc0358a3e829f008c02580ad2aa2545c2a2854b0dc64f3a08bc00d096218cc92b8325000614fc05280ab014e02a418985a70ade132caa88def1c823a4c7088e8b08b61132056c2250442545a01dc015001a02b46a283751bb6045c28884ab0076053a08bc00d06ea376c00a81dd0372374a01dc7d10faa112200ac003002a371c21c803a815b000c21c8dc6807700540018dc7007610dc6eb403b802a351444b8dcf0932045c01d81751b7d00ee42287bd0fd6120c1838dba802b0054056803b02ea000c18e84371cad0056056803b02ea005418e8e6480770054001803b035610e474b41ab888200ea056c0ad0082003408b81ab094238ec75241ab8a7a1fec31341178a7a126408b84e2815b005419280ad1bfd045e29d853d0ff21ff43f587c31c4e11ea056c003064a10dc6f74015802a020e00184391c51005600a803b9ad212641928d490c4e1ef43f584830626355200ac5770a7a00d400a841b0f861ff4271817511b20c9418e8de4802b003429e84950932128475281db2a1a0c9418e81691bee397c376867b0b25000e00180830846110c0018e33015a50d4389881b0b2a06ac01d80151b9e0c946fb81e7022d005605694350f9e1ff40d5801503a236d4006853d064a01946f295510cf637ec25084e083a30c6c18e8dae802b003405694350e26206c3de85950c4e079c0e8801504ce001e0039432802b02b4a1a80410029079e33d8277247d07460d580ad001a142c43a8dbe835702b4001853f0a7a12943f781ab1bfe0c6c732817109c612b440241ab815a12943f780030afe189c40287bd02d205c43898e6510c624947034003800638dc1ba800c80071104001414f801a372c3428dd28007020c01d8003092a06ac73e8d5d0962053c6e141ab892a00ec2bd81ab08ce10543de8713090a20920d5c495007606ac44b841b0f7a1c4c1538d69095635b20d5c4b709623a92001c003015b020c71240038076000c0d58d69015a12840dcc467090906ae001857b0bd200ec00682a70e261ef441a846703563a747528ddf01561d746e741ab854e1c4c3de8061001a377c0d58685113e0c74aa883251cb605a42cf8df28357003474f8dd301562c8a08bc31d1cbd02b60068d691ada1a146b240038a7e14f42bd845d0892000c3e484270f7a523a041c43d0b1a00ec00687d9232e12542578dcf029e35a201dc03b0106125424d80ad0372120c0d540838076020c3f6877b0372045c6e1814f1aba50d42208e82822f020c3f6877b087610f408b41b98fda1dec01d87d9286a0a247414083807614fc29d853d2b96120c23e847b0012153421687cf0ffa14f427081b903a2370c6dd843b1bae19ec04141d189720c4c71e41b9815a06ae18987d91c7902b60068eab1b8500ee29f853b0a7a126401d847d08f600140e8403b8a7e14f43f6871b0ef61f0c21284270a8e476a006c1ab08d2079c056800d007614fc29d853d093206e423e847b03a300242a4890d084d06e6006846903ce06ac24c80ad007614fc29e87ed0e361dec3e18db9084906ae23481e7037207442a1845f035600346e784a5029e1fbc40e4469837207442a1845f0a8206ac0068413015a14fc07685a308721b9c05a84691b9e35a4756816f08d62b92234c1d1016a06ac00680ad0a7e126423c8ddb08d611a42948cf888f3074405a8439001a02b4ae695d708d635d20f3c1b903a2150c22f81ab015a003401d8dc703ce3a3c25288f51d2d117e27c81070c35079e00681ab1b8e12940dc80ad088209846b08e9b2bae) (ReplayFast.packedGroup 6 0x19fc13380d121062604351881f09c6563440087451d290abe22186491d32420c351804704ce325c40f82af2b1a504c0b88f3d06ee0c5c1f3899484b741dc839905110e240ba117c4ab0a8a1bdcad1930b096212bc23b813f02b64cf432a8085016a096c1d3831706420c64477822f01a223dc615422fa67a12ac98595a3027e056c05a80850caa12bc25885450dee096c1d38317063223bc99880b905f60fbc3db87b10e72209c19e807901e6294450e822f14990cf625584b1095e029c00d431982b60afc0f789e302e61824013858b26621a5405c81712c762b8c90a8adc804f18244f180db013a009a12dc4ab0a8a1bdcad1930b096212bc09f815b040a4cf405a81e5013a096c18c80d11f7e12048dc831b07bd0c660f789e302e6036c3048027804e203a12dc4b1095604fc10281e5013e034438a413f89a2135425588e481970b74257847700461514370930b0ca2027c32a80850872132c218843716aa0dd413380cb111e034425e84951d9622d401a84170f861ff4271816f02ea3f9418d830705ce256a065c09f1fce04fc3368ecb233a05bc065413f8fc2383a053c0230a8a1b8c24486510c8e4dac06f831929de04fc2188321110a096c05381e4863302142c585450dca1b8437186f72616008c32a80b50b5a10dc1e5933d09aa179c47793312bca0a7405c83a705f60fbc3d787b50f4220b418c92e71a2e344c52b8c2486330cf4640413f81be02142c582dd0046151437184890dca1b8437b930b0ca2191c32b936b0caa02d4a778423099610c421785710bce0a7431b802b027e02e42c482fb05360d3418b836707de079418c87af031e0cf43d092e707321a3c68b4375803a524c32886470cae195404280b5092a0dd40d8853503d6162c17080df04b6579437086e5095e49ec2b885c90bce24c42c490d9053e1924410887886eb2d543289493013e034400d838b292e1c52169c2d3153d0bee66a8a3d19b23334608899710d10b8629a82dd804a10d425d42a195aa2bc41508aea81972b5457880cb15d50afe24091ff098d02162948084857b52a45f842618e021bf469d42018d3e0afc7ec82bd1fc107f634d86a883a7074c264860083a707fc21e81d2816f158c2d18442816b07fca5a8601016e02d436486c71516034427982dd04c2369428682e1013d02de2c380b50c021c1c36486c70d7a2a2c0688545165653a40fe820105ba098405b91b524da01a421e804719421dfc0518da5192e0bec4e040e181c2138219cc095244902d619c80b485c30c9438a40b5816a18048f583750876369432a82e085bb161c69e86010e0e53a42ff85ab016a151410091b500360a641c382dd0886132632a859085bb4a5426482dc89e710f421d875a89db245ca1344e58f3e1e3c6e09398895b1e546bd4485a1e23fa486090411dc63dea08bc191022e1e9c1cc4483952a4f7c548447d81b203dc9519332807315f4165803888f7504c3b580090f4511e613c862488d357b4691440b8816584a1b5c04706d6006a22dc52514d64c72127c24f107e1b7419a445184ce3664023837b003506a61f381a929ce15c415793248747159c102820b0c0a197415783a2889f30cc550835f18250e2610d8217153907568d181d523190b7e8bc8a9506be2eea0ecc43d03b106e635f86c50ab1027e16f8b110372027c5b483890cee2db46de84dd09b229c45b383fd13f22dc423e8b591c722d9216fc38905be29c404f8b6909b211a216fc389013e11ea0dcc389013e2da416f8b6d08b60e241af84ad14e1027e04f81b914e2056c23c8379252d06e61c48b65013e2db44fc8ae116220284a69848316e1027e5ac845113ba0e243808a7106be0fd43da882d0f6e1f9c4fc8b6501b612f446788d316da139430493cd25b638e423a81570b9e16bc2d88423282e027c99e87cd0ef62d243eb8553089e06e2241c485090512e62de923088d353d45b3438996de0e245388b6d08d22d6425c835b13f20204272c9f916da1c0c34b8b6489732dbc25c837f162112e65b78b110b8e0e24538870b1e262da426d865116cd11a611384690ab62dc21c4cb6d0712116e5ac847d24962dc21c4cb6508b62da45b6870313f2086c1c48b110c1256ac5a4834f2a7615a434b87b304e651b21c4c389012a141c27985c7252e1f640398442895b0d741a98b11282a2d22242cb6d16ca17bc2568b5908a2121453844ad96ca182437d8469290a2dbc4fc8b6b279a2b6c346882d0846000c99e8b48890b18242f78219076e54e2241c4df16cd11f63878b650c12323c28888db22562d441d3868f0d02028223dc4dd16d111a605086fb0bde11f423d8849105a11a223ec3a710e511ee2f786fb2616144435c875716a111a69e68b6488a32d64234845116b111e6046809508f210e43204479812a1f04588446988b62dba228c469109e11441ae809516211146234884f00f227e42288b6488d327e45b6834d09da1ed44168b65191a0df4588445b9146108c33389f916da08945b28475030e1fa41a68abe88a3086c06d8697238221b4369873116de1f7c9a188a2889b030406d8156889343c43f890e883db07f40f6442d9b1e006a1b7c36f09361294798436f9db2126476e4223844605641b74237803208da213d60b0c6652ca212c4430b1a1bd220ac70102ad100e42884a31fd1049e24a939b0956)) (q (ReplayFast.packedGroup 6 0x44a0f0c43d1e0106d638086ff1831069637e95f91ff906861bf850682e7119c7884163863625c20afd0c90cf6438a0a3c171282504fe0729442825307f4604412791424d9447e4117811a02440d240eb8182078a059c61d23ee0322053c9e915f62b6471c8af2804f34cc0c98c82804b47f411095e923fe0782002c651000a10d405a8439014e03ac0598025096212ac9f88fe70d2a4c2c18b82fd11de3f92012c0eb014e009400284370872472401384b727e23f9ca49831705e23f92013c2dd063a001421a80b323924c2c16e85450dee1b8c9168027062600940da402791de050c01340b3814e00940028435010a02d424a86132b2a02cc1cb91ff020e133410786f70e1e15040b284cb05ba050c191831d024e009c47740eb800a021408e80eb2b2a02cc1cb8107099a083c2a084cb05b903ae0028439086a02d40758117025204fc0b781710bbe07c209fc12901d6045c0028435004a10e406380b5086e192404284bd092a138c40087fd0eda1f0c20d813f09560afc83c81f70ba504fe075811d05c20342094c0eb022e001421a80a7016a0c5c261853501a1045e05c8005087204749f880a72926045c0948317104104a60538005087204749f880b92926337c08bcad515da279cb1d8ae481d7001421c811d27e2029c0128435016a10c421b86490caa021424a82e70652524c075811702520c5c44a8eeb013e05bc1504129823a418446582a110f1045e08e80eb000a10e40538437004a10d405a8495022e04a2075c0050872524c9f888ef23920bf40754129824e0c3409489a1133623641674129877a3c8c27782bb2221049e4ce8b4a822f001421c93f12926009417380a7086a10c432a8085092a0d3418b889506ea027c13382a1103e2b2a053c3a72436029a07dc04113b1031e01f803d28c5029e07d83a7000a10e40118025085e10c432a80a701a2195c3238307063a15c417380c6814f045c07d80050872009421a8655010a02d424a81390a6a0e2c133814301be162c05389cf0d2a41e40b78d80822f03ec1d38025000a10d405a8431086e192421c80230caa02140b28673239212c425593f12616045c0d881e50b16067c0d08891139e16240168695060e05bc09385d2822f472425585450dc24c2c25880fb074e001421c80250862195406883e705ce0c1c066820c81f7001421b8439004a0e1a065c30707420f9a013c1ef004e05ca012c02506360ffa012c321004900ae86e90d908ba4392012c58f000a10bc04280b50056114c01280e08057163c1198005086202d40658931009a23ec01580250b4d032e32a83110b1e08cc002842f086203ec06585350c8e15c41c18247018d032e0028435016a3efc0028325019503ee1888005086a02d425e8495132a437485f90d921ca39543de87eb2816437c25880eb8956032e0f480ca81c320240598455072e41ec10740c787ce06a417f8847034a414a012c325000a132c16e84b305c219446a3815f0636237c190921d085e10c432a80b506360c842c7823301a20e0c44281a9018e46e48c7880f2191001632a8085016a4cf409f8023040a056c1178025099e582c29a84b30dd21bbc32b839f000a0c8418d855d243a03842f391ff231e203c1f390c881c30c6c3c994ff07ce031e4ca89f4800b08bc0118657073e133c37786e9004a12dc2a08535027e056c1058205267a121c4ae8005060e0c34180811107460aac06885d705ce11042864005845e195c01284b7096614d4b05813f267a257432a8085092a0014068815b013e4c64011839f099e1bbc374865b004a1504288866f02c608140a380b5097a031c2f3829d01d60384ac69041007a080409481171f5645d48b8916d214e03ec2be88e88253448488d911d1f1242842be82cb11d1045e04f862d095a502c1ee87f50e8a1e5c09482f7071a08a468e8cff149e252c9bc80db022d08a60c888431a36345c6808a510dfe1a4c3314201840a175ca4482ad05a6325c0c640eb8aaa105c3de87eb01d62d1c1008fd720ae06dc43f906f062e418a100d40b207503ee05f8a4d149e292c5288a45146e1bfc2f7868d0c120f740d540eb903e099c13185c901f5031e04f931900460e7c2e580250a2219bc05a84bd088a46e422a89390132031c07591a3077d03ae2aa8617082d031e81b80e1208200f40638f6d1f123e9c7d582290c5a3e6c48083171f1d031e01e958d036e031c8ad9175224245bc18b862d1202451a063c1b7007a4b4c063854f08322d8c37d816f0d6e212c39c87ad23824b6467e4005845e009425b84b3027e056c04280b5097a125415791b908aa47fc002820101c20ef479f846b1fb103867a28fd3203208ac5024005804a12dc2598005006e039c01f8f5a800b125425e80b50cde582c01284b3096e00140b880e108861924607826701d6207c20d87bd0fd6096ca05905d08d63d5212dd08508d63d82075c267092a40dc06e80eb0fea1db419b9061050a096a075c495281643aa070c00502de110433f851301d6099c07e873b103e0cdc798876b0c5a1fcc070400589c620043fe87450e521f0c00080050c92110433f919305f6099c0434005800a49a474a8e8902510016002841b2b190bee8c9945901d50abe11780230cae0e7c26786ef0dd2009425b84b30a6a582c337813f02b6257432a80b5097a12542f382af0882) (q (ReplayFast.packedGroup 6 0x44aa0d2ca2507fa311c0d28c450df204e40e08cf31832567c3db80a1184e088e29288b88383289409c80a107fa311c0148c3d290a309c620813d04462ffc1ee815306790696512813901420ff462395b90a52310417b868b1b323062014c319154e289409c80a1005230dc1fe8085188e31040d28c1905ee1a2a0d2c029186e0c64553822502b604f45aa91d504463b5c220826f172100a618c8aa7034a4c2c2888a2502720284109822524960de446d912b188e237c60583a70f1204743478029188a213446341a586322a9c0d28c4511460e04ac341a5983206d40e08319154e04e40508c47263a1ec441382ff034a0d341a98336834b0c645538225183206d40e081390142311c98e87b1104e0bfc51282130a4633cc0d28c41035a15bc35b86a70f6620dc0ad83430b5a4a2417e8095172209bc16d894885fb056c5ab8305109d070618c8aa7027202841128a2502b6238c9378c41184e0bdc288819325a2302c17e8b370f6e1d4c39c81c101e6047494f4319866a0c649138319066a1c3c0f594e5186d0c6619a8c1904320c649f58c4506be382c3db87ad0fce4b04623808518821a340f586e318622894613844701b61464278847108ee0f4218ccc19186e539419a92c1188e30dc18c83ad1816517437e82190cce1c2c8988c272a4a2ffc62094b306a2108c1fa87b70fce30c45128447264d0c6619a92c1188e1bf410c83f30f62209c18c84df188a1c2ca928ffd18810c6619a92c10632311a19ac0a104220cd46238347183233cc98e87b70ea60d2461b8a250a46028417b94c286930d2498e87b70f5a1a2c28e8da925b211946134349810a31021a3c3ff066a311c050836506f62ffc62283dd0292137c61b80851882309c512833d8e1a30c219ac64d06690cdea5e8bfe866b539432a8c368667137455343198a3e309a185c37304950c0618e80de85ff0284623852318321bf46798c0b0d1e1ada17ec34d297a2ffc1a9864d18890bde07580bf184d0bce13d827306690b7e58185e315510a869dd82a083e3354c61d85ed1841078e0f181f0841b084c060820c81df03bc96080ef0a225254179851f1426088409c8be72b462eec14e82df05ed0bcea4a80ef05e604e42888bb114124fa41b08bd707f62f22179c51126160bf428c80ef0a2204e49f5829d03462ed454280851765068e9f5813903462f84042948083474fac14e86f90346050c11080df05e60bfc506808514150bfe2f693eb053a1be40d181430442037c17983fb1796086483686d9028657a41d3883885e704e44ef8a8f090610ac5418a91043610141fa868f01721ebc836897d27fa1e84303862314fd068e9f5829d02720bcc03385ed028618040d1835f05fe036c54441a3844204e45da8a85034610142b5893685ff04e41af813514f90bf60778a1302724fac14e939317760b7c5f382f787f62f42077c2f705fa144417f8b1f0a3203bc58c42ff85ee0bf42928a1301821944288829d14264c2c5dd84ed0e020c0497942f785fa18ec58a852517b503be98589f301de299432884e905fe0bda077cb0f043656e41128b1b027a22dc43e80ef16250c0606d8bd085ff137414e42fd85fa146c290851105fe19545ea42ffa61602d41ca83a70caa2824060868885fb1934288829d24de29949858b1b161e27cc58982fb86be0fea17bcb17010a2c62178d49d25b10b9e292949f07724d5a170d62906950b762b389850a050b66166892085af03f419584e485ab04e406841f986b607e201cc4650071077625581dc85a704dc4564261858e13aa0cfc205033d00de2aa8036846f1c0c13041d1895e0742007c00f046d0a9e02082a6859f0c6c21642c58b0a0b5a15fc70305a903a60d885a480fb112c074407b80fa01ea0b3c1670ab10abe16285d083f308640fc42ad8a3611ca0cfc19f0ac9025e0ac8096855703ac51380c513fd0a8669f8c28853b2f145c98be5053a2fa450880c305562c7409c8a93042e0a82155c29d14222f945c980c317d2084c150c869179d0a7614e822711c62f145f28a1125822e4c2f88b1d17c62f3c121c60901b6090c3688b60853b2f145dc829d17d20a845088bb9053a2f945f485ed06662f3a150c3b717250a769608b1d17720a741da8b92853b2ee49608be5142229b4b1d8bce84b7045c912424784b6027c1238af115da279c572860901b64e1454f425b84b6092414e834d2aca2e7459987a8853b0a74150825b15aa2bb416c89e6853b0a7457642a1848e2bc457685ef153d0a763048ae484b72b941238a9f15da2bc437d85ef279a20ac413870f03d62b9c28a880715d50926124881715a90926576824715e214dc54f4247953e1c2456a8aed2582027ca0887b5105a1c0c57289e70c12036c98982b515e24b0404f423381021a5a100c43b00ab10f4100823300aa1f64b248321045d08ce3ec8246840310d421e84250fb210f4a15930b031208cc66f8aef048e0c840af8a9f0caa0802119c43d08761f640c486390465091e0c482338536232466f8a86845f1c540f4809e845730a461184d9184108a61a484a905960b1c796420d8bda10a2105c4ab20f9080600d82490c960ec4a2e83a704660c44269919b097207ac32c41278aee049a0fed33d1351039e374830b068d02be05789ca806f039c7ad80371fa507de21e85dc83e3127c24841e3a97e) (ReplayFast.packedGroup 6 0xee498e87b70ea6090c10e85f5038e07d408e92df00f21fda121c1f104a62dda0abc02702ae492c6738d35002a003c1ae870103e22ddc52c8187089a34820abc015001e2bec0df8ce7079e005400781bf2436339a013ca5903e22ddc10980272b721444690818701b6030407a87330e6e1d3c3da86cd14b207c45bb82132ca24c7466288db19cd009e00a800f15f606fca7c8ce6802b07c45bb8029004e0dfc00a8afb02ae339c125864d125e34dc37e81ad02de0cb40c34157a9ba009a00ac02703e22ddc52c8029017e56e4288801519ce236c1218cc50322089a00ac0272b72144401481f116ee296400a86fd0d99009e0ab8afb03e22ddc0148027077634d452c80bf2946339c1af81ad04ae116c0c341ad94b2339c44487b70e7207c45bb821310a607d40d6425782ae05bc57d415782ae4bec6734157804e07c45bb815704a714940c34157804e296401488890f6e07c45bb83bb017e47c2013cd35005234dc0ab924b19ce1c04013926e82af34dca69815719cd009e0f88b7714b214442958026835b06b40c341f183e204e457d41f1a9e2339c9608d370442296410b8187005207c41db8d532b464ec42968d3283e353c4673816902af34d457d835f14b234d469080db0e0207c40ab42438776492c69b422794b219ac06d8d20837f06fc5bb8a5901020d6c10d92c11a6e1bf41fa87b70e72087407941bf830e296406081be843b29640f8c0290186061a0dfc35b14b2086c0df87370f6a0fb41da8c36837f296404080f2835b030417341a38182061e0df8c21030e068ca699577199e341452382b32c7633e20d1c1a3199e089c38794d5030d068e0df809f1a0a07c40d181ad15a106fe6828c21030e06fc66781c92582086468481f1076e06b4a9c41bf902e061a0d1c1a30ea2333a0d1ca471a0a0fa41a68c21030e06fc04f81a3048e0d441af8c950496341a0d1c34d030e02540778137043a068a0dfc70304360d340c39597282202fc15a83b50f6e07d43a981bf023a05b485d824683470dc46764187977e061c0d182531b32333c52395ab192a0d3c12142538346061c5df824729f2333c523835b048715b468241a3977e068c1238081148d068e0c38bbf1b32291c667821b2b56341467c8c950c120d3ca9d85690f6609cc136879b23524f8c4518d02830f356c6828bbf030e091c0d18243199d068e3dc81878346061c9088cce83471c3c0d1424390be06b63048cf88347333c0c3c243148e34146ad8e3919f104d603391f9078904be428840321d9044e19582570f220d8a06bc1b3025d01c62be816f08f65522033c4c505f21122007c00f1522019c5eb82f700e2003c1b5407180e2003c06b834d243a521a06bc113053a00a403880d70d56003c5488135285e011c78190c902de0c747f3413580e221ca089c00f1522019c26f8bd680e3044c1e680711635044e01483a701ae1aac507800f1522085c0338bd7176e22243db875302262c6c1e382fc8227148c05f94c281af2f9c326800f1522019c17b8bd6801f003c09c8b1a801f019c5eb800f17ba035c26c829c81af01c45db8a0f179a2f0c06d864d17ce04d45c8400f844a003c3338381030d003e038822502b6019c011829d01ae0d345d088df267a534433994a52392003c09d88eb0225035e06b8a0f00e22edc0d18be700ce2f5c29183b9293e1edc3a982b9038d035e507821300e22edc0d18be700ce2f5c291825317c20ee437e822502b6047446f8185069a01e45a7868f175206b42b780d727ce2e42129c3b90dfa1a341978b4f023a0d3446f41a3844a019c5eb8a0f11c62f0c5f080c1179a036c15684a508dd03be09b825280cf0bc45078bc305b62a4410b82c126162edc0778b1b25824fac5f3806703461d045c840ef8caa03ba160c5350a660b0216dc13907fa0b0658d80ef80e22edc50782130c020db416d910a80e306c45078029058201c414e82ff2a022f9c37c8bc301a218041b680ef11823f1c2948be085ff01c414e8bd705fe0e9c8958fde85ff2f5c038829d0362283c160821305fe2f9c37c8523118a2ea418288db15210c1603882f685ff2f0c07781b1141e0b0411388e317c2064c33580db179901c6113855b03622f9c01483bb00e2283c16082272b4642048eb836d1f0d01c650782c100e10b6e299852917862f9c5f083b905b61a2c23293b085fb2ea43478be7178603bc1b6931485ef137c14e42f181de2f0a16dc2f12639090e5df835d1a0d080e3df948d040624ec437834d04860924378834484931c0c10d80bf28220ed4acb82b50f6e01e40fa87532a5206fa121c249040604e41a282250f7e24ec4718ced19b633942f882428493080c09c8ca7068a080c49d886f069a1efc05f90bb291a09242928cec8493047448d81c70ea6212c9df41c9827209220d3c5c307ae4fe480b41a5a4c2006a006c00d21b1025e04b94048227083c08981a68053069455381c9186e00a461e81a5154e194489241c18142070462282db27d630da16dc1a5154e072601481c8838300a461e8333034b069409c80a0834b06940d88c271a72289416d82fd0382289461381a5036234e416d82fd05ee30c406d866b0322236c60542fd988e06c460c8cf3170a4c7216dc1b1144a0bdc6138213034a30dc0148c3d05b6310461880db088e03d4955885685b7089447141c1874e))))) (q (q (q (ReplayFast.packedGroup 6 0x3aac0b387d90242101404f41978272027c1ac8a3d19aa241c6664195832a065c6568cd30d4e14ba0a6c14d092d0bce05f8c1085e319440c342e985d22eb41be8095109e0b9c66842e9947a241c03c82e7044a556c66842e78c9a136466b4233947a33545d6816915c208cc66b864d165d08ce1238233147a03a4ad38cd4846720545268233001d0b86328956485bb286c1bc89e105ba137c51342dd870a114450042db894a0e3a160c01d0c3d09c600e87e2843b09c410e41d584260752129c13704a503862ec80e083d307a420f42b9874e0faa0d4c3a703510ad6288840281d30ea451e40c5818a03a2155c5830c690a9e155809f185202fc52741f1a17602540f84243a1c20c84652419f9e6e10f40cf40fb8c621a9412140498092110a072c24701ca2872063c0fb054e031a0c1c06103060cc208ac1151f990ab6ac98f108047008c5bc425b8046096a14fc023061d02be01180ae822f008c08b41a9804606a20dec02303790a5e01183e28267008c099428f80460f2a143c023139509ce01182e884db008c2fe42578046269a129c023120503e601180f88497008c4454243804615c2117c16f048d08b626f8186838b07140c340bd8be2061a02bc9b700ae02f44f4407d808a01f2113c40921aa424486590d11fca42f443b8951254e08b42bb940c843f0c848c741099fca432c86b81092179003600685dc828f15e413b8146843b0cac0318cee83fb06e42fb8fbe83eb125495041f38be21a420f8c325070d06be2bf81ae83cb0c8c5d241e389be091a0efc0630f95075e26f862683ab03049a941cb8b2a165c85241c799be2aa2024c3810fb2062402486512c8d01aea85806a82e73c340b98f04838b091c090809e83830c6c86b41b5a08a09e478441678cce109a076c703036a306a010c0ed0a0211541cb8107041e00640108166833f1cfc8c2419d9e2205bc7fa4105820a22c209ac1f30de504067df822e81cb02045c340cb83be076c19340bd93d627ba058c3f91ead027611092c1000a008c0e0405789b6137c52f402b82de3f9200ec02b0b061a1c00e837d0c6a22bc32c84b3092a0c741838317063607fc16a8169052e072c4b8848501420ef47e681b71ea500ae18e831b003a07fc18b806d033a034200ec33b01961a1c0cf81ff087600746fe802b0a8204d2015c6870b06032c00e8dfd0cb2027448c843b033e0c5c02b81ff06aa155c4fe8135005614e424780bc803b1c1c04e843b033e0c5c02b868703fe160c322801d2c5218d409a401d803a07fc1b383cb05ba32ca04ec5830d0e246402b809d086e10ec065830706360a3c0cf8317003a07fc1a685ad038219141ca8707063a52cc9a08543003a070432294b32682144405880e5196502c6a59865b03c6134410288bb038a02c400a94e10b6a39143cc836f031a04020e2c9a3124e137ca708e450f3204041b741c1a85a06f2065c19f062e015c0ff831b01a207041f283c5065214cc28080ed019507063ec84b300d906fea418066833f10dc0cf41ad81a208a20cfc057013e0c5c343819f0caa091c10881ff030e2ba41ca84df267a33fc68a8a4f1936064c28b80db07ba0524087874d2a6a02fc614419f862e00743438583033e50b40de8ae8833f015c04f83170d0e0d342c185ad092a067c0d6960309620c6c98581bf03fa0e2a0dfc1ff04ce383c65281bb053d06b60cf831d087612ea0cfc4b30d0e12dc24a8057013e091c108834d0b5a14a42a180050bc224cc52486091c72036c0cf89411a1e345468e81930d1a1bec64483651935067e2c1868715be0c1c12384dd1a22342c0d6868700ae027c18d81ff0b0611042e485e11492099c1438ac50106067a0d6c2470b7e17844d9893315c229220d1d5571f99067e2468d6321e23fa40388f04816315a419f86ad125501de5d2816f18a5015e18e8317016222a400e830706361a1c2c1843b0882015c03b85c905c2067c10f838a80ef0c6c18e843b0162110402b8317133e22a4143807717b102c60d192c10b061a1c0d68adf03ae10dc21d8377062e007418e85350a8200940de92c10d0e0d5430385830cb251746fe831d06360c5c0d881ff069a16b4058918d038208ac015807512da273c0b58568835b068c1b38287062e0c7448f95e5087602e418d81ff0442009495981e50602169c37086e5031e4e34a3085e703aa04d432741a388760c7418b86870b06172411092c12bd2269429a80050925031e0638fd2832313e42a8802108a9055e255868482a72b6456783ab14e9009e32191c0802b005400781f116ee009c69a81571a6e1be410e865f06ae068c69781530322339c98e87b30f3620dc61b81ad05e619f20c8c1a31a5e009c69a819109ba2bea0d1c1bf15f6009c69a81571a6e1be40f88b7714b208940c88ce704860ee498e87b70ea6068c2fa81c703ea047496f807927e106460f88b7714b2236c895930b198a00a41d38511032202fc11341bf83e22ddc52c81a303e22ddc0ab8d3700520eec00a800f037e339c10e80271a6a2964109930b0a2248dc8f887330f3a1d3c3929651038a0bac662818f0a720f0caf9421d802a003c651821d15f606fc673836507fd087665181571a6e29640f88b77043a30dc05f825303e22ddc35d8cc50322055c69b83b3044d08766518369004e34d40ab8d370df207c45bb8a5919ce) (ReplayFast.packedGroup 6 0x5b40938087029b10d487d4087806a06247fa8f1121ae05b40438127804a091a043c08708764432043cff5006a3c4486b816d00622ca413d8d7312ce1c8c38994172c2612f40e89106806b10f47fa808721e2129401a40879fea10f487884a5024e021c6634127887a05a47fa8127029a0c6c826414da1e2129446a8307218d049e2208ccb010f021c21e90f0810f3fd418890c701fa05a4252841324d2259c220910c806b3fd401f804704ce00d486b908b209a0a04146909f024e443201ac04704ce104c4aa8cc6804b43c4012904d0afe021c7fa8ddf0f8e1db401a81af029a4f0201ad04d0afe00d403c8241256a09d40a7c01d21ad05360d781b101a1021e0a590f1004a41342bf8f8706520f1404386270f8e1db4191826121c900961928024810f12646bb9106804b01e4043802506360622043cff502de43c42528035029e106c0a687c721f61ca421b910d02a2021c13d81c082a343c4252816f00121cf40d880c101a23e1a012cff502de43c4252803513d227b4012841b029a1f1c3e190fb0e521ff421b808907c24432012cff502de43c401a8967221a10dc87d80251f0e0f1409284ab220d053e8788ff5094a05bc4b3910d058200d421b90fb004a3e1c1e281250186441c2558aa2804b259c886843721f60c6c86b90f1058215cc2a48ff5094a0134498832121ca24048838025256e019c255839d02a5009696095e9004a019c29a88d702ce2b7a0a6c42300f2110c0b790f1006a129420d87c70e521f0c3fe831b21ae1d7c84f82c50cee139a0a5c04b1c7606fa0a1d10d21e2018401a801d21ae05d46b584d70e5215fc3e3904d0f760c947fa413d802e11940da4077862a01da091ca01171211f45bf411fa0fe0494842410f8b3203a2086ceb908ca3bba01dc5970075038e3db87af0fce1e0c97f91e501c503de133828b161903d688690ef0e7e11ac95c8f84801706dc3a1872d0016048a074c1e12195037e0d8872e81b34aecb00820e815b1c0c3ac40038006336404d8247147a333406d8139013e335430481768007026c123800319a20ff417381868137000c0b4809b1282000c0568cd08137027c51e8ccd01b6000c668814b01762eb4040821702d2011c6a6809b1e02036439a87310e92043c440831703663c0a06cca3d01762eb4040824e813702ec0b4800319a20b8404d40bb81b202ec66b800319a213640c340d98176000ca7a89408177000c668830b190e19841ee870b147a33546088ccd01b618243268cd9165e27149c281ab013e1a341c940ada7d6026e26d81868007000c51e933d199a108c0568cd70136091ca0a8cd5175a104423a409b8136061c056818e8137000c8e484770136027c51e80850caa334c2458cd9032654b44058755032d02b617880032b56091c04d809f06b205940909131173e32b4175864d26ea336204dc00302ca28f409c8247042e026c38593eb267a3b9ca928423023258741b980e9199a4dec66a409b8272091c66b822d04420012001c96b12de28f464380df021a313c06c8003036204e496081c919b2085c0a48ccd19aa2cbc30680ad19ae23bc32f878704a208d4042813d19a61cc4414868d01ea03dc989814f013600bc0ca8718800733540018655030e027c001835901be073c66b819903c5000e04f80df039e000a056c6670342037a001c0df19ae047c643865f165e33640868c4f0c16037c13383dd0d1a000c056873701763332086cc8703d61c2c66b870719b21bdc06f814319aa0b4425e8ccd021a047e6698085030e137c103410d8c12197c13383dd147a1a34001811f015a1f943cd80bb08ea027c3b893c9039102ee51e80db07ba25ac4b783590326470407a810d02c200bc05d8151029907ae0a18a3d03d6027c1ac8ccd01b60bcc07a41eb81be07240f58235039f171c0e7418f89be335a0a1c739106233540a192c119b2333430493131821050e06f814319a6063c103d4db048d063e04f835919aa1cc43ef8c8707ba28f40a48ccd01b64af4304810f088a063ca578cd902ef4e146084143813e050c0c387330e9e28f428b819302ee091c179953482ef050c0c3809f06b21cc440181770c9a335c0ccccd505d233320bbc22509d2027c66c85392a5a151423b8a4082871ccc3a78731147a0214669813d013e064c0a1824707fa3364245819682870214669819306b21cc464383dd147a052408780db199904f60428cd319aa321c1ee93eb2582335c66c8b2f0cbe1a3405286091999037e6438a3d175a08cc042813d048e03a45ce8217029205dc0a180df0332313c17c87350e661e6c3a7820719b2334c17b8a3c840f4fac0f587a519ae1b9410395b5278d0be609e8247147a03a4127c217238233320ccc0d901ee1cd4398879b0f06093a06fc233010a04f40748a3d048e085c05c82f90e62321c5ce81770286052466983dd199a036c08781930332027c65682210a6a037a17cc0f31479050e0a4814282ef19541194143947a085c08e81770e8e1d3c0428cd319b2050c17bc09f0916064c0cbc6b3182104f611982f719ae2eb409e8b5500f2065a17bc86b2b8908ce5d6823305ee0e045d6823302b6089466b819700f2238217bc84f00f2110478b819719ad08ce0c38247199a137c66b8c87029228f410b8b9d01d22eb40238cd523824dec1198735084616b43a484431102)) (q (ReplayFast.packedGroup 6 0x2b8c4f88b0715f21c0cb1c869708460d4c99e8ac8800b4b0430080250062008404d8237000a298c69d8d2d2c721a5c2118351267a32aa04dd4f1258233d4521809b19c2085c00b91c10e621f7c24e92bd19e214b43f84005a5821804018807f04424b0426f800514b901fe9608021046e08641af83f50f6e1ce409c869701e6340405c8017078a14d42344031804253c409c92c1036200c400b80b5004a3474001824714a2346c10c835f010242e403f8d010f661ebc06d82e5102a1e6c3c184150b620abc72184dd1a221dc44ab93c9193900c603c802129e24b0401881391a3a000c1238a511a3608641af8d0105ca477440a4031a582180403c80310a6a019c1e291ff015603840a080ce81c34b0430080250272038466f810681df17c45824031a5821804018802502724b040778107960a17c455540ef804a53c496080ef09be0542077c02529e24b041af81f319e900c6012802125824eea010d4f102720884960867727d61c2c05a85452a4a008407780310222041c03c8003048e294468d8d0101022f1c2e3830b08861b0421182e48223005c1238a51040202041bf8bc6806300c400b822e806300c408e80790222000c1238a511a36340410c818d02da02041728b4d102904460b7811481df1c2ca9281390442151401080b527d653c496080ef0246005c0884123800629445978d1b1a0256a434b85ad069a1ea43604111804a04540b8811102a2011c2528f04822b2bfc5808af9094a4ac2088c17106fe1302077c70b2a4a04e41108545004202d4a7892c101de005c083c32903b601d2077c003048e29445978d1b1a0207e434b8bc706161b02070c3172bd1036658285f1048d031600b83c480e719340398bbb01de2c7c0078a1304922e52049c5ed004901ce077800f00e62ef45898a071b9a2eba039c0ef0126003c30486ab09da01ca049c00f0c121bec5018b0f0006036c10980c11be101ce355836d001e568497789f2801b024c0dc852b0a86041c00680730a02083a006c0c501b21b1c365852b0f260384137921b231a024c171854308be044427a800d00f2038413792c101a20854222859d0246223c0438292822309bc14a8b87002e110a070c44104e1036696080c5012606e432d86c50b36111435f86cb0d8e1934288858f136a46e428081910b3a1a848c7852b0a86486c19284c90052041c2298993041e044418d82150b9601cc85d80d91b1e337c1238aa915362a942068aa081b3110c1138079089e16ec23e82bc818b1b1404981b90d7e270c329829f0a56150c09f834101c1024e2958396810f07fc19483c5010e24940c0817b01b2157c11c4087863607fc1e28329003a09bc0438093022a14d4050409383fe0094194831b010e049400e826f078a0c7418b83e5025a4b0405080931716160409e4093a582028404780930ac2486c09480c5027b0b6c7a1412d86da023c0498bd924360ae429c411583fe009401485ed078a0c6c18e8495022a26b40db80c103ee1b2c514412583fe0a22043d1b9234501864d79042805f163425a4017802e074c0124017802e12cc2c884f50fb250ac01780611f9a3d0c769846510763fb43b1843508421c4c7f596131fdd018600b84b32c9200b4009859109ea10eca15802f0aea0494096808708ca050c0a6813d08423c2c030816f04f213da09ec465027a3c240308330829b411c2a89044828717a416591a3208e229482240878aea17a475e80871652355c9e1412d802e50ac0a180172c92004c232843521ea154487941258b1a005c259859109ea50ac01785750bd203fc24d80150bda17c421a812520863df47838c5504f2436c15d830d12c1049624d80ff08ee12fc04381251dca315478186cb037a34c2043cebd029e3d4a017c43b002e11647c2873f084244143ec84f51fe604947874017887600bc02787d90bd210d421e814d02c2021c7878ff32096005c0c190f8810f00bc0a6804f087a10d4b2384af092a1f642ba808720863c1c7f590f504f205bc096414d887a1f6418d83211262054c0c48cdf0706132431c80d106224c8413f814d139e057a043c02f009e10f4b2384af0fb217a40b080871dca3f34231904682c30e1ca239540810f17a4017843d14420ab405c80871b8a22f42db871d08c2085c1e99352805f17a401781611ea63e147c184611efe10d47be87d91e8601b421e8ebd16f6128c0b788bd1b26468c1cd8f7482c300bc2f4846d2092230c884843521ee021e3ec843d1e1a258c45e402f863600bc21a8f7d1f0a15d421e8ebd0b22021c257827b0cf6102c7c04153887a0c6c3ad402f887a11b4786843b086a442487b8575005e0c6c8694151830e0054691826b07f629720a7c16f117905360e98025087a0c940a68189038d00be0178b28829b2b5c69f4143886a3df2043cf7708da434a020c8211fcd0096012814321e100960a6904d004a3c44020808721ae11048868ccb0cf6468421c90fa810f0c740434025804a05361928086804b00940a1c7d9010d00960128143209a01e495a8d66804b021c3ec80248287050c21d8024828710ec2d6843721f6050c0a7808704ea0c948264087810e053400e910c829b3fd409390f1029a413401a8f11094a23620a6c31b010d049e043831b024e00d4826843b221a3c4423c814c824f00d40ce4087806a06247fa8f1121ae) (ReplayFast.packedGroup 6 0xc3400f404d80961954960804d01a21e042c881d8809b07141918fe48097195438392c1009a323c32683cf01a2012c02c803b25820344329832100bf04d414d405981a2080c15181ef11de203c2e0852119c50156326829f0c8a183c33a404d8e0e543c9dc8669009a49bc027d2c101a2012a026c2590cd209341d392c1079e0c8c1908009014201347f280d111f1013600480292582085402692c70f5e1e0c027860b038620fc33d8a26809f49d415e404d801200a496080a10caa305450d8beb0c1620fc3c58c8b00060ad445c404b801203140284041830e091c04f81210006223c26f8d19149e3324056403f830e027c00181e31a320a9c68a8cbf0e06145c968403b80f203a401d803f00120ef201fc021207900ee03c80e90932128408784950826008405a83230076011c133808f007e41a48a7914d05de55446bb8f3c807f011c133832300f203a4209803f008214c4177955120c5010603c80e908ba38ec48e9148807f01e4074857b008e099c209899d007e55744498f3d0b5235dc7c9403f808a01e4074841320c602c47ab80f92a2e026406f403b80f203a42098021016a023409b80af02f205f414381e70b4e3cf44ed402180420e0c133858f1d420c946c7831b016a01e401d80e9139a43548488fe5021e165c01f888c8077163c05a802500420e0c04a82671d420c441928d8f087a10e402090ef218242548738fe90076018c0b88112808300242bd80411fb63fac7f18ff311421dbc10e404182e212945548651154500862c78ea10622363c18d843d016a01e421c800900520c9401280210cf643bc7f990c50af60ac2010c0e921aa42447f2810f219a16bc953806328ce042200ac02900130164033860100aa0134004918d015250cc004804d00aa4634a23804b039a016401280150be6091c020816f05923b9200ac009009a01548c680a928660054004800513050056012805900ce002402681cd002a3b940b780d8802b0024012805900ce0b2402080d88013005402a8eb30011005602c8055001212544ac9081025d002618b80590012011c1338441087a0c8c026830d1872005401081712a6d00867e68de91fd10056012805900ce005408486510cf60b7a004c0552102016419183a7004a019c026804f01060c5c1868b8d070e337c13380150c8e0a3c1218ca900be17940108009208201c47f440098012343202fc025009a017c4c684670011013e02a804d009e10ec0b0405f809a068a02cc2d500a90136192804d06360c8405a8973131d013605a8321009900262bd9269001203f426b8efe809b01641a6802500aa013418884ff03e2019c02f8fe702be438c85f817105be15d407e865110f6005486c84a32856438202fc34d00b2015402684ff004a07c416180772486017ca7f807e80ef015402684ff069a009402c81f100ee24c403fc171106501de0338311139e192c498932080bf019c1a6898724860b7ca7f867b216101661a6802500aa013416782090b0a363c13390bb0b7e337c033831100b2017c92183f72a86026c43083af07762b4a02fc9cf0c9603ec26940599fce424c78190bf00be0b5c391889a80ab016402a89711656028a02ac3170646016402a818900fe01dc925844100b201546cc802511ee4f1433d8d3e80ef016402a807f004a062447b8077258211049e2867b05a634fa03bc05900aa0624220805900ee3d4c02a807f11ee00949e280970cf61934153407780b2015403f8ba5004a0c3403b80fd031223dc22093c5012e051caa284a31185025e02c80550312025402c805500fe23dc01293c50cf60c340c4809702b6473442c826f0179025e02c805500fe23dc01293c50cf60f548d1830d03da062405e826f012e0aa401293c50aea0c345d288f700aa09dc81d80fd052e21ec0aa811b03a22eaa05ec073053901fe0ff8ded0d9217e4730830d02720c8c1ea81ed0749016618d807f11e2016203fc059012a0e0a02cc05500b2019c1928f430c02009416683211fcd0156033805480b3019c02c80558c02015202cc07f02e202d418d805880ff01fc03380b5004a02f40618246813729ec2f78a7680ff01fc02a831b01363ddc0b88017048d026e03f80251ef6015418d8f770af60c441588f7480ab01544b8407f80ce180202ac055004a019c5d5831711ee01fc7a9809b06462e940b881fb017e02f64f885ef13d9026e02a809b175501fe18b8055175601fc04dc4a503c901fe0128b8d04ce23dc5d5806700fe2e9420e962b096e031203fc41d02e217cc0774077a0760b2c7ba405580aa0c6c21e801700ee091a02ac017048e01542208102802b2bfc2f7801480cf195403f859100fe02d49608067062e01fc00b820080ff195403f80b5004a2b5c04d897111862eac05e84a703c9026e192831b016a01fc56b821f013649141908100813702d404d807f25820f2434e93410c9a1c544c78a3b054501fe32a86cb0a5602d496080d1013619344b8918f063616443c9898f171a0ca405d8247013e0d7c1da807e817b02f400a409b92ea0f3c0b1407f854e3de2033d18d125a25c2018c1890276092a010c01700cd001601092c10c020094018800527763472018c0cf2582180401280310135001606780052582180401884dd00fe2982067d2c10c02009409c93b716090016018802129e204e49608005160a))) (q (q (ReplayFast.packedGroup 6 0x12c01b402784ce01f402c803b18f22adc0408217002231f437d80490bda009c6334059807628c4133807c8077012402f803b011e099c01b8ded004a17b40088088809700249258bf2807700541338049006e00ec0088a330bda37b4012403b807600540248011027201645a1403b8092005401d8097010a012a04bc01118d1021613395ad006d017e0088267006e0ffc1bc805f18f628cc55c8ae118d1017e133803707fe0de41b280970132021455a803f14d2017c024408589be099c01b83ff06ca025c0ff80f1010a024c0244085945e2cfc62684dd07ba0524639808518ca31dc3868c5c8133099c01b80110b6628bc55a8c7b167e31341ee84df029203c49858c5d0a5231dc3868c64812f099ca788036811f28bc0408ab4811328cc0408ab880fb00dc228807e809300245f64037812e0054008805700fe0224630809f263a1ecc3b9803700f2011c220808d04de093412e80672b56317a01bc057002202246308097013e4c743da882d0f6e1f9c00a808f00fe026401b8c57191a11d403e8c5f084616b40244089802218040128097002a023c02b807f0bda2d0c634803b07f631f41a68088806f2ae401b8a68813300443008025012e005402b808f043601fc15f80810f6e1ce48e08c570bda03245a14097802a004402b808f043601fc09c80050c0200942f68247057e02043db87392382315a047c0091429022638580770f5248c412f407f80122dfa03ec609235d01ae33492f900d501de22085c7003500ae0ba802a80e343bc2358f8480df04e400888db181a00a45138c4901420834614406786ba09f2032ca29155602045ca405180ca07fc0128139001200a400285ed00a1019609c8b8c80c70db4012404b8df617b4292804a80bf17b405940598c02024a02bc0110c020024a288024805f16ec407802901da057401782bc80ab084c108803e80a70a842d9836c809f091c020c0410029013637d85250776012e111883110964b12020c009002218040498aaa807f00244f0403b83aa47dc64640379b9a091a017c60b0f1620c441f8621049a16b400fc29300420a6200cc03b1e01004e00b83288023004c18e80130022150c38380190d7e00bc00f94150672025405b91fb00aa00b619285a0803f004c0088543064a0c4c9608655089638ec365921d0a56502401786bf001a193400c80b500121444383801f008a01f406683290081007e32986bf001a1934148801f04ca47241948ae8803f0a443268259101e017a00cc0110d96004c008802d016a00242a192c1243a007c01b86bf064a00fc02586d702760aac029863f003201348fd804e809b0194026405382760814069804d86522e3a025c25b24a900fe1898012806f004c0178010805b004c32a92c10349004e0048011007e0c6c56b802d00964b0432a8543002614ac0ee8059060e36241c6801d062e00340ff834d0d5600dc026857900c6014c24d805680c740940cd900280a709143b587430ec61e3c02980579f8645940db830280a703fc0828b5d025501360cf9189205601e40b7849b2456029a01bc011007e0c6c56b804d005b00b4b248036809b012c4a187690f561d8c3c792c10caa00442a1803f002614ac0ee8059071a0c1c56b8317001a07fc355804d132a1a8c33883c1077a06dc06e81051f5501364a187690f5615f400e800d0e7e0c1c6c4820503ba0e3456b83170c9a07fc355843d086a48ac2688057009a3f9c0298b27078203047a3404d803a0c5c18d81ff0099012e96086550022150c01f80130a56077402c831715ae003418d81ff210610f421a804a80b30c1c6c483170c9a01640ff818729c20c6c1848063038a091c7f384df059230a2031c205022e061202cc205087a10d491584d115d1004e008864d0a561954960805900c6592421a8013041600240c3809f005230a46128c07183e1bfc30483db184656ec0f140638caa0164960803f030e027c56b83170c9a018c16d8fe680c7223cabc924b03c5016601f801115ae00340ff8329007e004456b801d062e0034326831b03fe14ac2888655258210f4b2484352326004c105804b009a07fc7f3805300b23e144828f4f1e8e0b245934059869a03ac15982c7054e286401480a10dfe0fc416e40539d6e3b6c2328ee0809b013478181ad014206dc7648ec7093630d2026c16f009a014c24d846305663eea029d18908f245f2026c16f0e7e1bb413c84790ed601c4393849b011203ac7da404ba07e0bd402582d9021a3d742318f6080973bc408f8f64807f195401f843d00de006a01fc011001a193436389750a864b0401f88b7031242ec01d8cb32ad900fe32a8011258200fc0e2800d0d8e32ca01fd2c10caa00444ba804b0d963f9c7f28653001a1934363852b009a00fc21e8591174650ac17a83270f0a0464037883d23920e4201fc64d1fca00443658fe7009a4b0400686c7007d013e38380b7086501364ba80110a864b0404f8003076a588445b90bb2ad9012e3658fe71fca003432686c708760b04155804d007f0344351401f801a0046008801f016a1c1c99f93410dd60e5402596070c9a19549608c8f01a207f401f4011803e02d432987070d9e1a6499f865500a63aacb238011056e07a2026c09f01760ed4b10404b8c9a1c1c6478b8d03fe013a00fc0b5062e49bc026804b0caa4b041e7864d00b2) (ReplayFast.packedGroup 6 0xe240ba91aa8033002432687a90e0a002401480b5004a17b4341401582ba0052000c0012095005e0009040802700047e6400f800240ea006c001207d002e0008ee4800f000481e40058002410a001c0271fc9000605a800300020012001c01d062e00942be80090016001c001823b1b1a0c74006803d01fa09143b58743001e034400981b105da2722007c009004a15f4006803d048a1dac3a18007000608ec6c680fd131600a40008b7b05b20c7c0078c55258222a448784a50936014c7828f0b086a022c0e8401381a206c4759812a801b000c6a5400b8092000605a800d0002000c0058f01000e08ec004829b087601dc06888170de2032c0b99620801b02d400680030876099c00580251e0a224c75e400b816a0094009800b002e052c11d800100060a6c00480170066099caa4876b0e4e004c00c846b08ba119c7bb8437110e35ac7da8fb31aee3eda00cc0010476000c14d800b0066099caa4876b0e4e01dc2e281351ad610dc87340178066099caa4876b0e4e002c11d80010006005c21b829a802f08ec00080090066099c23f8d6b00c1004e0008003031200ac0208001000606240158246801b08ec00080030535002e000823b00062df2000c1ff004a0c740008267000608ec06395490ed61f14005800d002e004c9f6845d2116000413380031dbe3b6c0ab836f103d005e006800300023c12006c00b04ce0dfc006801d002e2b5c177873f0156207c24a8456802f08ec001800d04ce000406395490ed61f142be8ddf001a236424a837f0016099c11d80030002031caa4876b0f8a4f7456b8dfd03fe47e403a40138ed61f1423393ec801b0df4006816f007e002c05c82670476000c00080c72a921dac393857d1136016c02e807b00aa0c5c86c8e2101ad002e133823b000600040ff8317001608a47818013138e000c4498eb68027099c001857d000e3b6478a8ec501fa1dd40db8c551df600e4251836f1e5e2294799400b84ce08ec0018001018e55243b587c50afa002c6ef88931e85002e18b82670476000c00080c72a921dac1be8009001a05bc0208f7b00164362006cfe900030c7401182670afa00040018007002e0c5ca158f031442003478e8edf01a23aac0d881f48003002421d81ff04ce001c00b8013000244cc81582bb094650ac8c5400183fe004c00b800904ce00cc11e87650e2e1dac39387430ec61c4c2bc88bf003205bc44d8eb30001004e00b82670876004ca158009000e3fcc862910909460aea011c1ff024d006621a901a802f0df41bf83170b1a002421d81ff000608ec00b806d086a12cc115843f013a0712009c0330012099c11e87630e261d9438b876b0e4e15f445f837d002e091c0b784351fd5003613382c9047e1d9c411800700061ac48dd8edb1e3206ec006400f82de0c7a006c4a32541001e18383130006062466f804e800b006c001c43d000600140be813102f204dc003823b0f1a023401680b5004602bc16880250c6e004c30c82ef054a42b2002c0070092528c001831d00121104003804900f208ec00c8005101e16eca5c8389002a062c017400580f2000c00380490882007c0348019016a002402286510c9a51d491883230626001409982731e2e0c2c110907b04d90016014804f016a03440a2806b021618f43828665074203ac2f683e71f49000e0038079001a0d34485800306fa0de4007800900ae01445008215014254ec3db873901922e1a001c441001a001c0248377087210f40048003005207fc01a85ed006e00140684037887a021a001c007009200240d387630f3e1c4c142834d0006091c177804701ee00ec01b840f00861374071404780120a1400382ef01ee439c0ef90948077001c1778009050a08ec04180f7080e425201bc2ef21ce095484a400d887a02d40038047012a002401b803b170e03440064047816a01e400c8441000e013c00481a70ed61d943e287170872011c40f81d709b60ffc025946b101d012e0278f170f52305c1a88bfc808f08ec32480470cf605c4357900e808f05c480b4043839616e2003c043001210f40038079016a006413b8025088243bc038955c8087099c021800900522cc40bf8181069a015c03c83690702014405089d70f661dcc3cd87c10052099c1268ed700ce30fc9f18c00808710f4598807906f21f04023804321de3c6c432404380f22cc41bc80090086011c1e68ded087a557422080f4808f09dc00c4043a2562cc2003c267008601e400380188087099c023808d088209dc134909d069a010c025940504c618449ac825301a1012e133804702b2099c1a680471ffe0342024c0b50022018a006c0c5001a004a016c01100760df404a82252176505419c802c807702d4031403785a6014200ac04b0029009e0b78018802b0124026803b004e00dc00a4027809a016455b813900bd00560788015004e01fc03784d900fa04e41be8225012a47ec59e8a2d1b9a316a03ec04d007501be008804d15720894013807f06fa02548fd84d918e90136026801118c201340088a33002a016463e82fb18d1017e0088059002a28c45a08c7d1b9a317a02cc0090c9a2fcc026c015001202d40498bec8097009ca51807e809300245f5403b80122a5a01bc02729ea01fa013c26700fa012c1338027009200ec01b8c79146217b409c8b41009a01ba025c02704ce)) (q (ReplayFast.packedGroup 3 0xc00d8b8d0f521c2c918885b04de01ca001c00306fa003c0088225027200140c480310b8a16fc0d4832506460032007c00306fa00144788386800b0254001c003003a000c18d81ff004a00241b383d900520dfc076834d0002185418e83070026003c1188011009e0a84a28816f02d619e426f953b00161ebc21e8439014a005c00285cd0c561002001c0030876099c00a8007219600841418f01212202d4012857b064a337c020889c802b000c220804f02ea002c192895e80070054003804f064a000a00ac01f049a0024014801901da16ec40780150c1620fc3c587830e7220a4011867b0c41008e0048aa90b76) (q (ReplayFast.packedGroup 2 0xffc0004003a4360006000801d0002000c5994001800600240148011000a07fc18d80250002014c00180090052001418d81ff004a00444858381001601942f680e4800b0044001805700122e3400d82250272008436b8001000e19ec00280d5053a2754048808d052e056445b88ff0c6e095c07389aa800b) (ReplayFast.packedGroup 0 0x3062e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30704 : (runProg 6 (evenMask 217) (s30704,get4 s30704 0) p30704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h44 h86 h88 h90 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3732,Z7104,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R (R Z4768 u72 72) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,(R Z5350 u86 86),Z1659,Z1659⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6226,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z158,(R Z4028 u72 72),Z7268,Z158⟩,⟨Z999,Z4924,Z999,Z999⟩,⟨Z2108,(R Z5589 u102 102),Z2108,Z2108⟩,⟨(R u122 Z3101 122),Z6558,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4266 u86 86),(R (R Z7543 u24 24) u88 88),(R u1 Z423 1)⟩,⟨Z1287,Z5050,Z1287,Z1287⟩,⟨Z2330,(R (R Z5795 u102 102) u103 103),Z2330,Z2330⟩,⟨(R u63 Z3271 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z608,(R Z4544 u120 120),Z7804,Z608⟩,⟨(R u90 Z1436 90),(R Z5195 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2568 113),Z6042,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3531,(R (R Z6953 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,Z7150,(R u65 Z28 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4792 u72 72) u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1763 u102 102),(R (R Z5383 u86 86) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6361 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4085 u102 102),Z7322,(R u1 Z211 1)⟩,⟨Z1031,(R (R Z4944 u86 86) u103 103),Z1031,Z1031⟩,⟨(R u44 Z2147 44),(R Z5630 u103 103),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3163 127),Z6622,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,(R Z4312 u86 86),Z7595,Z472⟩,⟨(R u122 (R u90 Z1332 90) 122),(R Z5073 u86 86),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2366,(R (R Z5820 u103 103) u120 120),Z2366,Z2366⟩,⟨Z3327,Z6816,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),(R Z4622 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,(R Z5244 u120 120),Z1496,Z1496⟩,⟨(R u113 Z2624 113),Z6086,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,Z6986,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3872,(R (R Z7205 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z887,(R Z4857 u72 72),Z887,Z887⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5409 u86 86) u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u122 Z2992 122),Z6415,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z262,(R Z4128 u86 86),(R (R Z7491 u24 24) u88 88),Z262⟩,⟨Z1084,(R Z4983 u103 103),Z1084,Z1084⟩,⟨(R u44 Z2192 44),(R Z5679 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3211,Z6719,Z3211,Z3211⟩⟩,⟨⟨Z503,(R Z4436 u102 102),Z7646,Z503⟩,⟨Z1387,Z5100,Z1387,Z1387⟩,⟨(R u112 (R u104 Z2494 104) 112),Z5955,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3417,Z6886,Z3417,Z3417⟩⟩,⟨⟨Z693,(R Z4682 u120 120),Z693,Z693⟩,⟨(R Z1525 u26 26),(R Z5279 u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u100 Z2687 100),Z6130,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3635,Z7014,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u72 72),Z7228,(R u1 Z92 1)⟩,⟨Z966,(R Z4893 u72 72),Z966,Z966⟩,⟨Z1932,(R Z5480 u102 102),Z1932,Z1932⟩,⟨(R u63 Z3037 63),Z6478,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4168,(R (R Z7518 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),Z5010,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z5731 u103 103),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3248 127),Z6746,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4492,Z7708,(R u79 Z555 79)⟩,⟨Z1414,Z5146,Z1414,Z1414⟩,⟨(R u113 Z2531 113),Z5995,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z6911,Z3467,Z3467⟩⟩,⟨⟨Z718,(R (R Z4735 u72 72) u86 86),Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5304 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3682,Z7080,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z7118,(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4777 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5356 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),(R (R Z6294 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z166 u36 36),(R (R Z4040 u72 72) u120 120),Z7288,(R Z166 u36 36)⟩,⟨Z1006,(R Z4929 u103 103),Z1006,Z1006⟩,⟨Z2113,(R Z5600 u103 103),Z2113,Z2113⟩,⟨(R Z3122 u108 108),Z6570,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4282 u86 86) u103 103),(R (R Z7561 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1319 90),(R Z5057 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2343 u111 111),(R Z5801 u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3294 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4590 u102 102) u103 103),Z7840,(R Z615 u108 108)⟩,⟨Z1440,(R (R Z5200 u86 86) u103 103),Z1440,Z1440⟩,⟨(R u113 Z2573 113),Z6054,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3540,Z6961,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,Z7168,(R u65 Z32 65)⟩,⟨Z811,(R (R Z4798 u72 72) u86 86),Z811,Z811⟩,⟨(R Z1788 u36 36),(R (R Z5388 u86 86) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2929 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4096,(R (R Z7399 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1063,(R Z4950 u86 86),Z1063,Z1063⟩,⟨Z2167,(R Z5650 u120 120),Z2167,Z2167⟩,⟨Z3175,Z6663,Z3175,Z3175⟩⟩,⟨⟨(R Z483 u26 26),(R Z4336 u102 102),Z7606,(R Z483 u26 26)⟩,⟨Z1341,(R (R Z5079 u86 86) u102 102),Z1341,Z1341⟩,⟨(R u112 Z2375 112),(R (R Z5829 u103 103) u120 120),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3359,Z6829,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z658 79),(R Z4632 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,(R Z5255 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2635 113),Z6094,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3601,Z6993,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R (R Z7211 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u90 Z905 90),(R (R Z4870 u72 72) u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1892,(R Z5417 u86 86),Z1892,Z1892⟩,⟨(R u122 Z3002 122),Z6438,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z272,Z4144,(R (R Z7501 u24 24) u88 88),Z272⟩,⟨Z1094,Z4990,Z1094,Z1094⟩,⟨Z2229,Z5700,Z2229,Z2229⟩,⟨(R u122 Z3221 122),Z6725,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4458 u120 120),Z7663,(R u15 Z518 15)⟩,⟨Z1392,(R Z5118 u102 102),Z1392,Z1392⟩,⟨(R u49 Z2511 49),Z5963,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,Z6893,Z3434,Z3434⟩⟩,⟨⟨Z697,(R Z4698 u120 120),Z697,Z697⟩,⟨(R u90 Z1533 90),(R Z5285 u103 103),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2695 u120 120),Z6138,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3642,Z7034,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3988 u72 72) u86 86),Z7236,(R u65 Z117 65)⟩,⟨Z972,Z4906,Z972,Z972⟩,⟨Z1942,(R Z5487 u103 103),Z1942,Z1942⟩,⟨(R u127 Z3051 127),Z6494,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4180 u120 120),(R (R Z7523 u24 24) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1181,(R Z5023 u102 102),Z1181,Z1181⟩,⟨Z2295,Z5736,Z2295,Z2295⟩,⟨(R u127 Z3253 127),Z6752,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z565,Z4512,Z7728,Z565⟩,⟨(R u90 Z1423 90),(R Z5159 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2535 113),Z6007,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R (R Z6932 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z722,(R Z4744 u72 72),Z722,Z722⟩,⟨Z1606,Z5312,Z1606,Z1606⟩,⟨Z2753,Z6194,Z2753,Z2753⟩,⟨Z3688,(R (R Z7085 u24 24) u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7129,(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R Z4782 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5364 u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2850 127),Z6315,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z182 100),Z4050,(R (R Z7308 u24 24) u88 88),(R u100 Z182 100)⟩,⟨(R Z1017 u88 88),(R Z4934 u120 120),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2134,Z5607,Z2134,Z2134⟩,⟨(R u63 Z3136 63),Z6586,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4292 u86 86),Z7568,(R u65 Z446 65)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R Z5064 u102 102),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2348,(R Z5806 u102 102),Z2348,Z2348⟩,⟨Z3317,(R (R Z6804 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z621 15),(R Z4598 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1457,(R (R Z5205 u86 86) u120 120),Z1457,Z1457⟩,⟨(R u113 Z2577 113),Z6063,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3557,Z6974,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R (R Z7188 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4811 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1800 100),(R (R (R Z5394 u86 86) u103 103) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z6390 u24 24) u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4110 u120 120),(R (R Z7408 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),(R Z4957 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u122 Z2172 122),Z5656,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3197,Z6695,Z3197,Z3197⟩⟩,⟨⟨(R u90 Z488 90),Z4352,Z7627,(R u90 Z488 90)⟩,⟨Z1361,(R Z5083 u86 86),Z1361,Z1361⟩,⟨Z2384,Z5842,Z2384,Z2384⟩,⟨Z3392,Z6842,Z3392,Z3392⟩⟩,⟨⟨Z671,(R Z4646 u103 103),Z671,Z671⟩,⟨Z1509,Z5261,Z1509,Z1509⟩,⟨Z2658,Z6110,Z2658,Z2658⟩,⟨Z3615,Z6999,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7217,(R u65 Z69 65)⟩,⟨Z934,(R (R Z4875 u72 72) u102 102),Z934,Z934⟩,⟨Z1897,Z5457,Z1897,Z1897⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6454,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4154 u102 102),(R (R Z7506 u24 24) u88 88),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1129,Z5000,Z1129,Z1129⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5719 u102 102),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3232 63),Z6731,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4468,Z7685,(R u15 Z529 15)⟩,⟨Z1400,(R Z5129 u102 102),Z1400,Z1400⟩,⟨(R u49 Z2522 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3455,Z6902,Z3455,Z3455⟩⟩,⟨⟨Z707,Z4708,Z707,Z707⟩,⟨Z1542,(R Z5291 u103 103),Z1542,Z1542⟩,⟨(R u49 Z2707 49),Z6154,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,Z7041,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4006 u72 72),Z7246,(R u65 Z128 65)⟩,⟨Z979,(R Z4912 u102 102),Z979,Z979⟩,⟨(R Z1999 u40 40),Z5493,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3062 127),Z6522,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4189 u86 86),(R (R Z7529 u24 24) u88 88),(R Z375 u40 40)⟩,⟨Z1254,(R Z5028 u102 102),Z1254,Z1254⟩,⟨Z2316,Z5746,Z2316,Z2316⟩,⟨(R u127 Z3259 127),Z6762,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4520 u102 102),Z7742,(R u44 Z581 44)⟩,⟨Z1428,(R Z5164 u102 102),Z1428,Z1428⟩,⟨(R u113 Z2540 113),Z6019,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,Z6940,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z730 15),(R Z4750 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,(R Z5325 u86 86),Z1629,Z1629⟩,⟨Z2769,Z6202,Z2769,Z2769⟩,⟨Z3703,(R (R Z7091 u24 24) u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,Z7135,(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R (R Z4787 u72 72) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1735 u36 36),(R (R Z5370 u86 86) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2880 u40 40),(R (R Z6354 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z194,Z4072,(R (R Z7314 u24 24) u88 88),Z194⟩,⟨(R Z1021 u88 88),(R Z4939 u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u44 Z2138 44),(R (R Z5622 u102 102) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3152 127),Z6594,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4304 u86 86) u120 120),Z7586,(R u65 Z452 65)⟩,⟨(R u90 Z1328 90),Z5068,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2356,(R (R Z5814 u102 102) u120 120),Z2356,Z2356⟩,⟨Z3321,Z6810,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4612 u102 102) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,Z5235,Z1471,Z1471⟩,⟨(R u49 Z2610 49),Z6070,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z6980,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7200,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4831 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5401 u86 86),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2953 113),Z6402,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z4122,Z7442,Z247⟩,⟨Z1075,Z4965,Z1075,Z1075⟩,⟨(R u122 Z2182 122),(R Z5673 u102 102),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3201,Z6714,Z3201,Z3201⟩⟩,⟨⟨Z498,Z4368,Z7637,Z498⟩,⟨Z1376,(R Z5094 u103 103),Z1376,Z1376⟩,⟨(R Z2399 u102 102),Z5852,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3397,Z6861,Z3397,Z3397⟩⟩,⟨⟨Z689,(R Z4664 u120 120),Z689,Z689⟩,⟨Z1516,Z5266,Z1516,Z1516⟩,⟨(R Z2671 u36 36),Z6118,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3619,Z7006,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z7223,Z88⟩,⟨Z948,(R (R Z4886 u72 72) u120 120),Z948,Z948⟩,⟨(R Z1922 u102 102),(R Z5474 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u122 Z3012 122),Z6462,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4160 u103 103),(R (R Z7512 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),Z5005,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2245 44),(R Z5724 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3238 63),Z6738,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4480 u102 102),Z7693,(R u79 Z544 79)⟩,⟨Z1404,(R Z5139 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z5987,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3462,Z6906,Z3462,Z3462⟩⟩,⟨⟨Z714,(R Z4728 u120 120),Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5296,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2732 113),Z6162,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3668,Z7051,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4018 u72 72) u103 103),Z7253,Z141⟩,⟨Z986,Z4919,Z986,Z986⟩,⟨Z2084,(R Z5506 u120 120),Z2084,Z2084⟩,⟨(R u44 Z3079 44),Z6539,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4218 u102 102),(R (R Z7536 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),(R Z5035 u103 103),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2326,(R (R Z5789 u102 102) u103 103),Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z593,Z4532,Z7766,Z593⟩,⟨(R u90 Z1432 90),Z5176,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2545 49),Z6031,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3522,(R (R Z6948 u24 24) u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4759 u72 72) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1654 u88 88),(R (R Z5343 u86 86) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2778,Z6218,Z2778,Z2778⟩,⟨Z3725,Z7098,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7105,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z4773 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5351 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6238 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z163 u36 36),(R Z4030 u72 72),Z7270,(R Z163 u36 36)⟩,⟨Z1000,Z4925,Z1000,Z1000⟩,⟨Z2109,Z5591,Z2109,Z2109⟩,⟨(R u122 Z3108 122),Z6559,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4270 u86 86),(R (R Z7544 u24 24) u88 88),(R u1 Z424 1)⟩,⟨(R u90 Z1316 90),(R Z5054 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2331,(R Z5796 u102 102),Z2331,Z2331⟩,⟨(R u63 Z3273 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z612,Z4548,Z7806,Z612⟩,⟨Z1437,(R Z5196 u86 86),Z1437,Z1437⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6043,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3536,(R (R Z6955 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,Z7159,(R u65 Z29 65)⟩,⟨(R u79 Z790 79),(R (R Z4794 u72 72) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1765,(R (R Z5384 u86 86) u102 102),Z1765,Z1765⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6362 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4086 u102 102),Z7334,(R u1 Z213 1)⟩,⟨Z1045,(R Z4945 u86 86),Z1045,Z1045⟩,⟨(R u44 Z2149 44),(R Z5635 u120 120),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3164 127),Z6623,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4320,Z7597,(R Z480 u26 26)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5075 u86 86),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2367,(R Z5822 u103 103),Z2367,Z2367⟩,⟨Z3351,Z6819,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z648 79),(R Z4624 u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,Z5245,Z1497,Z1497⟩,⟨(R u113 Z2632 113),Z6087,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,Z6989,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R (R Z7206 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z888 u26 26),(R Z4858 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5411 u86 86),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6418,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨Z263,Z4138,(R (R Z7495 u24 24) u88 88),Z263⟩,⟨Z1085,Z4984,Z1085,Z1085⟩,⟨(R u44 Z2193 44),(R Z5681 u103 103),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u122 Z3214 122),Z6720,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4438 u103 103),Z7648,(R u90 Z504 90)⟩,⟨Z1388,Z5101,Z1388,Z1388⟩,⟨(R u112 (R u104 Z2495 104) 112),Z5958,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3418,(R (R Z6887 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z694,(R Z4684 u120 120),Z694,Z694⟩,⟨(R u90 Z1527 90),(R (R Z5282 u102 102) u120 120),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2688,Z6131,Z2688,Z2688⟩,⟨Z3637,Z7025,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u72 72),Z7232,(R u1 Z104 1)⟩,⟨Z967,(R Z4903 u72 72),Z967,Z967⟩,⟨Z1933,(R Z5481 u103 103),Z1933,Z1933⟩,⟨(R u127 Z3045 127),Z6479,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4170,(R (R Z7519 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),Z5011,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z5732,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3249 127),Z6749,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4494,Z7710,(R u79 Z556 79)⟩,⟨(R Z1418 u26 26),Z5147,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2532 113),Z5998,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z6914,Z3488,Z3488⟩⟩,⟨⟨Z719,(R Z4738 u72 72),Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5305,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),Z6182,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3683,(R (R Z7082 u24 24) u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7119,(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4778 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5360 u86 86) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2815 63),Z6310,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4044 u72 72),Z7290,(R Z167 u36 36)⟩,⟨Z1010,Z4930,Z1010,Z1010⟩,⟨Z2130,Z5601,Z2130,Z2130⟩,⟨Z3124,Z6571,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4284 u86 86) u103 103),(R (R Z7562 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),Z5060,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2344 u111 111),(R Z5802 u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z6800 u24 24) u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4592 u102 102) u103 103),Z7849,(R Z616 u108 108)⟩,⟨Z1445,(R Z5201 u86 86),Z1445,Z1445⟩,⟨(R u113 Z2574 113),Z6055,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3542,Z6969,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7170,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4806 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),(R (R Z5389 u86 86) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2930 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4098,(R (R Z7400 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1064,(R Z4951 u86 86),Z1064,Z1064⟩,⟨(R u122 Z2168 122),Z5652,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3177,Z6666,Z3177,Z3177⟩⟩,⟨⟨(R Z484 u26 26),(R Z4340 u103 103),Z7609,(R Z484 u26 26)⟩,⟨Z1343,(R (R Z5080 u86 86) u103 103),Z1343,Z1343⟩,⟨(R u112 Z2377 112),(R Z5831 u103 103),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3375,Z6835,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4638 u103 103) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z5257,Z1503,Z1503⟩,⟨(R u113 Z2636 113),Z6095,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,Z6995,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R (R Z7212 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R Z913 u86 86),(R (R Z4871 u72 72) u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1893,Z5436,Z1893,Z1893⟩,⟨(R u122 Z3003 122),Z6442,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4146,(R (R Z7502 u24 24) u88 88),(R (R Z294 u72 72) u86 86)⟩,⟨Z1095,Z4991,Z1095,Z1095⟩,⟨Z2230,Z5707,Z2230,Z2230⟩,⟨(R u122 Z3222 122),Z6727,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4460 u120 120),Z7665,(R u15 Z519 15)⟩,⟨Z1393,Z5120,Z1393,Z1393⟩,⟨(R u49 Z2514 49),Z5970,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3446,Z6895,Z3446,Z3446⟩⟩,⟨⟨Z702,(R Z4700 u120 120),Z702,Z702⟩,⟨Z1536,(R Z5287 u103 103),Z1536,Z1536⟩,⟨Z2700,Z6139,Z2700,Z2700⟩,⟨Z3644,Z7038,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3992 u72 72),Z7238,(R u65 Z118 65)⟩,⟨Z973,Z4908,Z973,Z973⟩,⟨Z1943,Z5489,Z1943,Z1943⟩,⟨(R u127 Z3056 127),Z6495,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z354,Z4184,(R (R Z7525 u24 24) u88 88),Z354⟩,⟨Z1235,(R Z5024 u102 102),Z1235,Z1235⟩,⟨Z2300,Z5737,Z2300,Z2300⟩,⟨(R u127 Z3254 127),Z6753,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4517 u102 102),Z7733,(R u44 Z578 44)⟩,⟨(R u90 Z1424 90),(R Z5160 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2536 113),Z6014,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,Z6935,Z3495,Z3495⟩⟩,⟨⟨Z723,(R Z4745 u72 72),Z723,Z723⟩,⟨Z1618,(R Z5316 u86 86),Z1618,Z1618⟩,⟨Z2756,Z6195,Z2756,Z2756⟩,⟨Z3697,(R (R Z7086 u24 24) u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,Z7131,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z4783 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,(R (R Z5365 u86 86) u103 103),Z1712,Z1712⟩,⟨(R (R Z2855 u103 103) u120 120),Z6318,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u100 Z183 100),Z4052,(R (R Z7309 u24 24) u88 88),(R u100 Z183 100)⟩,⟨(R Z1018 u88 88),Z4935,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2135,(R (R Z5617 u102 102) u103 103),Z2135,Z2135⟩,⟨(R u63 Z3140 63),Z6587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4294 u86 86),Z7578,(R u65 Z447 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5065 u103 103),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2353,(R (R Z5808 u102 102) u120 120),Z2353,Z2353⟩,⟨Z3318,Z6807,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z622 15),(R Z4600 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,(R Z5206 u86 86),Z1464,Z1464⟩,⟨Z2594,Z6066,Z2594,Z2594⟩,⟨Z3559,Z6976,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,Z7190,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4812 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5395 u86 86) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z6391 u24 24) u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4112 u120 120),(R (R Z7409 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),Z4959,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u122 Z2179 122),Z5661,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3198 u58 58),Z6702,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4358 u120 120),Z7630,(R u90 Z491 90)⟩,⟨Z1364,(R (R Z5085 u86 86) u120 120),Z1364,Z1364⟩,⟨(R u112 Z2386 112),(R Z5844 u120 120),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,Z6844,Z3393,Z3393⟩⟩,⟨⟨Z677,(R Z4648 u103 103),Z677,Z677⟩,⟨Z1510,Z5262,Z1510,Z1510⟩,⟨Z2665,(R (R Z6114 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3616,Z7001,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z7218,(R u65 Z70 65)⟩,⟨Z935,(R (R Z4877 u72 72) u103 103),Z935,Z935⟩,⟨(R (R Z1918 u102 102) u103 103),Z5462,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6455,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4155 u102 102),(R (R Z7508 u24 24) u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1141,Z5001,Z1141,Z1141⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5720 u102 102),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3234 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4470,Z7688,(R u15 Z531 15)⟩,⟨Z1401,Z5131,Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z5978,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R (R Z6903 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z708,(R Z4722 u120 120),Z708,Z708⟩,⟨(R u90 Z1545 90),Z5292,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2719 49),Z6155,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,Z7043,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4008 u72 72),Z7248,(R u65 Z129 65)⟩,⟨Z980,(R Z4913 u103 103),Z980,Z980⟩,⟨(R Z2001 u40 40),(R Z5496 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3063 127),Z6534,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4190 u86 86),(R (R Z7531 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1256 u26 26),(R Z5029 u103 103),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2317,(R Z5750 u120 120),Z2317,Z2317⟩,⟨(R u127 Z3261 127),Z6764,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4522 u103 103),Z7746,(R u44 Z583 44)⟩,⟨Z1429,(R Z5166 u103 103),Z1429,Z1429⟩,⟨Z2541,Z6022,Z2541,Z2541⟩,⟨Z3510,Z6944,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z731 15),(R Z4751 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),(R Z5326 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2773,Z6203,Z2773,Z2773⟩,⟨Z3704,(R (R Z7092 u24 24) u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,Z7143,(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R (R Z4788 u72 72) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1736 u36 36),(R Z5371 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2881 u24 24),(R (R Z6355 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z199 1),Z4074,(R (R Z7316 u24 24) u88 88),(R u1 Z199 1)⟩,⟨(R Z1022 u88 88),(R Z4940 u86 86),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u44 Z2140 44),(R Z5623 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3153 127),Z6595,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,(R Z4306 u86 86),Z7588,Z455⟩,⟨(R u122 (R u90 Z1329 90) 122),(R Z5070 u120 120),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2357,(R (R Z5815 u102 102) u120 120),Z2357,Z2357⟩,⟨Z3324,Z6812,Z3324,Z3324⟩⟩,⟨⟨Z643,(R Z4616 u102 102),Z643,Z643⟩,⟨Z1478,Z5236,Z1478,Z1478⟩,⟨(R u113 Z2621 113),Z6071,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,Z6982,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R (R Z7202 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z864,(R Z4836 u72 72),Z864,Z864⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5402 u86 86),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2955 113),Z6410,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z249,Z4124,Z7451,Z249⟩,⟨Z1081,Z4979,Z1081,Z1081⟩,⟨(R Z2184 u108 108),(R Z5675 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3203 u58 58),Z6716,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u90 Z499 90),Z4422,Z7639,(R u90 Z499 90)⟩,⟨Z1377,Z5095,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5872 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,Z6878,Z3399,Z3399⟩⟩,⟨⟨Z690,Z4668,Z690,Z690⟩,⟨Z1520,Z5267,Z1520,Z1520⟩,⟨(R u100 Z2681 100),Z6119,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3620,Z7007,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,Z7224,(R u1 Z89 1)⟩,⟨Z961,(R Z4887 u72 72),Z961,Z961⟩,⟨Z1929,(R Z5475 u102 102),Z1929,Z1929⟩,⟨Z3018,Z6463,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),Z4162,(R (R Z7513 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1167,Z5006,Z1167,Z1167⟩,⟨(R u44 Z2246 44),(R Z5725 u103 103),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3239 63),Z6740,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4482 u103 103),Z7695,(R u79 Z545 79)⟩,⟨Z1411,(R Z5140 u103 103),Z1411,Z1411⟩,⟨(R u113 Z2528 113),Z5990,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z6907,Z3463,Z3463⟩⟩,⟨⟨Z715,Z4732,Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5297,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),Z6163,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3670,(R (R Z7054 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4020 u72 72) u103 103),Z7254,Z146⟩,⟨Z990,Z4920,Z990,Z990⟩,⟨Z2104,(R Z5507 u120 120),Z2104,Z2104⟩,⟨(R u44 Z3091 44),Z6546,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z406,Z4250,(R (R Z7537 u24 24) u88 88),Z406⟩,⟨(R u90 Z1264 90),(R Z5039 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2327,(R (R Z5790 u102 102) u103 103),Z2327,Z2327⟩,⟨(R u63 Z3266 63),Z6783,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z599,Z4534,Z7774,Z599⟩,⟨(R u90 Z1433 90),Z5177,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2547 49),Z6034,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,(R (R Z6949 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4760 u72 72) u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,(R Z5345 u86 86),Z1655,Z1655⟩,⟨(R (R Z2800 u102 102) u120 120),Z6219,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3726,Z7099,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7108,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R (R Z4775 u72 72) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5352 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6255,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4032 u72 72),Z7281,(R Z164 u36 36)⟩,⟨Z1004,Z4926,Z1004,Z1004⟩,⟨Z2110,Z5597,Z2110,Z2110⟩,⟨(R u122 Z3110 122),Z6562,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4278 u86 86) u102 102),(R (R Z7554 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),(R Z5055 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2338,(R (R Z5799 u102 102) u120 120),Z2338,Z2338⟩,⟨(R u127 Z3291 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4550,Z7815,(R Z613 u108 108)⟩,⟨Z1438,(R Z5197 u86 86),Z1438,Z1438⟩,⟨(R u113 Z2571 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3538,(R (R Z6956 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3817,Z7161,(R u65 Z30 65)⟩,⟨(R u112 (R u79 Z791 79) 112),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1786 u36 36),(R (R Z5385 u86 86) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2912,(R (R Z6363 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),(R Z4088 u102 102),Z7353,(R u65 Z221 65)⟩,⟨Z1046,(R Z4947 u86 86),Z1046,Z1046⟩,⟨(R u44 Z2151 44),Z5636,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3165 127),Z6659,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z481,Z4322,Z7599,Z481⟩,⟨(R u122 (R u90 Z1334 90) 122),(R Z5076 u86 86),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2368,(R Z5823 u103 103),Z2368,Z2368⟩,⟨Z3352,Z6821,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),(R Z4626 u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,Z5246,Z1499,Z1499⟩,⟨(R u113 Z2633 113),Z6090,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3594,Z6990,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R (R Z7207 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z889 u26 26),(R (R (R Z4868 u72 72) u102 102) u103 103),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1871,(R (R Z5415 u86 86) u120 120),Z1871,Z1871⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6426,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨Z267,Z4140,(R (R Z7498 u24 24) u88 88),Z267⟩,⟨Z1086,(R Z4988 u120 120),Z1086,Z1086⟩,⟨(R u44 Z2199 44),(R Z5690 u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u122 Z3215 122),Z6721,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z507,Z4442,Z7649,Z507⟩,⟨Z1389,Z5115,Z1389,Z1389⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5959,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3420,Z6891,Z3420,Z3420⟩⟩,⟨⟨Z695,Z4688,Z695,Z695⟩,⟨Z1530,(R Z5283 u102 102),Z1530,Z1530⟩,⟨(R u100 Z2689 100),Z6134,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3639,Z7031,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3980 u72 72),Z7234,(R u65 Z115 65)⟩,⟨Z969,Z4904,Z969,Z969⟩,⟨Z1934,(R (R Z5485 u103 103) u120 120),Z1934,Z1934⟩,⟨(R u127 Z3049 127),Z6483,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4172,(R (R Z7520 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R (R Z5021 u102 102) u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z5733,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3250 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4502 u120 120),Z7721,(R u79 Z557 79)⟩,⟨(R u90 Z1421 90),(R (R Z5157 u102 102) u103 103),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2533 113),Z5999,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z6915,Z3489,Z3489⟩⟩,⟨⟨Z720,(R Z4740 u72 72),Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5310 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),Z6187,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,(R (R Z7083 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,Z7122,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z4779 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2826 63),Z6311,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4046 u72 72),(R (R Z7293 u24 24) u88 88),(R u100 Z176 100)⟩,⟨Z1012,Z4931,Z1012,Z1012⟩,⟨Z2131,(R Z5605 u120 120),Z2131,Z2131⟩,⟨(R u63 Z3127 63),Z6578,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4288 u86 86),(R (R Z7564 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5061,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R Z2345 u111 111),(R (R Z5804 u102 102) u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3297 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4594 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1447,(R Z5202 u86 86),Z1447,Z1447⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6058,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3543,Z6971,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R (R Z7174 u24 24) u88 88),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4807 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,(R (R Z5390 u86 86) u103 103),Z1791,Z1791⟩,⟨(R u49 Z2932 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4100,(R (R Z7401 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1065,Z4954,Z1065,Z1065⟩,⟨Z2169,(R Z5654 u102 102),Z2169,Z2169⟩,⟨Z3186,Z6667,Z3186,Z3186⟩⟩,⟨⟨(R Z485 u26 26),Z4348,Z7619,(R Z485 u26 26)⟩,⟨Z1355,(R Z5081 u86 86),Z1355,Z1355⟩,⟨(R u112 Z2378 112),(R Z5837 u103 103),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3378,Z6837,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4640 u103 103) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R Z5259 u102 102),Z1504,Z1504⟩,⟨Z2647,Z6102,Z2647,Z2647⟩,⟨Z3613,Z6997,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R (R Z7213 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z917,(R (R (R Z4873 u72 72) u102 102) u120 120),Z917,Z917⟩,⟨Z1894,(R Z5440 u120 120),Z1894,Z1894⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6443,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4148,(R (R Z7503 u24 24) u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨Z1096,(R Z4993 u102 102),Z1096,Z1096⟩,⟨Z2235,(R (R Z5717 u102 102) u103 103),Z2235,Z2235⟩,⟨Z3223,Z6728,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z524 15),Z4464,Z7676,(R u15 Z524 15)⟩,⟨Z1394,Z5125,Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R (R Z5973 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,Z6898,Z3451,Z3451⟩⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨(R u90 Z1538 90),(R (R Z5289 u103 103) u120 120),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2705 49),Z6146,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3645,(R (R Z7039 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4000 u72 72),Z7240,(R u65 Z126 65)⟩,⟨Z974,Z4909,Z974,Z974⟩,⟨Z1944,(R Z5491 u120 120),Z1944,Z1944⟩,⟨(R u127 Z3057 127),Z6498,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z364,Z4186,(R (R Z7527 u24 24) u88 88),Z364⟩,⟨Z1248,(R (R Z5026 u102 102) u120 120),Z1248,Z1248⟩,⟨Z2301,Z5741,Z2301,Z2301⟩,⟨(R u127 Z3256 127),Z6754,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z579,(R Z4518 u102 102),Z7735,Z579⟩,⟨Z1425,(R (R Z5162 u102 102) u120 120),Z1425,Z1425⟩,⟨(R u113 Z2537 113),Z6015,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,Z6936,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4748 u72 72) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1627 u24 24),(R (R Z5318 u86 86) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2767,Z6198,Z2767,Z2767⟩,⟨Z3699,(R (R Z7087 u24 24) u88 88),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,Z7133,(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R (R Z4784 u72 72) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1733 u36 36),(R Z5366 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2860,Z6338,Z2860,Z2860⟩⟩,⟨⟨(R u100 Z187 100),(R Z4058 u86 86),(R (R Z7310 u24 24) u88 88),(R u100 Z187 100)⟩,⟨(R Z1019 u88 88),Z4936,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2136,(R Z5618 u102 102),Z2136,Z2136⟩,⟨Z3149,Z6590,Z3149,Z3149⟩⟩,⟨⟨(R u65 Z449 65),(R Z4296 u86 86),Z7582,(R u65 Z449 65)⟩,⟨(R u90 Z1326 90),Z5066,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2354,(R Z5809 u102 102),Z2354,Z2354⟩,⟨Z3319,Z6808,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z630 15),(R Z4602 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1465,(R Z5207 u86 86),Z1465,Z1465⟩,⟨(R u49 Z2597 49),Z6067,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,Z6978,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7191,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4827 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5398 u86 86),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z6394 u24 24) u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z239 65),Z4116,Z7423,(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),(R Z4963 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2180,Z5662,Z2180,Z2180⟩,⟨(R Z3199 u58 58),Z6703,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z496,Z4364,Z7633,Z496⟩,⟨Z1366,(R Z5086 u86 86),Z1366,Z1366⟩,⟨(R u112 Z2387 112),(R Z5850 u120 120),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,Z6846,Z3394,Z3394⟩⟩,⟨⟨Z683,Z4652,Z683,Z683⟩,⟨Z1514,Z5263,Z1514,Z1514⟩,⟨(R Z2668 u36 36),(R (R Z6115 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3617,Z7003,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z7219,(R u65 Z71 65)⟩,⟨Z940,(R (R Z4878 u72 72) u103 103),Z940,Z940⟩,⟨(R (R Z1919 u102 102) u103 103),Z5463,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6458,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4156 u102 102),(R (R Z7509 u24 24) u88 88),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1142,(R Z5003 u102 102),Z1142,Z1142⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z5722 u102 102) u120 120),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3235 63),Z6735,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4472,Z7689,(R u79 Z539 79)⟩,⟨Z1402,Z5136,Z1402,Z1402⟩,⟨(R u113 Z2525 113),Z5979,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z6904,Z3458,Z3458⟩⟩,⟨⟨Z711,(R Z4724 u120 120),Z711,Z711⟩,⟨(R Z1550 u86 86),Z5293,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2727 113),Z6158,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,Z7045,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4014 u72 72) u102 102),Z7249,(R u65 Z130 65)⟩,⟨Z984,Z4914,Z984,Z984⟩,⟨(R Z2002 u40 40),Z5498,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3068,Z6535,Z3068,Z3068⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4191 u86 86),(R (R Z7533 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1259 u26 26),(R Z5030 u103 103),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,(R Z5751 u120 120),Z2318,Z2318⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z6765 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4524 u103 103),Z7757,(R u44 Z585 44)⟩,⟨Z1430,(R Z5167 u103 103),Z1430,Z1430⟩,⟨(R u49 Z2542 49),Z6023,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R (R Z6946 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4752 u72 72) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),(R Z5340 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2775,Z6210,Z2775,Z2775⟩,⟨Z3706,(R (R Z7093 u24 24) u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,Z7146,(R u65 Z26 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1737,(R Z5372 u86 86),Z1737,Z1737⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6358 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z4076,(R (R Z7317 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1023,(R Z4941 u86 86),Z1023,Z1023⟩,⟨Z2141,(R Z5624 u102 102),Z2141,Z2141⟩,⟨(R u127 Z3154 127),Z6607,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R Z4308 u86 86),Z7589,Z459⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5071,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2358,(R Z5816 u102 102),Z2358,Z2358⟩,⟨Z3325,Z6814,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z4618 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,(R Z5238 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2622 113),Z6078,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,Z6983,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R (R Z7203 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z885 u26 26),(R (R Z4850 u72 72) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5405 u86 86) u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2956 113),Z6411,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z260,(R Z4126 u86 86),(R (R Z7489 u24 24) u88 88),Z260⟩,⟨Z1082,Z4980,Z1082,Z1082⟩,⟨Z2189,(R (R Z5677 u102 102) u120 120),Z2189,Z2189⟩,⟨(R u122 Z3208 122),(R (R Z6717 u24 24) u88 88),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u90 Z501 90),Z4428,Z7641,(R u90 Z501 90)⟩,⟨Z1382,Z5096,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5879,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3403,Z6881,Z3403,Z3403⟩⟩,⟨⟨Z691,Z4672,Z691,Z691⟩,⟨(R Z1521 u26 26),(R (R Z5277 u102 102) u103 103),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2682,Z6122,Z2682,Z2682⟩,⟨Z3632,Z7010,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3911 u86 86),Z7225,(R u1 Z90 1)⟩,⟨Z964,(R Z4888 u72 72),Z964,Z964⟩,⟨Z1930,(R (R Z5478 u102 102) u120 120),Z1930,Z1930⟩,⟨(R u63 Z3024 63),Z6470,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4164,(R (R Z7514 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1168,Z5007,Z1168,Z1168⟩,⟨(R u44 Z2252 44),(R Z5726 u103 103),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3241 63),Z6742,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4488,Z7697,(R u79 Z550 79)⟩,⟨Z1412,Z5141,Z1412,Z1412⟩,⟨(R u113 Z2529 113),Z5991,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,Z6908,Z3464,Z3464⟩⟩,⟨⟨Z716,(R Z4733 u72 72),Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5300 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),Z6171,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3671,(R (R Z7068 u24 24) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z147,(R Z4022 u72 72),Z7255,Z147⟩,⟨(R Z995 u24 24),(R Z4921 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2105,Z5508,Z2105,Z2105⟩,⟨(R Z3093 u58 58),Z6547,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4254 u86 86),(R (R Z7540 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),Z5040,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2328,(R (R Z5791 u102 102) u103 103),Z2328,Z2328⟩,⟨(R u63 Z3268 63),Z6791,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z602,Z4536,Z7785,Z602⟩,⟨(R u90 Z1434 90),Z5192,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2548 49),Z6035,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3525,(R (R Z6950 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z742 79),(R Z4761 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),(R Z5346 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6222,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3729,Z7101,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,Z7112,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R Z4776 u72 72) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5354 u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6283,Z2806,Z2806⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z4038 u72 72) u120 120),Z7287,(R Z165 u36 36)⟩,⟨Z1005,(R Z4928 u102 102),Z1005,Z1005⟩,⟨Z2112,(R Z5599 u102 102),Z2112,Z2112⟩,⟨(R u122 Z3112 122),Z6563,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z429,(R (R Z4280 u86 86) u102 102),(R (R Z7555 u24 24) u88 88),Z429⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5056,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R Z2342 u111 111),(R Z5800 u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z6797 u24 24) u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4552,Z7837,(R Z614 u108 108)⟩,⟨Z1439,(R (R Z5199 u86 86) u102 102),Z1439,Z1439⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6050,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3539,(R (R Z6957 u24 24) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7167,(R u65 Z31 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z4797 u72 72) u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1787 u36 36),(R (R (R Z5387 u86 86) u102 102) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2927 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4092 u103 103),Z7356,(R u65 Z225 65)⟩,⟨Z1048,(R (R Z4949 u86 86) u120 120),Z1048,Z1048⟩,⟨Z2154,Z5637,Z2154,Z2154⟩,⟨(R u127 Z3166 127),Z6662,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4334 u102 102),Z7601,(R Z482 u26 26)⟩,⟨(R u90 Z1335 90),(R Z5077 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2370 u48 48),(R Z5827 u103 103),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3357,Z6827,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z657 79),(R Z4628 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨(R u113 Z2634 113),Z6091,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,Z6992,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R (R Z7209 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u90 Z904 90),(R (R Z4869 u72 72) u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1873,(R (R Z5416 u86 86) u120 120),Z1873,Z1873⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6434,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨Z270,Z4142,(R (R Z7499 u24 24) u88 88),Z270⟩,⟨Z1093,Z4989,Z1093,Z1093⟩,⟨Z2215,Z5692,Z2215,Z2215⟩,⟨(R u122 Z3220 122),Z6723,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z512,Z4444,Z7650,Z512⟩,⟨Z1390,Z5116,Z1390,Z1390⟩,⟨(R u49 Z2509 49),Z5962,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3433,Z6892,Z3433,Z3433⟩⟩,⟨⟨Z696,Z4692,Z696,Z696⟩,⟨(R u90 Z1532 90),(R Z5284 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u100 Z2693 100),Z6135,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3641,Z7032,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3986 u72 72) u86 86),Z7235,(R u65 Z116 65)⟩,⟨Z970,(R Z4905 u86 86),Z970,Z970⟩,⟨Z1941,(R Z5486 u103 103),Z1941,Z1941⟩,⟨(R u127 Z3050 127),Z6486,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4178 u120 120),(R (R Z7522 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R Z5022 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z5735 u120 120),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u127 Z3252 127),Z6751,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z562,Z4510,Z7727,Z562⟩,⟨(R u90 Z1422 90),(R Z5158 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2534 113),Z6006,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R (R Z6918 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z721,(R (R Z4742 u72 72) u102 102),Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5311 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2750,Z6191,Z2750,Z2750⟩,⟨Z3686,(R (R Z7084 u24 24) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7128,(R u65 Z19 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R Z4781 u72 72) u120 120),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5362 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),Z6314,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4048 u72 72),(R (R Z7307 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z1016,Z4932,Z1016,Z1016⟩,⟨Z2133,Z5606,Z2133,Z2133⟩,⟨(R u63 Z3128 63),Z6579,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4290 u86 86),Z7567,(R u65 Z441 65)⟩,⟨(R u90 Z1322 90),Z5062,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2347 u111 111),(R Z5805 u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z6803 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z618,(R Z4596 u102 102),Z618,Z618⟩,⟨Z1452,(R Z5203 u86 86),Z1452,Z1452⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6062,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3553,Z6972,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7178,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4810 u72 72) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1799 100),(R (R Z5392 u86 86) u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z6386 u24 24) u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z233 65),Z4104,(R (R Z7407 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1069,Z4955,Z1069,Z1069⟩,⟨(R u122 Z2170 122),(R Z5655 u103 103),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3192,Z6691,Z3192,Z3192⟩⟩,⟨⟨Z486,Z4350,Z7620,Z486⟩,⟨Z1356,(R Z5082 u86 86),Z1356,Z1356⟩,⟨Z2381,(R Z5840 u120 120),Z2381,Z2381⟩,⟨Z3380,Z6840,Z3380,Z3380⟩⟩,⟨⟨Z669,(R Z4644 u103 103),Z669,Z669⟩,⟨Z1508,(R Z5260 u103 103),Z1508,Z1508⟩,⟨Z2652,Z6103,Z2652,Z2652⟩,⟨Z3614,Z6998,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,Z7215,(R u65 Z68 65)⟩,⟨Z922,(R (R Z4874 u72 72) u102 102),Z922,Z922⟩,⟨Z1896,(R Z5455 u102 102),Z1896,Z1896⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6451,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4153 u102 102),(R (R Z7504 u24 24) u88 88),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1100 u24 24),Z4995,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5718 u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3227,Z6729,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z525 15),Z4466,Z7683,(R u15 Z525 15)⟩,⟨Z1399,Z5127,Z1399,Z1399⟩,⟨(R u49 Z2518 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z6899,Z3452,Z3452⟩⟩,⟨⟨Z706,Z4706,Z706,Z706⟩,⟨(R u90 Z1539 90),(R Z5290 u103 103),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2706 49),Z6147,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3647,Z7040,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4002 u72 72),Z7242,(R u65 Z127 65)⟩,⟨Z978,Z4910,Z978,Z978⟩,⟨(R Z1946 u40 40),Z5492,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z3061 127),Z6499,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4188,(R (R Z7528 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1251,(R Z5027 u102 102),Z1251,Z1251⟩,⟨Z2314,Z5745,Z2314,Z2314⟩,⟨(R u127 Z3257 127),Z6756,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4519 u102 102),Z7739,(R u44 Z580 44)⟩,⟨Z1426,(R Z5163 u102 102),Z1426,Z1426⟩,⟨(R u113 Z2538 113),Z6018,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,Z6937,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),(R Z4749 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1628 u24 24),(R Z5320 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2768,Z6199,Z2768,Z2768⟩,⟨Z3701,(R (R Z7089 u24 24) u88 88),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,Z7134,(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R Z4786 u72 72) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1734 u36 36),(R Z5367 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2870,(R (R Z6350 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R Z188 u72 72),(R Z4060 u86 86),(R (R Z7311 u24 24) u88 88),(R Z188 u72 72)⟩,⟨Z1020,(R Z4937 u86 86),Z1020,Z1020⟩,⟨(R u44 Z2137 44),(R Z5619 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3151 127),Z6591,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4302 u86 86) u120 120),Z7584,(R u65 Z450 65)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5067,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2355,(R Z5810 u102 102),Z2355,Z2355⟩,⟨Z3320,Z6809,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z631 15),(R Z4604 u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1470,Z5215,Z1470,Z1470⟩,⟨(R u49 Z2598 49),Z6069,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,Z6979,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,Z7192,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4829 u72 72) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5400 u86 86) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2952 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,Z4120,Z7432,Z244⟩,⟨(R Z1074 u86 86),Z4964,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u122 Z2181 122),(R (R Z5672 u102 102) u103 103),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3200 u58 58),Z6713,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u90 Z497 90),Z4366,Z7635,(R u90 Z497 90)⟩,⟨Z1375,(R Z5087 u86 86),Z1375,Z1375⟩,⟨(R u112 Z2390 112),(R Z5851 u120 120),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,Z6860,Z3395,Z3395⟩⟩,⟨⟨Z688,Z4656,Z688,Z688⟩,⟨Z1515,(R Z5265 u120 120),Z1515,Z1515⟩,⟨(R Z2670 u36 36),Z6117,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3618,Z7005,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3884,Z7221,Z87⟩,⟨Z941,(R Z4883 u72 72),Z941,Z941⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5473 u102 102) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6459,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨Z300,(R Z4158 u103 103),(R (R Z7510 u24 24) u88 88),Z300⟩,⟨(R Z1153 u24 24),(R Z5004 u103 103),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2241 u111 111),(R Z5723 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3237 63),Z6737,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4478 u102 102),Z7691,(R u79 Z543 79)⟩,⟨Z1403,Z5137,Z1403,Z1403⟩,⟨(R u113 Z2526 113),Z5982,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,Z6905,Z3460,Z3460⟩⟩,⟨⟨Z712,(R Z4726 u120 120),Z712,Z712⟩,⟨Z1553,(R Z5295 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2731 113),Z6159,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3665,Z7047,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4016 u72 72) u102 102),Z7251,Z139⟩,⟨Z985,(R Z4918 u120 120),Z985,Z985⟩,⟨Z2083,(R Z5500 u120 120),Z2083,Z2083⟩,⟨Z3071,Z6538,Z3071,Z3071⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4212,(R (R Z7535 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1260 u26 26),(R Z5034 u103 103),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,Z5752,Z2319,Z2319⟩,⟨Z3264,Z6766,Z3264,Z3264⟩⟩,⟨⟨Z586,Z4528,Z7763,Z586⟩,⟨(R u90 Z1431 90),(R Z5175 u120 120),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2544 49),Z6030,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,(R (R Z6947 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z734 15),(R Z4757 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1653 u88 88),(R Z5341 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2776,Z6211,Z2776,Z2776⟩,⟨Z3719,Z7097,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,Z7148,(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4791 u72 72) u86 86) u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1753 100),(R (R (R Z5382 u86 86) u102 102) u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6359 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z4080,(R (R Z7318 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1025,(R (R Z4943 u86 86) u102 102),Z1025,Z1025⟩,⟨Z2145,(R Z5625 u103 103),Z2145,Z2145⟩,⟨(R u127 Z3162 127),Z6615,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z466,(R Z4310 u86 86),Z7591,Z466⟩,⟨(R u90 Z1331 90),Z5072,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2365,(R Z5817 u103 103),Z2365,Z2365⟩,⟨Z3326,Z6815,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R Z4620 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,Z5240,Z1495,Z1495⟩,⟨(R u113 Z2623 113),Z6079,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3581,Z6984,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R (R Z7204 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z886 u26 26),(R Z4852 u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u100 Z1860 100),(R Z5406 u86 86),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2958 113),Z6414,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z261,(R Z4127 u86 86),(R (R Z7490 u24 24) u88 88),Z261⟩,⟨Z1083,(R Z4982 u102 102),Z1083,Z1083⟩,⟨(R u44 Z2191 44),(R Z5678 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u122 Z3209 122),Z6718,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4434 u102 102),Z7644,(R u90 Z502 90)⟩,⟨Z1383,(R Z5099 u120 120),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5954,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,Z6884,Z3412,Z3412⟩⟩,⟨⟨Z692,Z4676,Z692,Z692⟩,⟨(R Z1522 u26 26),(R Z5278 u102 102),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u100 Z2683 100),Z6123,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3633,Z7012,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3915,Z7227,(R u1 Z91 1)⟩,⟨Z965,(R Z4892 u72 72),Z965,Z965⟩,⟨Z1931,(R Z5479 u102 102),Z1931,Z1931⟩,⟨(R u63 Z3025 63),Z6471,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4166,(R (R Z7516 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1171,(R Z5009 u120 120),Z1171,Z1171⟩,⟨(R u44 Z2258 44),(R Z5730 u103 103),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3247 63),Z6744,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4490,Z7706,(R u79 Z551 79)⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨(R u113 Z2530 113),Z5994,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,Z6909,Z3465,Z3465⟩⟩,⟨⟨Z717,(R Z4734 u72 72),Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5301,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),Z6174,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,Z7069,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z152,(R Z4024 u72 72),Z7263,Z152⟩,⟨Z998,Z4922,Z998,Z998⟩,⟨Z2107,Z5587,Z2107,Z2107⟩,⟨(R u122 Z3099 122),Z6555,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4262 u86 86),(R (R Z7542 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z5041,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2329,(R (R Z5794 u102 102) u103 103),Z2329,Z2329⟩,⟨(R u63 Z3269 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z605,(R Z4542 u120 120),Z7791,Z605⟩,⟨(R u90 Z1435 90),(R Z5193 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2551 49),Z6039,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3527,(R (R Z6951 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z743 79),(R Z4766 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),(R (R Z5349 u86 86) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6223,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3730,Z7103,Z3730,Z3730⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30704 ok30704)
