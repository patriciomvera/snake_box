import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s17595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084333436405832597532) (lf 57349) (lf 57349)) (node (lf 32438747504683) (lf 81368558239752) (lf 32438747504683) (lf 32438747504683)) (lf 1925227) (lf 3293515)) (node (node (lf 774704907479523466) (lf 864785692092792876) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 9076653868811560468630) (lf 129751768203276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16846332147) (lf 3416479)) (node (node (lf 12282175639) (lf 9150666030031676768320) (lf 12282175639) (lf 12282175639)) (node (lf 12175328519691862294538) (lf 15838576696) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 139105067245805) (lf 684626313834856464)) (node (node (lf 1564815) (lf 14966669354) (lf 1564815) (lf 1564815)) (lf 1794139) (lf 3178773) (lf 7084252369413516525592))) (node (node (node (lf 1409359877) (lf 9298140883638609985564) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 11945787400) (lf 95119232770189) (lf 95119232770189)) (lf 68727060930661) (lf 3359067)) (node (node (lf 13892968591) (lf 8855256906177794457646) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957843482) (lf 9932767252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16980582645) (lf 1080953530431176720)) (node (node (lf 1269787) (lf 1135043453861691476) (lf 1269787) (lf 1269787)) (node (lf 44535523139655) (lf 15838576720) (lf 44535523139655) (lf 44535523139655)) (lf 2056439) (lf 7600815242275805528080)) (node (node (lf 10805780625) (lf 14967079004) (lf 10805780625) (lf 10805780625)) (lf 68725718605853) (lf 3178789) (lf 9150359763266782461976))) (node (node (node (lf 13745036271621) (lf 8855256902879259574312) (lf 13745036271621) (lf 13745036271621)) (node (lf 1466419) (lf 134148203675656) (lf 1466419) (lf 1466419)) (lf 7584211047) (lf 3342691)) (node (node (lf 5570453523) (lf 1116988373153251374) (lf 5570453523) (lf 5570453523)) (node (lf 12953428125) (lf 129753378816036) (lf 12953428125) (lf 12953428125)) (lf 16577781943) (lf 1080956277062172707)) (node (node (lf 15944730714125) (lf 134155384815624) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033618231379) (lf 120953259130936) (lf 50033618231379) (lf 50033618231379)) (lf 8658034753) (lf 783705505637187600)) (node (node (lf 11611218085) (lf 122610311200838) (lf 11611218085) (lf 11611218085)) (lf 843877) (lf 3457327) (lf 9150449835259330035736))) (node (node (node (lf 11476787339) (lf 9150566937645734903848) (lf 11476787339) (lf 11476787339)) (node (lf 2007205) (lf 6051198665889813790732) (lf 2007205) (lf 2007205)) (lf 13577380161132323242088) (lf 3539313)) (node (node (lf 10182981046450943836164) (lf 1135007169977679926) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1441187619047669792) (lf 134151828045866) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 8389615707) (lf 1080966176089964602)) (node (node (lf 270359) (lf 122605479264276) (lf 270359) (lf 270359)) (lf 64327135158293) (lf 3293443) (lf 7896134284241535614992)) (node (node (lf 31338833174565) (lf 1062972121699680338) (lf 31338833174565) (lf 31338833174565)) (lf 7852564517) (lf 3350935) (lf 8043537106642709839900)))) (node (node (node (node (lf 548869) (lf 819740899725983772) (lf 548869) (lf 548869)) (node (lf 8633913991695816810658) (lf 990873288056143880) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 8255266891) (lf 3211601)) (node (node (lf 3154255887) (lf 8855364991469339918380) (lf 3154255887) (lf 3154255887)) (node (lf 31339772715033) (lf 1098955282677547020) (lf 31339772715033) (lf 31339772715033)) (lf 16309182643) (lf 3506559)) (node (node (lf 12282159239) (lf 1080977167783460942) (lf 12282159239) (lf 12282159239)) (node (lf 14698504331) (lf 14764703814) (lf 14698504331) (lf 14698504331)) (lf 16980484317) (lf 6198808649475800924176)) (node (node (lf 2214830097) (lf 1564728) (lf 2214830097) (lf 2214830097)) (lf 12765696388745191374874) (lf 3326229) (lf 7084306412609045069848))) (node (node (node (lf 2483200005) (lf 7084324435803647606824) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 655368) (lf 15906218149) (lf 15906218149)) (lf 110016824881924623630630956) (lf 3318163)) (node (node (lf 10035389081661512728588) (lf 8043618181331607306286) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9224227823600260169882) (lf 129752305074196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8121147495) (lf 774704900767768604)) (node (node (lf 3959644179) (lf 122605478772744) (lf 3959644179) (lf 3959644179)) (node (lf 12322920481182758518798) (lf 14764802140) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2023663) (lf 9297915697060171284496)) (node (node (lf 303139) (lf 15839518828) (lf 303139) (lf 303139)) (lf 68725718556701) (lf 3309861) (lf 8855220865286147522584))) (node (node (node (lf 9740061028098951421958) (lf 9150422822457658785832) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12550856883) (lf 134148203790344) (lf 12550856883) (lf 12550856883)) (lf 7449731119) (lf 3260777)) (node (node (lf 12013756563) (lf 9150666020136072118318) (lf 12013756563) (lf 12013756563)) (node (lf 2072749) (lf 11140530214) (lf 2072749) (lf 2072749)) (lf 70926621122617) (lf 783720896249823267)) (node (node (lf 51129237020685) (lf 12818939916) (lf 51129237020685) (lf 51129237020685)) (lf 102158438002440724053245970) (lf 17249050873) (lf 7084369458605781860368)) (node (node (lf 88859811120682653817520134) (lf 122609103142986) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 942187) (lf 3277107) (lf 9150512885654113337368))) (node (node (node (lf 1155085) (lf 6862972516317008347180) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 90169349013516) (lf 1499191) (lf 1499191)) (lf 140753663541484) (lf 3277173)) (node (node (lf 10537345173) (lf 1080966172667183162) (lf 10537345173) (lf 10537345173)) (node (lf 581699) (lf 11945836594) (lf 581699) (lf 581699)) (lf 16980599003) (lf 981897979403911246)) (node (node (lf 10551816850932691550222) (lf 14966620196) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 1531287650685304852) (lf 3211529) (lf 9298086833846011674640)) (node (node (lf 57728185999399) (lf 1099008066416705644) (lf 57728185999399) (lf 57728185999399)) (lf 6912794663) (lf 3473729) (lf 6420241642551826022428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298023790048298139676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 909817289648668680) (lf 24741897609229) (lf 24741897609229)) (lf 15906726059) (lf 3391829)) (node (node (lf 5301723143) (lf 1135001672419541036) (lf 5301723143) (lf 5301723143)) (node (lf 66524816023593) (lf 9002956940865608237068) (lf 66524816023593) (lf 66524816023593)) (lf 68727597867109) (lf 756694357259911184)) (node (node (lf 13745439023113) (lf 9150666037728258162766) (lf 13745439023113) (lf 13745439023113)) (node (lf 1941707) (lf 13556645962) (lf 1941707) (lf 1941707)) (lf 1007727) (lf 7600761199080276983824)) (node (node (lf 4362346521) (lf 13557555274) (lf 4362346521) (lf 4362346521)) (lf 9224371956933029675162) (lf 3490077) (lf 9150341748868272947224))) (node (node (node (lf 2617368583) (lf 9150359772062875484200) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 15838576648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16175177963) (lf 3473761)) (node (node (lf 9731948684) (lf 8855301942174068244526) (lf 9731948684) (lf 9731948684)) (node (lf 1532077) (lf 91270471270436) (lf 1532077) (lf 1532077)) (lf 7986798647) (lf 774711505823563816)) (node (node (lf 10537361547) (lf 1826824) (lf 10537361547) (lf 10537361547)) (node (lf 130856783569038) (lf 16375513192) (lf 130856783569038) (lf 130856783569038)) (lf 1958079) (lf 7084324422609508073488)) (node (node (lf 1351843) (lf 122609103093816) (lf 1351843) (lf 1351843)) (lf 138553297944732) (lf 3424553) (lf 819738700702728216))) (node (node (node (lf 2885804043) (lf 9150449844055423057960) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 1098989367538040840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16175194287) (lf 3244397)) (node (node (lf 15944596496403) (lf 864791189650931766) (lf 15944596496403) (lf 15944596496403)) (node (lf 516155) (lf 129753513033766) (lf 516155) (lf 516155)) (lf 13872496543863466164280) (lf 1080958476085649452)) (node (node (lf 10478164980977407000588) (lf 1004423672578670604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 133605092909203) (lf 17249018049) (lf 7600923328666862616592)) (node (node (lf 127005875314855) (lf 1062972121162809418) (lf 127005875314855) (lf 127005875314855)) (lf 1990891) (lf 3424567) (lf 1134990677303263256))) (node (node (node (lf 9887580933094851559428) (lf 9297942734051098345516) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 30239992635415) (lf 765688906225369100) (lf 30239992635415) (lf 30239992635415)) (lf 17181843692) (lf 3375481)) (node (node (lf 1677910023) (lf 963875879145603136) (lf 1677910023) (lf 1677910023)) (node (lf 47834057990151) (lf 129754318340146) (lf 47834057990151) (lf 47834057990151)) (lf 16846119099) (lf 131952334995540)) (node (node (lf 1564833) (lf 122606553006116) (lf 1564833) (lf 1564833)) (lf 16577650899) (lf 3326217) (lf 1134986279256752144)) (node (node (lf 57727112224777) (lf 76969572139016) (lf 57727112224777) (lf 57727112224777)) (lf 66528037642343) (lf 3162439) (lf 7600833263271384809500)))) (node (node (node (node (lf 1335435) (lf 981870486714220572) (lf 1335435) (lf 1335435)) (node (lf 1351104630041640972) (lf 90166933094408) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 9224444023324234301610) (lf 3408215)) (node (node (lf 11745239183) (lf 9150666019036560490540) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 97866467393556) (lf 1531963) (lf 1531963)) (lf 13724936101522781798484) (lf 819744752043212816)) (node (node (lf 10330428900450345582600) (lf 1117012562409111636) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1810573) (lf 134153975529546) (lf 1810573) (lf 1810573)) (lf 2105591) (lf 6420223621556246741008)) (node (node (lf 532513) (lf 1826896) (lf 532513) (lf 532513)) (lf 8389369947) (lf 3440927) (lf 7084324427007554584600))) (node (node (node (lf 11208351879) (lf 9297942731852075089960) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 5369167880) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16980484269) (lf 3162467)) (node (node (lf 1543675923) (lf 8855364992568851546158) (lf 1543675923) (lf 1543675923)) (node (lf 16980074653) (lf 111061680865316) (lf 16980074653) (lf 16980074653)) (lf 16712130743) (lf 864783498371137576)) (node (node (lf 12550627467) (lf 122609640030216) (lf 12550627467) (lf 12550627467)) (node (lf 62127843434513) (lf 990902974870536248) (lf 62127843434513) (lf 62127843434513)) (lf 1056893) (lf 9150359758868735950864)) (node (node (lf 1351717) (lf 129757338239032) (lf 1351717) (lf 1351717)) (lf 193520221159456) (lf 3375405) (lf 9150422813661565763608))) (node (node (node (lf 5033517067) (lf 981877083783987240) (lf 5033517067) (lf 5033517067)) (node (lf 12013838485) (lf 115455700910088) (lf 12013838485) (lf 12013838485)) (lf 16040911023) (lf 3285391)) (node (node (lf 46731190542357) (lf 927841584434233398) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564859) (lf 11409162282) (lf 1564859) (lf 1564859)) (lf 17249018101) (lf 1080959575597105187)) (node (node (lf 10537312397) (lf 14966489108) (lf 10537312397) (lf 10537312397)) (lf 133055538421906) (lf 3195139) (lf 8855301925681393827856)) (node (node (lf 8486285992611741450374) (lf 129755190755408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7852597349) (lf 3391803) (lf 6715371533333206204444))) (node (node (node (lf 10537246859) (lf 8855256905078282829868) (lf 10537246859) (lf 10537246859)) (node (lf 855784546461073558) (lf 9395896332) (lf 855784546461073558) (lf 855784546461073558)) (lf 8255332435) (lf 3187075)) (node (node (lf 5838659603) (lf 1135012667535818816) (lf 5838659603) (lf 5838659603)) (node (lf 1663051) (lf 655416) (lf 1663051) (lf 1663051)) (lf 114852675792889672658419804) (lf 6346364587667236257808)) (node (node (lf 1826971) (lf 1099000915631702052) (lf 1826971) (lf 1826971)) (lf 1761433) (lf 3293453) (lf 9150666003643397701648)) (node (node (lf 11342758052) (lf 76972793364488) (lf 11342758052) (lf 11342758052)) (lf 13282160193960349040680) (lf 3342663) (lf 8855211860285916020764))))) (node (node (node (node (node (lf 90117) (lf 783712102706954268) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 909808493555515400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7315742795) (lf 3359055)) (node (node (lf 1171471) (lf 8855301941074556616748) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 134149814779916) (lf 35737953558569) (lf 35737953558569)) (lf 16443662547) (lf 3539325)) (node (node (lf 14429659287) (lf 9298239982621621616704) (lf 14429659287) (lf 14429659287)) (node (lf 99740291233317385788735498) (lf 16375513144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16980599005) (lf 8855121781696298680336)) (node (node (lf 1826959) (lf 1062954526829281322) (lf 1826959) (lf 1826959)) (lf 51133398278219) (lf 3195157) (lf 702645110390882328))) (node (node (node (lf 2483101701) (lf 9298275991627431346204) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 458760) (lf 11611234445) (lf 11611234445)) (lf 62129722662957) (lf 3391835)) (node (node (lf 1187857) (lf 9150404811357684154414) (lf 1187857) (lf 1187857)) (node (lf 12550824107) (lf 115458653700116) (lf 12550824107) (lf 12550824107)) (lf 138555110105330) (lf 1134996725959720976)) (node (node (lf 1946378251) (lf 9298276037806919712880) (lf 1946378251) (lf 1946378251)) (node (lf 61028331806795) (lf 16375513168) (lf 61028331806795) (lf 61028331806795)) (lf 2056431) (lf 756683907872915472)) (node (node (lf 12953329817) (lf 1564776) (lf 12953329817) (lf 12953329817)) (lf 8389369941) (lf 3195173) (lf 6715398552731947221016))) (node (node (node (lf 22541666230281) (lf 9150404808059149271080) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284424723) (lf 111055641034760) (lf 32439284424723) (lf 32439284424723)) (lf 7584211023) (lf 3178857)) (node (node (lf 12013707411) (lf 1135002771931168814) (lf 12013707411) (lf 12013707411)) (node (lf 16980123821) (lf 134151425392676) (lf 16980123821) (lf 16980123821)) (lf 16577650871) (lf 1080956280485314600)) (node (node (lf 51129237069845) (lf 1004392886252634124) (lf 51129237069845) (lf 51129237069845)) (node (lf 47834460741651) (lf 1098999263142838342) (lf 47834460741651) (lf 47834460741651)) (lf 1056881) (lf 8855220860888101011472)) (node (node (lf 94569275629730) (lf 129755190755398) (lf 94569275629730) (lf 94569275629730)) (lf 827427) (lf 3522863) (lf 9298023787849274884120))) (node (node (node (lf 11476885643) (lf 9150666016837537234984) (lf 11476885643) (lf 11476885643)) (node (lf 2007189) (lf 81373255860236) (lf 2007189) (lf 2007189)) (lf 13577380161132323242064) (lf 3178869)) (node (node (lf 10182981046451145187332) (lf 9150666024534118629430) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11806492703664705568800) (lf 801734197529428010) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8389615675) (lf 105558753935395)) (node (node (lf 221199) (lf 1004418175557320724) (lf 221199) (lf 221199)) (lf 64327672045589) (lf 3318163) (lf 8043708236831480463376)) (node (node (lf 22542605918217) (lf 1099000918718709842) (lf 22542605918217) (lf 22542605918217)) (lf 1892455) (lf 3375425) (lf 8855193845887406506012)))) (node (node (node (node (lf 90119) (lf 864776895999770652) (lf 90119) (lf 90119)) (node (lf 8633859947400709554314) (lf 11006148616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 7181262891) (lf 3162451)) (node (node (lf 5301739535) (lf 9298086849239174463532) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 9002920912068589207564) (lf 66524279136297) (lf 66524279136297)) (lf 9224480056519836713138) (lf 3539327)) (node (node (lf 14429642887) (lf 1117005965339295822) (lf 14429642887) (lf 14429642887)) (node (lf 129206509461643) (lf 852038) (lf 129206509461643) (lf 129206509461643)) (lf 9445872513900345131228) (lf 6346382602065745772560)) (node (node (lf 4362346525) (lf 1826872) (lf 4362346525) (lf 4362346525)) (lf 12765696388745191309338) (lf 3424537) (lf 7600815246673852039192))) (node (node (node (lf 1105927) (lf 7600833269868454576168) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 14093533192) (lf 15906218125) (lf 15906218125)) (lf 13429734148749317144620) (lf 3375457)) (node (node (lf 10035389081661512728584) (lf 8855274920576303972398) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1581243) (lf 134150351650836) (lf 1581243) (lf 1581243)) (lf 8121147479) (lf 774708756574732316)) (node (node (lf 3959644171) (lf 122606552645640) (lf 3959644171) (lf 3959644171)) (node (lf 130856783569098) (lf 129757136912476) (lf 130856783569098) (lf 130856783569098)) (lf 2023647) (lf 6420241635954756255760)) (node (node (lf 319523) (lf 16376127604) (lf 319523) (lf 319523)) (lf 12839492372788973043740) (lf 3326245) (lf 9150368770466037219352))) (node (node (node (lf 9740061028098951421956) (lf 7600923341861002149928) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12282388627) (lf 945866977925742600) (lf 12282388627) (lf 12282388627)) (lf 16175194347) (lf 3309929)) (node (node (lf 14161436819) (lf 9298239972726016966702) (lf 14161436819) (lf 14161436819)) (node (lf 2072733) (lf 11140644902) (lf 2072733) (lf 2072733)) (lf 66528306077753) (lf 783720897659125804)) (node (node (lf 10477894764999764770828) (lf 14966423564) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 102158438020455122562727954) (lf 17249050865) (lf 819734302656217104)) (node (node (lf 100617059377319) (lf 1004418179181199434) (lf 100617059377319) (lf 100617059377319)) (lf 106994141370981130044981282) (lf 3309875) (lf 981868287690965016))) (node (node (node (lf 15944059559947) (lf 7084333445201925619756) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796967) (lf 6272640659568023879692) (lf 31339772796967) (lf 31339772796967)) (lf 16175186156) (lf 3309941)) (node (node (lf 85772108734610) (lf 927847081992372288) (lf 85772108734610) (lf 85772108734610)) (node (lf 614467) (lf 11945951282) (lf 614467) (lf 614467)) (lf 16980598971) (lf 1080977171206242382)) (node (node (lf 1319067) (lf 122606552809508) (lf 1319067) (lf 1319067)) (lf 1761367) (lf 3227913) (lf 981863889644453904)) (node (node (lf 57727112241161) (lf 666609712007053320) (lf 57727112241161) (lf 57727112241161)) (lf 16040911015) (lf 3506497) (lf 6715389547731715719196)))) (node (node (node (node (lf 1138823) (lf 927827290783072284) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 90165322481672) (lf 59926403964965) (lf 59926403964965)) (lf 16040943787) (lf 3424597)) (node (node (lf 5301985295) (lf 8855401020266358947884) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023577) (lf 9003001976861882023948) (lf 66524816023577) (lf 66524816023577)) (lf 68727597867093) (lf 774698303698001936)) (node (node (lf 31337759285257) (lf 9298239990318203011150) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663117) (lf 120959835799626) (lf 1663117) (lf 1663117)) (lf 974959) (lf 702640712344371216)) (node (node (lf 270361) (lf 14966931530) (lf 270361) (lf 270361)) (lf 9224371956933029609626) (lf 3522845) (lf 6420241640352802766872))) (node (node (node (lf 4764852231) (lf 783718699776720936) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 16375513096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16980484331) (lf 3490145)) (node (node (lf 10738606222) (lf 9150449847353957941294) (lf 10738606222) (lf 10738606222)) (node (lf 1532061) (lf 93469494558756) (lf 1532061) (lf 1532061)) (lf 7986667575) (lf 783718705078321192)) (node (node (lf 14698127515) (lf 14965850120) (lf 14698127515) (lf 14698127515)) (node (lf 1071978770998050958) (lf 134156257230956) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 9445859000902036996286) (lf 7600833256674315042832)) (node (node (lf 1368227) (lf 14965932088) (lf 1368227) (lf 1368227)) (lf 1827035) (lf 3162411) (lf 8855256894083166552088))) (node (node (node (lf 5033287691) (lf 927833887852838952) (lf 5033287691) (lf 5033287691)) (node (lf 1466533) (lf 120952453726216) (lf 1466533) (lf 1466533)) (lf 16040943823) (lf 3260781)) (node (node (lf 46730922074131) (lf 8855301946572114755638) (lf 46730922074131) (lf 46730922074131)) (node (lf 516151) (lf 97867943788586) (lf 516151) (lf 516151)) (lf 13872528070710259417144) (lf 864786790463569966)) (node (node (lf 10478164982626875768844) (lf 1062972117002059788) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 133055538446547) (lf 17248952513) (lf 864770298930003984)) (node (node (lf 100617059360903) (lf 1099000918181838922) (lf 100617059360903) (lf 100617059360903)) (lf 1925283) (lf 3506487) (lf 9150666008041444212760))) (node (node (node (lf 9887652990688889487364) (lf 6863008545114027376684) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65424633258023) (lf 9395699724) (lf 65424633258023) (lf 65424633258023)) (lf 7852679251) (lf 3424633)) (node (node (lf 3691192343) (lf 981890277923520576) (lf 3691192343) (lf 3691192343)) (node (lf 12027736550504854511682) (lf 134152364916786) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2072701) (lf 131948912214083)) (node (node (lf 1826977) (lf 1004418176631062564) (lf 1826977) (lf 1826977)) (lf 14430134423) (lf 3178765) (lf 8855401004873196158992)) (node (node (lf 57728185999369) (lf 76970511663112) (lf 57728185999369) (lf 57728185999369)) (lf 66528037642341) (lf 3211591) (lf 774704903452196892)))) (node (node (node (node (lf 1335443) (lf 1080949679992766492) (lf 1335443) (lf 1335443)) (node (lf 1351139264859291660) (lf 1098968476816801800) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 1941613) (lf 3424599)) (node (node (lf 13892722831) (lf 9298239971626505338924) (lf 13892722831) (lf 13892722831)) (node (lf 32439015923739) (lf 9932570644) (lf 32439015923739) (lf 32439015923739)) (lf 139104933028083) (lf 837759150552727568)) (node (node (lf 10268893333) (lf 1135026961187029076) (lf 10268893333) (lf 10268893333)) (node (lf 1941645) (lf 14093533264) (lf 1941645) (lf 1941645)) (lf 2105583) (lf 6715371526736136437776)) (node (node (lf 10805813401) (lf 14094426194) (lf 10805813401) (lf 10805813401)) (lf 6241869853) (lf 3473695) (lf 7600833261072361553944))) (node (node (node (lf 11208417415) (lf 7084369471799921393704) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 115454224302088) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1135039063399415980) (lf 3195235)) (node (node (lf 1812111379) (lf 963865983540953134) (lf 1812111379) (lf 1812111379)) (node (lf 1581229) (lf 11006509092) (lf 1581229) (lf 1581229)) (lf 16577880279) (lf 92369916166184)) (node (node (lf 14698111115) (lf 120952453586952) (lf 14698111115) (lf 14698111115)) (node (lf 7583965201) (lf 1098989367538040888) (lf 7583965201) (lf 7583965201)) (lf 8658067521) (lf 9297933711458680799248)) (node (node (lf 88255274378863047984037892) (lf 122609103093830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 193522637176864) (lf 3391789) (lf 7600923333064909127704))) (node (node (node (lf 9597722763) (lf 1080956277062533160) (lf 9597722763) (lf 9597722763)) (node (lf 16443138213) (lf 1098993765584617480) (lf 16443138213) (lf 16443138213)) (lf 16040714415) (lf 3457393)) (node (node (lf 10182728842672787832836) (lf 9150512902146787754038) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564855) (lf 120957688315946) (lf 1564855) (lf 1564855)) (lf 140754200477940) (lf 1080959575597277230)) (node (node (lf 14832345237) (lf 1004400583371014164) (lf 14832345237) (lf 14832345237)) (lf 1089990970954113170) (lf 3219847) (lf 9150449830861283524624)) (node (node (lf 8486322021408760414342) (lf 129757338239056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7047258149) (lf 3473723) (lf 6862945485923151052828))) (node (node (node (lf 10537279629) (lf 9150404810258172526636) (lf 10537279629) (lf 10537279629)) (node (lf 1107989974220161190) (lf 115458116829196) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 8255332403) (lf 3219847)) (node (node (lf 5838921751) (lf 8855401031261475225664) (lf 5838921751) (lf 5838921751)) (node (lf 58829979639883) (lf 14093533240) (lf 58829979639883) (lf 58829979639883)) (lf 14020102025499227619420) (lf 6715299469142098378768)) (node (node (lf 1237135) (lf 12819152934) (lf 1237135) (lf 1237135)) (lf 16711868569) (lf 3326221) (lf 9298239956233342550032)) (node (node (lf 1384614) (lf 1098955282677071880) (lf 1384614) (lf 1384614)) (lf 13282196222757368004648) (lf 3162443) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 155653) (lf 8855220867485170778140) (lf 155653) (lf 155653)) (node (lf 90068884532266470469812234) (lf 81369229328392) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 7315742763) (lf 3457359)) (node (node (lf 1140973579) (lf 9150449846254446313516) (lf 1140973579) (lf 1140973579)) (node (lf 35737953558553) (lf 990868890009927692) (lf 35737953558553) (lf 35737953558553)) (lf 16577880275) (lf 3359103)) (node (node (lf 12282159251) (lf 9298276011418640646208) (lf 12282159251) (lf 12282159251)) (node (lf 14698537163) (lf 655430) (lf 14698537163) (lf 14698537163)) (lf 16980549869) (lf 9150269686876188377104)) (node (node (lf 8191210140627507527822) (lf 1062972119015325738) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 67626072694859) (lf 3277077) (lf 6346436649659320827928))) (node (node (node (lf 1409392645) (lf 6420241649148895789096) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 573448) (lf 15906218155) (lf 15906218155)) (lf 68727060930605) (lf 3490139)) (node (node (lf 44531361898505) (lf 7084387489496965791790) (lf 44531361898505) (lf 44531361898505)) (node (lf 12550758555) (lf 120956211920916) (lf 12550758555) (lf 12550758555)) (lf 2023543) (lf 756694357796782104)) (node (node (lf 3959660571) (lf 14965850175) (lf 3959660571) (lf 3959660571)) (node (lf 44535523106831) (lf 120960372670546) (lf 44535523106831) (lf 44535523106831)) (lf 2056415) (lf 8855193839290336739344)) (node (node (lf 12953329809) (lf 1826920) (lf 12953329809) (lf 12953329809)) (lf 6241820701) (lf 3227941) (lf 7084333434206809341976))) (node (node (node (lf 9740061023700435124228) (lf 8043618178033072422952) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11289920813158002606098) (lf 120952453644296) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7584210991) (lf 3211625)) (node (node (lf 14161191059) (lf 8855401021365870575662) (lf 14161191059) (lf 14161191059)) (node (lf 16980123805) (lf 9003001990056021557284) (lf 16980123805) (lf 16980123805)) (lf 2039929) (lf 1080956277062393896)) (node (node (lf 18143888187405) (lf 860280996711710732) (lf 18143888187405) (lf 18143888187405)) (node (lf 63228026216531) (lf 9003002010946742485066) (lf 63228026216531) (lf 63228026216531)) (lf 8657969217) (lf 9150368766067990708240)) (node (node (lf 1368103) (lf 129757338239046) (lf 1368103) (lf 1368103)) (lf 876647) (lf 3162419) (lf 927825091759816728))) (node (node (node (lf 13624500363) (lf 9298239969427482083368) (lf 13624500363) (lf 13624500363)) (node (lf 16443023509) (lf 7748299120674179547148) (lf 16443023509) (lf 16443023509)) (lf 13577380161132323209296) (lf 3195253)) (node (node (lf 10268876947) (lf 864793388674187322) (lf 10268876947) (lf 10268876947)) (node (lf 1441222253865320480) (lf 990885382684344362) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 8255135803) (lf 105558753960000)) (node (node (lf 188431) (lf 1004423673115541524) (lf 188431) (lf 188431)) (lf 1531287651155091538) (lf 3326211) (lf 8855364976076177129488)) (node (node (lf 57727112241189) (lf 1062972122370768988) (lf 57727112241189) (lf 57727112241189)) (lf 7047274567) (lf 3408193) (lf 9150341751067296202780)))) (node (node (node (node (lf 155655) (lf 8043645193033766928412) (lf 155655) (lf 155655)) (node (lf 8633913990596238000266) (lf 90163711868936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 16040960235) (lf 3227987)) (node (node (lf 3154239499) (lf 1080958476085788716) (lf 3154239499) (lf 3154239499)) (node (lf 66524279136281) (lf 1098955282677628940) (lf 66524279136281) (lf 66524279136281)) (lf 2007157) (lf 92369916026920)) (node (node (lf 14429905047) (lf 1135020364117213262) (lf 14429905047) (lf 14429905047)) (node (lf 1053962173398212746) (lf 15838576710) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1056887) (lf 6420169578360718196752)) (node (node (lf 270365) (lf 1564742) (lf 270365) (lf 270365)) (lf 9224371956933029675210) (lf 3490073) (lf 756688305919426584))) (node (node (node (lf 2617319431) (lf 774711500521963560) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 14764703752) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 13429788191944845590572) (lf 3408225)) (node (node (lf 87970662170764) (lf 9297996778346138517550) (lf 87970662170764) (lf 87970662170764)) (node (lf 12953542813) (lf 990873288056553492) (lf 12953542813) (lf 12953542813)) (lf 8121147447) (lf 774704902311346204)) (node (node (lf 6107389979) (lf 516104) (lf 6107389979) (lf 6107389979)) (node (lf 122059683872910) (lf 134155183489116) (lf 122059683872910) (lf 122059683872910)) (lf 2023615) (lf 6715389541134645952528)) (node (node (lf 352291) (lf 122607492448306) (lf 352291) (lf 352291)) (lf 16980353243) (lf 3162407) (lf 7084369463003828371480))) (node (node (node (lf 2885787659) (lf 864783493069537320) (lf 2885787659) (lf 2885787659)) (node (lf 16308953267) (lf 990902974870536200) (lf 16308953267) (lf 16308953267)) (lf 16175194343) (lf 3342697)) (node (node (lf 7748434236364146507923) (lf 9150422830154240180278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671697289372) (lf 11140726822) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 13872528070710259515496) (lf 1080958476085461027)) (node (node (lf 10478164982626875818004) (lf 122604942311436) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 133605361377491) (lf 17249050817) (lf 9150404794865009737744)) (node (node (lf 96218610196615) (lf 1004423676739420234) (lf 96218610196615) (lf 96218610196615)) (lf 1925351) (lf 3326259) (lf 1080947480969510936))) (node (node (node (lf 24740957888523) (lf 783720898799976492) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339772796951) (lf 93467883945996) (lf 31339772796951) (lf 31339772796951)) (lf 140753663541484) (lf 3342709)) (node (node (lf 1237015) (lf 8855365002464456196160) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 11946033202) (lf 680003) (lf 680003)) (lf 16846315739) (lf 1135020366734786638)) (node (node (lf 1319063) (lf 122606552924196) (lf 1319063) (lf 1319063)) (lf 1540295949585891350) (lf 3260681) (lf 1080943082922999824)) (node (node (lf 31338833158153) (lf 738667307118723080) (lf 31338833158153) (lf 31338833158153)) (lf 16577781927) (lf 3522881) (lf 6862963500321660567580)))) (node (node (node (node (lf 1204359) (lf 8043708243428550230044) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 945846087204503560) (lf 59926403964941) (lf 59926403964941)) (lf 16846250155) (lf 3539285)) (node (node (lf 9731956875) (lf 8855419034664868462636) (lf 9731956875) (lf 9731956875)) (node (lf 66524279021593) (lf 1098955282677825548) (lf 66524279021593) (lf 66524279021593)) (lf 13724936103172250681444) (lf 774708755769425936)) (node (node (lf 10330428900450345598996) (lf 1080981565829988436) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 14832722061) (lf 13556842570) (lf 14832722061) (lf 14832722061)) (lf 14093889000144529899582) (lf 8855139796094808195088)) (node (node (lf 4362346513) (lf 655423) (lf 4362346513) (lf 4362346513)) (lf 1810525) (lf 3359007) (lf 6715389545532692463640))) (node (node (node (lf 4764917767) (lf 8855220874082240544808) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 4698079240) (lf 96218744414351) (lf 96218744414351)) (lf 16980517101) (lf 3514795)) (node (node (lf 10738606220) (lf 9298023799943902789678) (lf 10738606220) (lf 10738606220)) (node (lf 2072763) (lf 11006312484) (lf 2072763) (lf 2072763)) (lf 16712130803) (lf 819747502097350696)) (node (node (lf 12550627475) (lf 122609103093768) (lf 12550627475) (lf 12550627475)) (node (lf 7583965263) (lf 120952453644344) (lf 7583965263) (lf 7583965263)) (lf 8658067577) (lf 774698306382430224)) (node (node (lf 1400995) (lf 122609640030264) (lf 1400995) (lf 1400995)) (lf 1827031) (lf 3309867) (lf 9150404799263056248856))) (node (node (node (lf 2885902347) (lf 8855364989270316662824) (lf 2885902347) (lf 2885902347)) (node (lf 1466517) (lf 6979977224) (lf 1466517) (lf 1466517)) (lf 16040943791) (lf 3309933)) (node (node (lf 46731190509587) (lf 9150449851752004452406) (lf 46731190509587) (lf 46731190509587)) (node (lf 516143) (lf 11408965674) (lf 516143) (lf 516143)) (lf 13872528070710125199416) (lf 95663149137955)) (node (node (lf 10537361549) (lf 1099000914021089292) (lf 10537361549) (lf 10537361549)) (lf 119861130453138) (lf 3162371) (lf 7896071233846752313360)) (node (node (lf 6715398561535624495238) (lf 122609640030288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 133056612319394) (lf 3277113) (lf 6346436651858344083484))) (node (node (node (lf 9887652997285959254020) (lf 7084369473998944649260) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93696104730989123407855638) (lf 9395814412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852679219) (lf 3449251)) (node (node (lf 5838675991) (lf 1080969471202066496) (lf 5838675991) (lf 5838675991)) (node (lf 12027736546106338197510) (lf 573496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 70926889558109) (lf 5756068777307456864272)) (node (node (lf 1269911) (lf 1004423674189283364) (lf 1269911) (lf 1269911)) (lf 1108007568553951382) (lf 3195149) (lf 8855419019271705673744)) (node (node (lf 10920940896786378440740) (lf 909804095508938760) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 66528037642281) (lf 3227975) (lf 7895981168451274506268)))) (node (node (node (node (lf 89070240874630) (lf 1116978477548601372) (lf 89070240874630) (lf 89070240874630)) (node (lf 1351139264859242508) (lf 11140382728) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 68727060930667) (lf 3473751)) (node (node (lf 13892706443) (lf 7084369475098456277038) (lf 13892706443) (lf 13892706443)) (node (lf 67623924949035) (lf 9932685332) (lf 67623924949035) (lf 67623924949035)) (lf 16712114419) (lf 864780748316999696)) (node (node (lf 10805780629) (lf 1117024657037197396) (lf 10805780629) (lf 10805780629)) (node (lf 129757137682572) (lf 14764703824) (lf 129757137682572) (lf 129757137682572)) (lf 2105567) (lf 6862945479326081286160)) (node (node (lf 10805813393) (lf 14966997074) (lf 10805813393) (lf 10805813393)) (lf 68725718605909) (lf 3490079) (lf 774702704428941336))) (node (node (node (lf 91269532598407) (lf 7600878305864728363048) (lf 91269532598407) (lf 91269532598407)) (node (lf 1071961176664227982) (lf 120952453529608) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1957999) (lf 3260771)) (node (node (lf 3422724115) (lf 981880382318870574) (lf 3422724115) (lf 3422724115)) (node (lf 1581213) (lf 120957285662756) (lf 1581213) (lf 1581213)) (lf 16577880247) (lf 963862690173468712)) (node (node (lf 14698373275) (lf 122610311200776) (lf 14698373275) (lf 14698373275)) (node (lf 1513271052884099088) (lf 120952453726264) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8658034801) (lf 6862972500923845558288)) (node (node (lf 10773348921001831055364) (lf 14965932102) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1585337443753263136) (lf 3457325) (lf 864774696976515096))) (node (node (node (lf 10403029131) (lf 1116985074618368040) (lf 10403029131) (lf 10403029131)) (node (lf 16443138197) (lf 120953259130888) (lf 16443138197) (lf 16443138197)) (lf 1974385) (lf 3482023)) (node (node (lf 10182981046451145187346) (lf 1080963973643927606) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1564847) (lf 11409358890) (lf 1564847) (lf 1564847)) (lf 2056315) (lf 927841589735833654)) (node (node (lf 8117288054694580748428) (lf 122605479182356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 64327672045651) (lf 3260675) (lf 9298023783451228373008)) (node (node (lf 8486322024707295297670) (lf 134155384815696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7852630117) (lf 3506491) (lf 756690504942682140))) (node (node (node (lf 11611021453) (lf 8855274919476792344620) (lf 11611021453) (lf 11611021453)) (node (lf 1107989974220161174) (lf 120955675049996) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7718199347) (lf 3375485)) (node (node (lf 10268893331) (lf 8855419045659984740416) (lf 10268893331) (lf 10268893331)) (node (lf 12175256455500754599946) (lf 14764703800) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 14020102025499227553884) (lf 7084234350616960499728)) (node (node (lf 1564823) (lf 122606687141926) (lf 1564823) (lf 1564823)) (lf 2039961) (lf 3457297) (lf 6198808653873847435288)) (node (node (lf 1384612) (lf 738671705165299720) (lf 1384612) (lf 1384612)) (lf 13282196226605860044840) (lf 3195211) (lf 9297933718055750565916))))) (node (node (node (node (node (lf 286725) (lf 9297942725255005323292) (lf 286725) (lf 286725)) (node (lf 6862972516324592599178) (lf 945837291111350280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7449960523) (lf 3490127)) (node (node (lf 1140973575) (lf 927836086876094508) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023607) (lf 1098955282677432332) (lf 66524816023607) (lf 66524816023607)) (lf 16846315731) (lf 3383707)) (node (node (lf 14429642899) (lf 981897974504915022) (lf 14429642899) (lf 14429642899)) (node (lf 13893197963) (lf 14093533254) (lf 13893197963) (lf 13893197963)) (lf 16980549853) (lf 9297843639466133225488)) (node (node (lf 2214830105) (lf 12819251250) (lf 2214830105) (lf 2214830105)) (lf 12765561280206010400794) (lf 3293461) (lf 6715371531134182948888))) (node (node (node (lf 2483134469) (lf 6715389554328785485864) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 13556596744) (lf 11611185293) (lf 11611185293)) (lf 13429788193594314408036) (lf 3293533)) (node (node (lf 44531361882121) (lf 837765193840148526) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845856939) (lf 9932963860) (lf 16845856939) (lf 16845856939)) (lf 8121147507) (lf 756694358065217564)) (node (node (lf 6107144219) (lf 122604941836296) (lf 6107144219) (lf 6107144219)) (node (lf 12322920481182758551566) (lf 134154512400466) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2056383) (lf 9150341744470226436112)) (node (node (lf 1335331) (lf 15839256684) (lf 1335331) (lf 1335331)) (lf 8389369885) (lf 3260709) (lf 783709903683698712))) (node (node (node (lf 9740061028098481635332) (lf 8855274917277769089064) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11289920815357025861650) (lf 6979895304) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7449927727) (lf 3228009)) (node (node (lf 12013723795) (lf 8855419035764380090414) (lf 12013723795) (lf 12013723795)) (node (lf 1417373) (lf 93469628776486) (lf 1417373) (lf 1417373)) (lf 66528440393785) (lf 1134999476013858856)) (node (node (lf 51129505521685) (lf 1004396184787566604) (lf 51129505521685) (lf 51129505521685)) (node (lf 50033618214931) (lf 1098999263142936668) (lf 50033618214931) (lf 50033618214931)) (lf 1056833) (lf 9297942718657935556624)) (node (node (lf 30239724216359) (lf 134155384815686) (lf 30239724216359) (lf 30239724216359)) (lf 942183) (lf 3227955) (lf 8855364980474223640600))) (node (node (node (lf 7453250302387237781643) (lf 9298275998224501112872) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152365310100) (lf 8117234002149041668108) (lf 134152365310100) (lf 134152365310100)) (lf 140753663541484) (lf 3228021)) (node (node (lf 10537312403) (lf 9150449853951027707962) (lf 10537312403) (lf 10537312403)) (node (lf 140750441922720) (lf 9003001993354556440618) (lf 140750441922720) (lf 140750441922720)) (lf 16980599019) (lf 113255335444547)) (node (node (lf 516111) (lf 12819136548) (lf 516111) (lf 516111)) (lf 1531274456545771540) (lf 3178761) (lf 9150512881256066826256)) (node (node (lf 31338833174537) (lf 129755190755432) (lf 31338833174537) (lf 31338833174537)) (lf 7047274535) (lf 3440961) (lf 9297915703657241051164)))) (node (node (node (node (lf 155659) (lf 8855301932278463594524) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 90164651393032) (lf 1417261) (lf 1417261)) (lf 16846266603) (lf 3342675)) (node (node (lf 5301723147) (lf 1116987273641623596) (lf 5301723147) (lf 5301723147)) (node (lf 35737953443865) (lf 8117513225325939146764) (lf 35737953443865) (lf 35737953443865)) (lf 68727597867123) (lf 734172510832263184)) (node (node (lf 1253401) (lf 8855419053356566134862) (lf 1253401) (lf 1253401)) (node (lf 1810635) (lf 16375513158) (lf 1810635) (lf 1810635)) (lf 1007735) (lf 7084252365015470014480)) (node (node (lf 2214797329) (lf 1826886) (lf 2214797329) (lf 2214797329)) (lf 8191345281055680184474) (lf 3391773) (lf 8855193843688383250456))) (node (node (node (lf 4764803079) (lf 8855211866882985787432) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 851976) (lf 1433647) (lf 1433647)) (lf 139104396091627) (lf 3440993)) (node (node (lf 87970662170764) (lf 864786791604420654) (lf 87970662170764) (lf 87970662170764)) (node (lf 16980123835) (lf 8117477200926966628372) (lf 16980123835) (lf 16980123835)) (lf 7986896983) (lf 927831143905607708)) (node (node (lf 10537361555) (lf 1564680) (lf 10537361555) (lf 10537361555)) (node (lf 1071978770998050958) (lf 15838576744) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1958111) (lf 6862963493724590800912)) (node (node (lf 417827) (lf 14965850168) (lf 417827) (lf 417827)) (lf 14832853149) (lf 3227943) (lf 7600878297068635340824))) (node (node (node (lf 5033271307) (lf 8855301938875533361192) (lf 5033271307) (lf 5033271307)) (node (lf 12550824083) (lf 111057654333448) (lf 12550824083) (lf 12550824083)) (lf 16175194319) (lf 3178861)) (node (node (lf 1220629) (lf 7600923349557583544374) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 11140923430) (lf 532543) (lf 532543)) (lf 13872528070710259515448) (lf 1080958479508570156)) (node (node (lf 10478164982626875817996) (lf 1004413776973873164) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 120410953375891) (lf 17249018097) (lf 9297978747454954586128)) (node (node (lf 100616656707719) (lf 1062960575552520266) (lf 100616656707719) (lf 100616656707719)) (lf 1990887) (lf 3359031) (lf 1116976278525345816))) (node (node (node (lf 24740957921293) (lf 8855220876281263800364) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508531) (lf 6567806579146423091212) (lf 65424767508531) (lf 65424767508531)) (lf 17181843694) (lf 3252619)) (node (node (lf 1677910035) (lf 9150512907644345892928) (lf 1677910035) (lf 1677910035)) (node (lf 56630687948871) (lf 11946229810) (lf 56630687948871) (lf 56630687948871)) (lf 16846250203) (lf 131948912214051)) (node (node (lf 1319055) (lf 1004413778584485924) (lf 1319055) (lf 1319055)) (lf 1540295949585793046) (lf 3293449) (lf 1116971880478834704)) (node (node (lf 57728185999397) (lf 9395339272) (lf 57728185999397) (lf 57728185999397)) (lf 135255904018598) (lf 3547567) (lf 7084324429206577840156)))) (node (node (node (node (lf 1204363) (lf 8855364982673246896156) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 990882084149297160) (lf 59926403915789) (lf 59926403915789)) (lf 15772246187) (lf 3359063)) (node (node (lf 9731956871) (lf 9298140892434703007788) (lf 9731956871) (lf 9731956871)) (node (lf 11511308769138242289688) (lf 90169885884436) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 13724918087124272316500) (lf 774698305241579536)) (node (node (lf 10330428900450345598984) (lf 1080983764853276756) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1941725) (lf 129755928952906) (lf 1941725) (lf 1941725)) (lf 2105595) (lf 6346436645261274316816)) (node (node (lf 270353) (lf 1564752) (lf 270353) (lf 270353)) (lf 6241869909) (lf 3408159) (lf 6862963498122637312024))) (node (node (node (lf 4765048839) (lf 9150368779262130241576) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 111055640920072) (lf 855780147877691534) (lf 855780147877691534)) (lf 16175177901) (lf 3539297)) (node (node (lf 1204243) (lf 927837186387722286) (lf 1204243) (lf 1204243)) (node (lf 12550774941) (lf 11006427172) (lf 12550774941) (lf 12550774941)) (lf 16712130791) (lf 837761900606865448)) (node (node (lf 14698111123) (lf 14965932040) (lf 14698111123) (lf 14698111123)) (node (lf 5436465169) (lf 134148203790392) (lf 5436465169) (lf 5436465169)) (lf 8658067569) (lf 8855211853688846254096)) (node (node (lf 1466531) (lf 122610311200824) (lf 1466531) (lf 1466531)) (lf 1827023) (lf 3326251) (lf 837753099212242968))) (node (node (node (lf 5033385995) (lf 9150512894450206359592) (lf 5033385995) (lf 5033385995)) (node (lf 2007219) (lf 990907372917112840) (lf 2007219) (lf 2007219)) (lf 16040911055) (lf 3342701)) (node (node (lf 15944596496389) (lf 9298023804341949300790) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581247) (lf 11409080362) (lf 1581247) (lf 1581247)) (lf 16712130805) (lf 95663149309998)) (node (node (lf 10805813389) (lf 12819005460) (lf 10805813389) (lf 10805813389)) (lf 133055269986450) (lf 3187075) (lf 8043645186436697161744)) (node (node (lf 8486322024707362447522) (lf 122610311200848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 7315726437) (lf 3359035) (lf 6420223628153316507676))) (node (node (node (lf 9731940491) (lf 819749695819005996) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407757334) (lf 111060070252556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7986896947) (lf 3539321)) (node (node (lf 3691175955) (lf 1116998268757901376) (lf 3691175955) (lf 3691175955)) (node (lf 12027736550504384708614) (lf 13556596792) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 68727329366109) (lf 6198790635077291409424)) (node (node (lf 1269903) (lf 1062972118612672548) (lf 1269903) (lf 1269903)) (lf 2040023) (lf 3244301) (lf 9298140877041540218896)) (node (node (lf 11342758052) (lf 76971182751752) (lf 11342758052) (lf 11342758052)) (lf 13282196226605860044900) (lf 3293511) (lf 8043555121041219354652)))) (node (node (node (node (lf 872488965) (lf 1134992876326518812) (lf 872488965) (lf 872488965)) (node (lf 11611234469) (lf 11408850952) (lf 11611234469) (lf 11611234469)) (lf 62129722712109) (lf 3539287)) (node (node (lf 13892706439) (lf 819750795330633774) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909018) (lf 111060607123476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16980549875) (lf 927831143100301328)) (node (node (lf 87971199107220) (lf 1135039055815114836) (lf 87971199107220) (lf 87971199107220)) (node (lf 1695823) (lf 852048) (lf 1695823) (lf 1695823)) (lf 2105535) (lf 7084306408210998558736)) (node (node (lf 12953329821) (lf 14765514844) (lf 12953329821) (lf 12953329821)) (lf 51133398294557) (lf 3522847) (lf 8855211858086892765208))) (node (node (node (lf 13745036271623) (lf 819747496795750440) (lf 13745036271623) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 6979780616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7584211051) (lf 3309923)) (node (node (lf 5570207763) (lf 1080959575597416494) (lf 5570207763) (lf 5570207763)) (node (lf 2072769) (lf 11006705700) (lf 2072769) (lf 2072769)) (lf 16577781975) (lf 981877088682983464)) (node (node (lf 1286173) (lf 129757338238984) (lf 1286173) (lf 1286173)) (node (lf 1728595) (lf 134148203872312) (lf 1728595) (lf 1728595)) (lf 1056889) (lf 7084333429808762830864)) (node (node (lf 10773348923200854310916) (lf 122609640030278) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 193522637078560) (lf 3359023) (lf 8855301930079440338968))) (node (node (node (lf 11476770955) (lf 1134999473396285480) (lf 11476770955) (lf 11476770955)) (node (lf 1351829) (lf 1098999263142838280) (lf 1351829) (lf 1351829)) (lf 62129722695761) (lf 3506545)) (node (node (lf 10182981044251920580612) (lf 1116992771199762486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581121) (lf 129753781469226) (lf 1581121) (lf 1581121)) (lf 8389615731) (lf 927843788759089210)) (node (node (lf 270363) (lf 1004413777510744084) (lf 270363) (lf 270363)) (lf 51132995624981) (lf 3285391) (lf 927820693713305616)) (node (node (lf 1384489) (lf 1004423677276291154) (lf 1384489) (lf 1384489)) (lf 7315693605) (lf 3522875) (lf 7895963154052764991516))) (node (node (node (lf 11611119757) (lf 9150422824656682041388) (lf 11611119757) (lf 11611119757)) (node (lf 1107989974220062870) (lf 9396092940) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16577896691) (lf 3391869)) (node (node (lf 10268893319) (lf 9298140903429819285568) (lf 10268893319) (lf 10268893319)) (node (lf 12175328513094792527882) (lf 852024) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 14020102025498824900700) (lf 7600743184681767469072)) (node (node (lf 1826967) (lf 12819185706) (lf 1826967) (lf 1826967)) (lf 16644751512) (lf 3490065) (lf 6346382606463792283672)) (node (node (lf 1400875) (lf 9932275720) (lf 1400875) (lf 1400875)) (lf 13282196226605860028456) (lf 3244363) (lf 6862972507520915324956))))))
set_option maxRecDepth 524288 in
private def p17595 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12ac0b046758a7e0eea337c2cf1725173e14685ce89cf139c5c6460180b21802334c2d5176119763d687b48c8b0b3c5d2463582e22d92314c2e90c8918960148b6c8bdf06a45c5423185aa08c2102c1ad0409080e0d6820286070bac18142f385d20bca17bc2e905ed09de1698276839306ac0e4423385aa08ca17fc2eb05fd06f60d481bc837f06a40df4247835e091a171c2cf05c50b8616782e086930bb41a442f585d20bd22ccc5ef0b3117b62f785ec8bbf17bc2ef45c38bde170a0b4c63502d1164631a85908c0f18d430345e18c6a18922bfc6350afd163631a858c8023178400845ab8bc216aa2bdc5e10af515c62f085708b9b17842e645618c521582313c6290c4d15e631485788cb7197432d46058cba18122e0c65d0b8116f632e85bc8c2719d4309461b8cea186a32cc6810cfd188e34086228c231a0430845d98d0217622ddc6810b7518f6343863c8acb1a1c2b246218d0e188230bc6870c2d180e34386028baf1a1c2eb46418cb219a22eac6590ba917fe33785fe8aef19bc2bb46098cf6182231cc6790c71155633c85548c1719e430545158d16145231fc6890a2918f63428514879718f41e5463b8c760f2a31cc6390795167e32083ca8b3b18fc1e541698b3a05a22cdc59b02d116662cf81688b2b16640b445658b2a05a2008c565002115862b080108abb157400845598ab200422aac55500210a7e168829e85430b4415042fd85d60bf2180c2eb06010d2e176834a97b706645ed45c5832e17125f8c54716910d6e244835a96e70f7c5b9423985ba08e211fc2dd047d081e0da8206841706d41054209836a08221c6c3b307190cb61db832c86570edc1954331876e0cc213dc2db04f509fe16d827e85030b6c14042a985b20aa20edc1b303b5075e0d981d683bb06cc0ee420d836a08320eac1b303a90dd61da837484f30b6c13c427d85b609f2128c1b704a12fbe2278b5087230ecc1c8438f87660e3a1c9c3b3072511660da845896e30b6c5b84bed88a211ba5f5c0b3007207625f4c11517cf18bc2c5c6750b15165e2cb816897cb0e8c5de45b18cea16c22e8c6750ba12f8e0218a2297c306840594bdf8b0e19aa5eec3ed09b510be21783d497b7151c1dd4bd58a8e0e9406c883b173e2f525eccbc708cd2f5e1d28bbc97ab062c5e9c1250299058629f8bcd0682188431186870d0218ac30c83bb02c20db25e8c18d179f18dc0a685938bde164a5dec19917792f3609684e517970d041c44bc98342047a5e3c44d08960f525e2c2db020209e25e1c62f0ce719d4339483b831a0e941dd47ad8f5a20ec3c482870f0d20ee149828d10751eb614a828b05221eb25e0c8f511f60d0447e4bbf8a321484285484389122efa3dac8430f692efe0658356977b151c1dd8b8f169d23560b58175023d16de202804d0796080c32085e10b6d210e46a828f050a210a46ac851051223523e0c17302fe047a3dac7b50f220a0c3e04bbb876a0dfa5dcc3b3076a0d4a122c1af04892ede0cd811e976b03141ab4b8d8a962e325d9c3e5005e0fec0238b198c9615be314856e951b2c3c58c832116452a2e5448a8b06422a325d8c0890465116620b8065041908f616e823c88ab116422a83d4975f06b40268204975b288c0538a72975714dc27d460185d6102c30081ad00b208122c3c6290b0d2ea614a84968b1317842c44a5b97520d8c1af8a5a9753295c1b08a5e974f111416a808904610b9629c82cf03320b925d2c53b05c517162a1833b077902d633c85c4816302d40b780b09747026c057435b81960d6a13ac2d304e92d261678b4895c706b40d78ae28b7f1a1c2df4ba182e206040574b9f8c5a163e340858e973b06945cdc0990165070e0d881c283b306cc0ec42e785ae15441734b9985ae0b9a5cbc12707152e56222846486670edc0508332972706645a48b91877a2e3e2f586338c6a18ca5c6c44b0a652e2e1ed81bc971306ec0228b878b4615a633d8568970b19442d24b83835207c40de4b8183e206ea5bfc01f014e01ca5bec3cb0c9e19e431c4b738352009c5b94b7b88be2de6201842a96ef101410a842a8ca319bc3284b75827e03aa5b9c217037d2dc6261810d04f92dbe1b080bf01c12db61f081be96d706340b483bb0b2a1a1c3154b698b4e161632c85848bf717ec33c857296cf113c2364b6582de05b411e852904fd173e16980f3095a09dc26985cf0d0e19c2238c05f010111ae235851b08e12d8e201842c96b30f141fc4007800e00145b1456387ca158c5ad423b85ba08ea199c45b06650026004800316b12d8e23a824496c3040408f432f876e0cba2fbc6290bed17c633c85fa8aaf155c2f84b5f8be219e432145b38cf216ca2b1c5f707f6158c3254b5d8be617f2081c10303092d6e00480010c8b0f9417a45c987f6156e2ad86448abf157c2e445f38ab617ca5acc40305fd18362ff866f0c19180617f86010b6908de16e82368c03158c30045ad8cf216b25abc6310afb19742be410b820e042c00e41058212041400e4b5581fe03f400e4b53811202aa5a8c3b3060a0cba0b3c16702c6138c15084fd0bae1a1c33e4b4f859e0b9256fca6d042e2b7a5a6ca691582085455941bb835206ea5a5caf108be2bba530c039007606124f5cb4b13d6007c0118a6093d72d2c4fe802713d52d2e0108025005227b25a4c19905c5) (q (ReplayFast.packedGroup 6 0x25ec189831b13b2273c4f389c306422d6c2fa85ff05fe102c4c1822105b118a63148cdd134f0c6c4d34cdd8c5233c40ef89a3131a24bc189802f19ea265c4c8864306423372314ccf10c52268c4d381df19ee192c2b7898d125e25240178cdf008933de0ef898d19eb0f941eb83f908be265a679c3e507f118a667889a30622077c6798949125e337c02285670aae26344cb8991064218a2679c92f005e2632678ccf112cd16d62da8579199533c60b8817d0a3e0b6c29682d704c2097c08f84db0cba2622677c97b041e0b644d3897f063608444a44ced89060d5a31dc4750c750b76146829310e90b6616c82db05ba336e1048cdb040d33ae2b78ce68c3b17442ca46058c0a1872674c28311bd339e0178046996b00a408981ed196933960178113008d338e02680728027149c16c853105b60b741078ce3079a10640ee8013040d338e16c82dd041e084c104897e99c3008c2f74c4788160bfa2e9cc470ba5337e0538996989b0f6c62685ee970f2e1c0dd46fb8df60a1c37e4cdd8aae18a25b4c02902262da266dc3cd002607725b1c3df037e2e145b14cd98b4216a42d285f10af2194417f8073067210aa44ec04f1139335e22f842a913b16a42bc80748f4b227414687a499ab0b6416d8251819612241284c1d80d23072214c6510851334e480828d11a533460898bb2999f2214142887a975311d405e8ccf048a172c05a85870cc62ea406f4ccf85120a2c666c0df17be125a665c04d00e92da606f8b690bdd33261f282f7805e0bda1a4c47d01820d22663c6410b4d331623a8496998711142314cc185a2138c31e45bd832a16f211cc1b5036608e21a8c35106e932fe2a987b4997b153c23444fd89c613f265dc16f065d32e628c852908d132060cb808b19020efa65bc02303da0f8465ac04719672e1c0de4cb1827a13c41c84b938a722e4a657c095012e0072656c12509c60a7a62bc197066e315a655c4b301f609da654c1a505cd329e1008c3c994b0e9c0a74ca381ea12ac1b6479b866a1e6a650c3a710bd327e0f68abe993b288c57f81f11569326e082801d049609f2601cc030775326614680f3095a09da64bca7f042e2afa44bcc97112e0e6c3fe4c9787320e9c3fb4bf787ea2fda64ac2d109c6110c31e4c93821a0dd208bc193022d324625584ce991f14fc617c193185d1a2e04f868a98c3242c19b876e9223082c2298c608ef301ec05847678ece1de419b89108ecf0cec19a8766991b116c05083308263323444c4067826202740334c8d86761ce2603c199180d30d61d68c3498a714dc0cb833b0746314a645c08b03120cdc5abcc3f16ae02a22cdc59b015130ae0cb8c2b0155322601681c898fb116c63e4c87846e05ec1404c85882a0832641c4e109f9320619386050c6131fe1d1819317270eec5c984fa82cf08040b34ba58a722e9263ec0a1047931ee0b280aa88b30ccc22c8bf286130c2409d839298f30c1428b851b18ef0e4c0bb832e98eb2e6428c851b18d91a0e341814e98e70b442eb8565053e03b4120827c98e3049c1c44c6f82ee0e4a31dc55b0c7531b60e5823d02f609fa5f9c0a117e531ae2b085b498d301ec5d14c6797260eea632c1770165318e2c585e705c5318620b832e982713a46094119831a036408c883a972306645c84c218416081c20b8c2098bf186c3174c5d8c4618b262dcb4f029e31662c885ea98af022c0544617889e30e22aec6170c560efa078c0f101de09142af855c825f04bc098801c98ab07140fd4be781e6045a2cdc57d0b3504665f381188caf10b42bdc57b0cad314e5ca85c498a312ec2994c4f889208c2626c3fb1897156c2d14c498bd6311e31983be988b15542d081be988714ec5a74c41811202a261fc3a70a720ef25cac6310cb615f431585bf011211145ca866903d602aa61ec12509c60a8261dc4110411040e1da81029873154c2374c018a96300261bc201054115d62ad8574986b13a4619c133182530c65fd8462985f0efc5f38116985b0be41934c2b96ae0efa614c17b023d1636171858d022d309e1d38c05831a0cec03785c5180a18c40b1857d015112c625980fb06dd111e271812505a20e9c29c818d0c5618b42eb858f0cb20a8414f814d029e13f427d8679009a101423a80bd0856193c2d980b50c72080c12284b1088e18f2612c33b1721308e080827c8b7b2d3c2de80a8984304f41c94437886e11aa341c5930d05307e04d80b2983b07fc1164c1b820209fa5d2cba5077930660998392982f05dc0574c1589c20e2a609c305072530160c68c0480cf0c1c033467d860a0cca0b3c4e309fa059c33e85bf046130461828c0f827a13c41c94c0d81b20532605c18b181315145a745bd8afe17aa11dc099047508765a7821d0b7a17a2603c547169d30162e28c03973e053a600c43516cd2e462a38b91169d2ffe32d846497fb04940a746618bda19825fdc65f077d16362c685ea96930a3c5a44bf9824e13845e54bf7888611925fac3bd0cbf18cc32f4bf388b608ea119c44904652ec61dd8ba589fa2e4e32c862c971b17145ab80aa971707ac55f4b6d80f605725b2c19f17311ed60d18b988f5b05a431f468b889e0cc2344c64107951a1e04580aa8d0b113c23746818a7219fe1d383ba8cf7114411c45df8bbe18da27fc65909fd19e627d83dd09f916de0d685b682c3) (ReplayFast.packedGroup 6 0x19522fbc0cf13d60c3c0c1817306aa250c4b78973015e1d844b8435587b607c41aa8ce70ad2168c5c1435583e20f6c015810f037a168c2ad892507f50c36186835506be25cc49c89d507b607c4011802f0bee011c08989b48bef159c2b885570c9a2ebc4bd832113c20c444e5435592ea24f44eb83db03e225442b8864d12f624a2186c3b507660edc24183551772005c1e8830d12da0d8c4bc894113a617dc4ee496d92ea24f44eb89cd0bef07c41908ce1175e17dc2d441db84c2076a4a8c9b7127a24ce0108ce48a5714741da852b12651d96053832108be1d92499c7c112c524a60c18173127a277c4f2831b062225444e689d7015e1d82492c4c5177500360f883db16d2003465a491982b202021d8c361092d08b666381bc80570f944d7802b1a0e24cc0f983b1123226fc05f822d16d2096c4944919876200ac12e895887630f944d7893303e6271c26581db02b61dcc4a68929004625b418d83b083b7147429584db076a033c3e0837e80570f94015891903b6008449941db8056076c49487c10a3a14ac5dd826109b508b61f28483137e24cc29781830a3a05cc1af89c106320c5c4de894d015e0ec4233822c83b70f944d781ef078206f42d1855b0b4e17542d4856f0b0e168405a802b0f8224641e38925135a02f4123824504da24cc08980db1776049426283ff052e012c65a85450316021c4c88b4e805705fc295827d07ce0f944d783c107c6033c3b9892903de26040878933004606f42d4856f12fa011c01581fd03b526061f289af019e1dcc49481ef1776131444583b112da008c498496d87ca0f040de85a30ab60ffc22f89bc92cb14741da852b12c7136c1bf496183e233824afc05f0415252e2b885f89117056c18d894a8eeb07bc4c5477384be25621adc9d1070627820adc15b0ee90bb619b888a845b117c053877282b7056c4d2835b12be08b417683b187ca2712176c3db1a1a0ec401382ed037616a42d185790ab6338c1fc833b13b50bb60f789b8845b25644af815b1a1a0d6c1d889a5037201a4297851d08d208b41768cfb13390bb60d483db131e10141f2899905da0ed41d9845f16fa224c1a2889492bf056c68689808763085c108898486b70c440adc35b12b21dd40ad8027134a0f6c4c989a9042e2dcc201804f0761056e1d9815a8ee70ed41d987728eeb256412f8968885b17c45ae43b1876616a42d285790ca201d4216813f09e60ec23b9c76d0eea0d043b9465587ae24d449b8b7b0c9e19542f8857916ba0cdc649495d87b62e024adc02f13890836208820c92530f944b647638332151c1718b8f17b50d6e3b1896506b6257a48cc3e512b917ce2f9891886b70d6c4d245f3873620721adc35b12c60e0c4b08069030605cc1d983b712ba24a40578d0e86b7013c17583b507660d6c4ad8355035e02dc494895d12c2007c190802f0ab217cc5d747639a3601a40c1817307660edc68b8cfb136202bc4f189d5137e24e419080a70ebe0e5c3b149e39a36345c4d889e306ba2774034818302e6271c05789410ec30c84053876093c7346c68b89b10706278c28e852b0766136c48c49e39a2e346c4d88cfb00d226940c1817307660edc0578d1f13c625044ee89c70706343a68fc3b3076e132c4da89b3135e0d741c189c98642241a4d8c9a513a634744e484cb1361347628e852b09b527264e98cfb13960d74034818302e60edc4e480af18c130ae19b808b1855345e67d89df139a01a40c18173076e275c0578d1693830f944e04d1b84c6256268cc411087530c62a18c309a2f24f44e080a706421d7c3b0c3b507660edc3b083410ec534560c9853f0776344e5e184d2806700cc2aa4d11866a245a687c0a706421d8a40cc06902e605e41d980cf029205741c1835f1031207e1d9881f0736246a686c3b3076e019420b830c9a17029c3894d09876e1f1419a87cc8123023c04885549a0f0ed41d9835a97bf037c5ef84989a0b09f413f824d1a0707441ea4c4f8126313a680c65f077933fe297851d08d12ffe5ff82e28cbf197c2324cfd8a5e14742374bff97fe17a267dc3b507661422241c48317711426062835482b714240ad83b099f3207c67bc399103133d60d981b103ed33c61d184930cea2f0c2674c1782d6305a312c2170c4933be1e4834a99b311e423e829e99af013c2018cd896fb2df466b4cdd84160f340ec4c4b989606ea649c04f00e52d760278b5c975f0f9401782f496bb100c17f400987ca00225adc405042a2eba4f3c3e7191127661f283fa939f130c64949c3816a16824c8c5650bc526360c58c5a8cef101421646538bda19da2cfc6410ca501462e6859e80631504171401183560144018801089470f44251478782261e1a4b3c25312cd260e2aa85808f470a1c14987a292ff132c24b400392fe000a009c04f07060c02001c0130006268c1ed892f004606ec2d085a90b46155c2b7855b132e26341f2802f07f2011419c82f488572e142154009805e00224bfc9a3000607c4497497b87ca251622f83f88c530114110cb1907f1004e001897b0c52004c110462992f6083c16c8003042225fa110c97b041e0b640018945042633ba009c31b0626004c677400986420bd2001c6290442268c1898991131a000c3148997064200245ae8b5a881717fc32340038c52259c0018221925e007c4a440038006))) (q (q (ReplayFast.packedGroup 6 0x2f421acc48906b1327e1ef81bc8caf101410a804d0cae01ca56bcabf15ba084c5974ab7956e084c56b4bd18a46146c5e842dd85ba1e6264bc5430cbd321e2df8c4e919f06c400e4795851a233a2edc2dd0f2a1e822e0c5db0b82313a268c54109a20b8a641c201189d3206093839b061931fe1cd8bbc98eb29fc2658a8298d315142314c67818603aa5e7cbcf077531960cc8547077e2e3c6034c5b8a8a1182624c4a109b530fe182832c986701dc0824c2596d234122eccb69021a16942ec8d02919b138409383a10711177e48785df18791ee63dc82851199194e24983a31725134632984d0806f00dc0e44c0d8752303233fc5350cfd16262c4864c901b0e644064bb783320efa063c0c7003925ce29f84ab12e50d660658358970f03a45db49e7819e099a37dc9e70df60a4c146874893cf1d6c38282850e9914be5c3804681930e9c4f340c78a6214bc06380c8984715141714c13818a03aa5fcc5ad09752e2604d832c91ff008c5c447b38f660a1c3df48e391c6334a3c0c199031a064c3c041cf839e326a408c811073623fa5c1c16d17052fa60e081fc80bb01f4058405b80ba016c0c24b55874a1d8a4d4cb55135200725e8c2610a15005e00b80ea82d705ac6324bc382ee0aa2056c16d0159273618a80b0927f0e6c0938b6a88270e9c4e6893e8413104c1044bb9836a06cc0db8c8697530c6c23549a981ca047a084c27d04f604240ec4595935216522e9c53f0ba52e0e0bd80b29703064c4a34b7d808a172e2b785ca96f7103421d4b69836606dc13d496d9786134232ac4570ca919160e5824d04f50b7616e8cce8c6b31d40e586348ba731542e945d9849a09f2286c24d184513560da81b312d9134626a850d09a10ee60c6870e83b7076c1dc406180c2082a27fc535032213fc3224597994e04942ec85968c8b0a4c32249e798ce13f24bec29312f9279629c8c2e93c704cc1d7839293c314fc1df49df84922dc2140c10d0501276e07d836c93af2f441de49d186760cd439949cd973e0eea4e4c53f10c5076e5cf81da938b00bc664894b0089270628d852909b526e629c83a30775238e149828511c515661d3876284eb03cc13a438d808a15a42ac435787260e3409b8356936f12ac1b745d38326174a4dac543077d1a2634484988ba7174c64c49b387ca31324bbc02f12ee33ca4d8c4ad051a134a064c0c9030913fe27f85e4935f15bc02245a5821a09fa214c4290b491a0e0938683190526b6011802d02bf32cc02241538546099a0a8c15102be054a4d4c5d104e9267648e88f5050e2372469c28b11a5210642782871081266639283350e41264e14a87be93231e3c42782851081263e0c8858c930b0eb42854983827a0aa2476c33711d926062b3804492ff14fc0c983be92f306644bc4795850e1e524bec19112f125ee5f483be815b05ec05649798a8e31245f84977963201124bac1a5173125ce68983be92e3072c60d45af8aee16ba4b7c337111125b604c823692d702644aec19d0165254e4c180e092a303d461743f987ce0fe20adc0bd02b519c633884ce8b6f08542db494f87b225fa4a2c3d71289251e29a8cf092870cdc6404941992e2cba49fc18d194924f629c8c7e8cdf0634337435b87360d6a49cc029037924de1eb897a926b065c612492b873e2fe22e7c53f0b9d080e10a82029253154c5cc41cf8212073a493c02312b912ee0f589e686a312ec1a849258316310a487c18d187d222e1d68c1290a70ebc6194773819e1dca101c04d080a080a13ac4ad04e9206623587c1863602c2245c5290a46122c5e3417582ea05b40ae41cf839e09fa3bac1f3193d1d960c881148cdf0e6c1dd465588a60f52312c18d0a8e316a2fcc5470cdd17de045833908860ca22aec51b0a46142a241c5510f69119e0ce8c6886b7049c0ed430d831a05320edc18d029d060e29f8c9082f30f642658ba919a1056e23a8244805714fc0c9855d194500362fb898f0a5e14741db8655005e056c0ed8021001a106c1eb8467133225ec22f864b121215bc19b8044801b056c32a81db0c4a17dc241802b12e200344d9402b83b6033c4c7818302e605e41ad80af00560c844c9830f02ba0c444a9830d13c900ae01583b7175e1d7c2ab80a70676190c4a183db07f10d6e1d983b706320c4c18d89e513a20d6c4e4415b931e195401786250bee120c1d983b702b6222c67f876512ee276c4a9802306320c4c4f289d106b60c845d7890f0bf20cec2b880448ecb056c32a86250bee26641eb898f12f6190c32685570b562ebc19087651286253c01181bb1a1a084c4a347658626264a32ac483131e0ecc1db89390caa056c493831b06320c4c67f893f127a24d449b845f06420e0c4874655890624e44c781db126e1d9449f8cff08be19523b2c31b062e0c44493893d103224d232ac937030605cc1db890906420cdc49a876d062602ba312c773019e076c3e08cfd0c4a1954498476190a60cd442d46558ee6044c4c546259a1226622fbc2610bee1dd44b545f783de07cc495435592120cdc3b64013870633bc009430d8292342a0edc0cf131e060c0b983b703b60c3418c830f13d617dc241831719fe02bc3128355128625bc4bb876512e1189606789eb1256249c49a8941127e24dc0d483db042e335c31245f7819e27ac18785f71256249c18b893f042e) (ReplayFast.packedGroup 6 0x9cc36f813d0dd20e6c1cc86af05721bb2139c395063909c616981b7036606d42a2819515da2b64566829b053a09c413987ac9a2f06cc0da867a83c31acc0d981b50cf60782687c53b19c10786359823f09aa078434f86a1066e1baa0f0c1b103662aec56681e115f11a7e359823f06761a7a686c93517221a7e19a869e9a170e9c5c8423f8142116c11f46238c462f32359c1b1036617740fb86b28bbb06c40d98ab0827b04f468544d9830e32b41d385dd0c6633f2153c199066a110c15344d789ae136429941e587ce0f6c0f283fa9a1706dc0da84f105512ffe0c581890d390a9e2a28bfe8447088c1534d0984c207f266bc4b319ad341e25c8c498a923122536c06f040229b2681c3951779340631b85ed181133f629c83ba970312b45c044cf895a0a1c2674cb3852232ca5c0c28d170133be31b83ba99d7138c5c94ce5852606446114cd78682276a3dacb5f13b115362a687b492f7064c4bd4343866a0d0a666c53f0cdd317607a876498a32b5455a821114e531161d38bbc81f7154c5b2405381f61592019c053006531060d48027009e3112215c02307be10ac0dd44138a72104a1f4c07d047500de1f48036985b064c4dc492b874e063429c892b18ba0eea1a1c443186103e62aa80f906860db2613c44f065509261248c7097b30f3c5ec4c15825a30525f6c3a50275103e1d3818d17491036206840f0a652f9e40d88f50ab2247a4b7c96f0e6d2d6e19b885486170274185449b89360f524f0c475048d1ef638f82870e351c0638087bc86170c2c19747c7866e1f1a4d2c55317d918160cb89e0867312ac07a83390886022c193860506d90a0626182808b6b16d45ad498d99d616a230ec0f30c3a09d2341c3a10d05181e1428be6863b17ac30383390886022c616808b067217ac2f4857f0cb602a4677806908360c721dac3b518a11f2e2a5843508d11ede23980bf19991e0e47187d289f314f42f385e90ce6196c67284d28923124421084f8877b14ec09383a113190e2e1de8c5d07151c0615f87b70e020aec3ce82bd0f0601bc4d287cd0f961f3c2a887d11916340a4d2ccd70f6e269438047cb8f6e1c043e587cd05761e744d2c2bd0f06309c67e47cb9a021edc38082bd0f060aec3ce806f03121f2c3e2808b0152340415e87830f6e1c040c4857d0c6227823e5c5531a021edc38082bd0f060aec3ce806f031214fc4f086310afa31043d3867d16ce1f2c20d8435073626943e84d0583ce07ac2694d018f6e1c0468087cd0aa60cdc681c6850f8934063db833b0e0133fe0e283508f6f1edc67ec2bf0fa11ede3db8cd785761e723dbccd70f9a109415e87830a6e2e743d3844505560e9c0b387b699af154c4ba4c6385222fc232fc4450a86012c19d865e89df0f7c27749c386b2273a122c19118c5030606082448bb703044e1824485bb176c16e49938522264a669c7d3051e2402277c027042e13ba11fc1b5047d31c625c827c8bb70b7c2ed422d87c208b46694c6f817e0d84239834a97270e9c0c68b92971f012c5c78c2298070e7c63846238c4618625e3cbc708dd04ee0c68c02826f04ec09b4b73860a2dca09bc13700392dce195832d0a4631ba277ccd716e513b627684ef07a93216227832e8c13026c19845b38c1217f223ec1ef127108162d98055040a04a42aa424588fa091262fc4030601307e00f804486df26d462f836e8b2b0e9c49a40b9817602e405e859494c3069460f448785b612e4299448594c20772153c2a71909120624384850a6511fe240847f0a65053e0c4806f029d08ce0498232896b12dc25a83d499e315445b2442f8a9e10bc25a849b09b533be221833908c517ee64985fb16b916262c480e0936f03d44db404b8a86012a266c53d0676012c31786310ce6196c2668ce58a261192025c19706760efa024c29317e1000602580010091338e57e8b0109ee2c0a11fc1b3047d33860ca8b4e951b124c54644a3894610ea667c4930eb926960c4806f0d05038e207843a801b00344d240dd8a9e11ba002c0e3000a037264bc543031a3402634c5430a72240a1f5c3a507d5191653f821115b905861cb81608b4b12f43224275851a09d2286c4bd0a190d4626185a4820f041c1a840f181e603c262dcc9713692f262828266969b0a3c14887ce95bf2d345e48adf04222a02415c80b073623ca038c82b105d003e0a480e1001e01c2623c287107d21160938125108919863308c2297eb150c5fa84629593288c57f81eb15912f461ed802f02bd209e4148831050e209a3c2c8290f0a0a4c4184bc9969a084c56f4875965e28c40f88ac090570cd441546618cc2316a24fcc090cc231a2244c059188d01f603e80b087d70e5c3f0427b911a0cd4443410985220a2c43a407d80fa04220ebc3190a15042618d84890386028c291851b0a520c6428582bf04ae098c24f84a1021209ec5c18bd117921972084c52903660fac22a810903ad07661f581d8935b078c4d64b8b88be28c2558cccf19c22e2c5584ce183e2078c5674a0b945e07bc5054cd388e61262668ca311416084c50f4bd196022b245118ab503c62f42667ca1d141607845114cc79642084c56c4cb387ea13420edc18d03b532960f8815e8d771aec35c8bd70d4d328e5de884e8f5f0a1c3d74bd1805a0f7c0afc02302bd031e0db80c6891302c40fe87c10632)) (q (ReplayFast.packedGroup 6 0x13bc64e40ad986602b22d9ca8315860844570458183621a9a244c3db004612220f5c1eb0b0112260f88976836700840d9433d86420cf42d984888d6707b457c46b186422d742d9833c8d5f1e245eb877c8d4f06844d4422184420002352c017123117fe0b7812e89e32f8404b80951351134e29e84d289b70e9c40641dd97ba136c25c81dc827313c44c1413584a60aa409c8135119d0c1e183832e89af145c2ff41d58aa2135a01cc03903a91a8e0ce815c85b30b640b786a286af0d5c1a946a380c20f34242423f847e136a25fc549090d0ed61da84bf07a917362e689048d431d4c3b782870e951a36346839707321dc234fc1930df91a761d18ba48d370cd43af4179804205e2260c8f50f9a0a1446e44bd92420e9c40e42a58746208a106c4c1097a0f52031c2a500c60832348c171030202ca332c8a3050a1eaa234c51f0a6211a2314c4b509b5183e09284128bbb270465e45cd91ae0a343e145c98a42145c26d4581805a0f9c3144533847e2702276c56f0001030e061801c89cb1cc439682870e710e4609b839088db238c3d9878286b723bc14288da86932adc586430d87c224e2150c44b08d903862768392802702fc0a480250026160407040c182de30a2008c4e5031a19d43158621172e0bac09383890c5a163c2eb862f0ba20b4429f835b061a0a8414f8cd9009e035c06880f106922dac30780110b9a3264060403b90820a444694039807600e40c2452b83e624ca26bc4b909b5003600684d6881b0034206405b801a016a240c00d090111fe006847e890b00342424487801a121a273c00d09cd14960068532830b00340c244ef8eea282a0bfc3d902fe125a0a0c0bb02820382257c065181d0ece1e282fe868b0f2417f4173868a12bc1b6400d926200340b983b313420c6418b830f0a5613bc292452b821e2592277c173131607b401183e1037a16a42b78cb719ce256c4a689bd09de26ea0b9c17312d114964ee89d312aa13bc4f4451d814e0a6a0bfc5c90cc905ce0bf81730a3a1dcc348451d801a3472236c43108d9004e2f8860b0025142e1098676876700341d943b7852233a21d9c3b3072a149428e850b06220eda1d9c52b07661a6c40f43b3872e0ecc231c3a5074620821dbc52b08c6177434e86a10d3e0e7c1db469d93a60d7434e43b787660edc1d288148d430c84350835d138d1a764e58cfb0d391a864e3869d19f626fa34fc3b3076e0e5c40a45dd8bba275467d89dd0d3b0d8c4ac45dd86ba2772231c41b0a560ecc1db869b103e10d4231881310360cd4221849f057e20aa231c52b0d36207c21a841b07660e6c0c685dd122e150c5fd83b3076e241c221854308c51a6e29583b3074e33da295c00d0a551a4608f8bba8a5714ac074826312c91a363b583a30eed17761d983b71a22241a2e0c0f512f5127e0cc849e8b2f12cc4ed449d88620f52219c3b300fa12842a484e90a1614cc1dec433096908fe24e83d4836b33240f987b48367044c3db40198bba00620d3c2310a2230da0b3c53b169e17ac09ec633074e2f6a00cccf5003104ae222842502cd04a60ca85c11811014e0378b568033006409581290d8d006602986b103c206dc0d981b50cf61ad400c86a705661adc1008ac715a609ac56a40198cf61ad409586c700a61ac434881e1036e00640d981b5027e01bc040813d05561adc1008a6f14d609ac538412b80a61ac434881e1003206d415a82cb0d6e020453686a682531a44352818f047e014c35881e101121a3416a81b1034e06d41de86a7057a0acc35c86b71a1e08042f585e5143e2b6455981690b76029c01f8041025604a410d85610b52327a1dec691031e08fc02986b103c2022416a806f027a0aac2cb86b6827b04fc27986b9059a0ef409e86be80a70784348808905aa0b1c16482bb05621a9c36386b90d6e2ffc49281250bc6014c352823f0ac9014e0f082d50cf60de435a80530d791a6627489848d2b065c05445c18bd618cc025414f8b1e053a2dec2010b82329a099c3af02661a5220bc06f0b7904be097815c80cb019420b820a8d2b06745b6468f813e00721ffc1970ca50ff619d819717190d2e05f834a815f01dc05743c187fe0f041fe46238c46335a33fc54f16cd13e61fa84f88cf706dc0d98bc48bff148c23740c9831a0322209c18d082517e60ca82e28b9f06645c7447d8a8e2eda1e9c3db08f90c762a38c688447017c111430b88a60c2a007c025001d0ae60c689d6819314e406440f1835e03c214ec18718190a6e0f88bd08503061c33f4273998e2aea138c09b065d08fe0db81b301e603d435a82810d7908e62ff8488846f071c1fa85ce83c31acc0f084d50d3e0a7419b8d170d41078635981e1036e06cc0da84d5047219ec11b8529087a146c29186a1010605dc0b78bb905522e640d881b50d3a066411f869515b22aec109849e847f1a7434d869905921a8c11f82c70d1d08fe271819905a6049448783a70c5617e42eb856504da0a7a0f0c23f0146078435981b3036a19ec67a86b9036200641e981b5057a0aec15f80810d6210ec56f423f832e028c0f086b3047e06cc0da854705360ae46868c0704e608e411b8529087a020c5dc82710db90ae668b8cf50d850a6e359829b036e06cc0da82390cf608dc2918bc30dc10a7611f81b3036a19ec375429b8a8e065c11f8b91180e) (ReplayFast.packedGroup 6 0x1fc422984570a3614a4355823e8aeb15d43fd8ca90b0115d628d897d12ea1fba232c1930a8610f435686a90676012c618862b0c6218dc2df86030afa196c23283d70d4e03dc3f4845b0fe230ac4a185f718ae010402789d90aea01d207bc3d70676064c16a80890cd22e9c34a80ab005a0f9c202801f009a0fec32185ad0aaa081464480f70b311a9e318857d00862e5434387e908b61fc234dc8190e1614fc3028c2b0c56010c2df87d518aa08ca331c32b060a1fdc18887f30c121c2c19d87f9197a1f2c3fd87fd09c20ffa314c2ab0fd911fe23f86288c1b1fdc1cb87f28b8f11143f4455f8a862722112c2251a310f2e1ee85c70abe02d432883cb0cc6109c1f884948a5f124c4b689b88377009c0dd4385804614ba181c409070a0d2c3068302882b29a44f781f114fd082e20a820a83af0c6c0eb405f80be2442347cb1f157628a414d8b048b0331943f7423b92f22212111c523044608ea234c03910321e221f5c02117650e36174802f071906861ee83d7166100e63bc803881871a6c3f240c193862dc201cc37d034200e40598095012e160201cc16b03422e6c23480c105ae02cc04b89750a2e146415f80b10d8600e4558806910320c4c18c839306f20aac1f540c188d2068405980c102d62e6c3488b83012a025c061827900722ac435d86a68a5b0e941d187fc882723e4470828712410fae1f584130a5a1a3c4228bec8827104c42287dc8bfb15a42fe47af97ae1f8a312c31306590ed6475833511e90dd61da83748a430e6c31243ed92f21fba13cc27904fa0fb45f5440d8a42145c206479592962eba38ec539077d136e26d88108c8b191455f42ed85da1cea35ec1cb18f908ae0cc822a8d3f1af419d88ec8457065c34f4229845608a40fe47158f5e1eea21cc77509260d52115c439058e0ac411484ef0456106c38e83170d6a135228ec51d163913563d98b1c88ab1c541aa435b8f2a0d6a11ac4d508a901e604f832c80cf01e403341b782ee08d2061c1b701851bc600c88190de11b3e00c88190d9d10ce1d68432901b118c67c443f887e110431c469b873621821aac35506761a6a3cac2930f29199633288b2901327444b747158b1a0ea43ba458d8e2a0cec2c687148f33299c5498361151d19563f787f90b9e1c2a1f7c9790f310f560e58350876b14641da420d841a0f5432a81d107dd0ee60cb83b88fc3202440e828710151f7e08087db841a3092145c29105161d220ecc33303b1147653e8b29157a28b428e8b088fb327fc5318aa7153a147454b47b3945a029c53e4751964a2a941b08b2c8def188c1984307803a188c18346bd8dee1d621f5c3eb0d791ad635a86bc897b219c1d387e4879f12f4152c3a505490766196832b013e0762070cbb50a120f3c07045af8b5e332a388cabd165207c451646f7866a0cec3a8468f8a7e14e42a189228c470274347458d866a1c42296c7d90fbe1f8431187da876b1484294852d0769152e2c688ef052a1eca1dbc3b70a95014e0cb8052823721dc44782871101016e08d805b010106ce26583d903651ade35b86f68fcf237c14288f68f8f0a3414988d08f871dfc14287ea8f7b25e441447b78e160cdc3f847b594c6029c550471d8e121ca4064871c8e0b25e43984135826a0b322eec5dd169a1c0414a88f6890312041a946b78e0a0a3c35b47058dfa0a4438247b38b1a1eea215c403085510a621481ba8213042441347ab874a24d23d0c7bd0e4d1e6e22386808f131e6c3cf46b395761acc51446f78dee1c9c149871e8f0b2eb457c4061813201823c1c65506551df619d872687a30f4421d47758eea0cd419d87688a03140457f46ff8dfe0cec3e3477b88be2caa278c991066a13c20abc45f155105560ab81548eef270c1bf47758ef60cdc489450188be2c020c2c3250ac905560aa8184881b1034280843a8e07216c19d872283cb07941ed8c4a8dff1c0c19a86fe8edf1dbc39a47738a9218a2375c7730f1e1bac42747739326334a3b8cc0f05991dbe19d888c8ccf1c5c19d882e89e31e2c41e82851095126e66280730aee199a144c4f10936234414487008e2b205c19b87148ebf26645ad833b13311bb632a833088ab115411e46eb8526218a361c0950d851ba639a8337110d0b662a7846f1032006422541b386c206ca019c2e9006508d611a82d8828300940a0450b87be142a267c541099d02be04a80ae8bb3130c2ec4681831a1a02370c101170d1b7e29f883a893b1b7c24e4063844a018a36fc8190031135626a80188dbb0bac620461d85a61872102c1ad040902e616980b88d8f14f45fb45b5842a16d2248c53d09211b0e5b48c9a8d6f0a543ad444d889a1e122dbc4750b6d0ede1db88d1051623da209c85f08261f72082c27d16d204122eec85d109a0a4c3c6458d85220a3c3e4454b90ba311c42644f18d6e1e32273cc930af62de224dc28f05061ec2234ccf5034213c2217ccf5085e33d42a5846919722f642ee84e7093500461cd8010876b0ed42924533851e25e225bc0e70039106607a858c81cb039400e410982122214141887a862b0c5420c444d889a221414787a0889b0a4414a8798885f10bc25b8c488897112c22685328d7f32c4421813888c70e5c231401386be004a35ecca10fb91ae629c8bb08d4701ec60b86a28d6f2134142883e8d6b0e941d187e689df)))) (q (q (q (ReplayFast.packedGroup 6 0x54c1284205809e007c05381d5130107b60bb816f02b9078e65d812e83ab17c42ab802f06420ecc17a410b82160dd20c0c69103aa098c18989ab0a4e14c40c0851f03ae0c644d38997065e267c27b877483ab14c428f846e839f017411441c9862e11aa0e3c443066a127a0d1c4730761060e1d386b8823b0f8401181ed0379040e4ec8cf3175e332419c8ce680b7047401c805a81f315e45bf40f789c6103a077c45f085502e601681e3070902a61ef84288143009c44e81ba80eb332c2bd8676808f02fc01083e50aae182c21f8639175e0d2c17d8091064d01060938bca806f01043bf80390e1600dc102833b0ff100de2c080410efe00dc65f87f8806f160401b80410a9a1dfa01bc0750fd61ff4020877f00721c2c0cb89b50c6e17b431585bf0a8602e43fa84c306a2011c0e28037015225c428985f6806f1ff403a87eb00821dfc05c87f513be1fb4271854300721c2c0cb89b50c6e17b402381a316e2090416d80370ff618ac2eb87d5172a02ac3f487f101420a7c0908102817300dc3fd84ab0ffa00dc3fd80410efe00e438580b90faa0fd426684930fe502e603a87eb0ffa01043bf80390e16065c4da862b0a861604054c2ab0c6a02a43f640758ffa00dc3fd80410efe00e43858197136a18bc33980750fe502a62e38cc080eb01043bf80390e16065c2498653099e138c31487ee806f01043bf80390e16065c4da86370bda150c01b8ce10fdd00de15f80410efe00e43858197136a18ac31086370bda00dc3f587fd05561fb427180410efe1ff416986210a861fb41bd87f5096618f422284430fd21fc419982f9060a1fdc44b8c14806f01043bf80370906011a01bc0410efe00dc25f84eb09d21fcc3f687f7072e2f341bd87f4808f1fbc020877f00721c2c68787fc808300dc02380410ff601d425c8c6d015101d607b87f900ea1c2c19d810f0fd602e43f787c312f102e602380410ff603dc3fc80750e160cec07787fd0a72064c087803706ee1fd425989b50c5e18ac2e880a905ce05bc11e81c519560aac0c187ed192a1fc2054c19301ee1fe403a870b067626d4318865b0afa18ac2df86370082011c0ef80ef0ffa14e435686a90fd2111405c865e808303dc3fc80750e160cec02380410ba61faa020c04701ee1fe403a870b067625fc31b85ed19ca1fbc318857d0c5616fc0c982690c6a1fa407c8445174e19a4044865f008212ec2d780a880eb011c3558075038e1fec0e481a512ea174c28c87eb015e073a0e4c075038e07243fd41c799521fbc07787fd17ca1fca023c7d5008e1fbc147807512f1011e3ea80f70ff203bc3fe8539032600dc02381c70e160cec02181d50fe202841978b5105f21fdc44b84e10716058c1fe41d581de1ff429c8c2a838f2e74023c23f0ff61f5407b87f903261fa4121870b00ea07543f58047038e26d431785d119560ddc3fa41d58aa203bc3fe8037090e075426e848d127a1fca121c0f70ff203bc3fe8c530fe501d607b8074847f03bc3fe80f70ff21f541fa8193052a14bc3f940f7806e03dc06e87fa83071af422c87c305561fba07bc20510321c2c22e80ef0ffa14e40c9803701ee1fd407a84ab077e18ac11f87d503060a4c14687ef0fd624a431a82ab02de1fa43f68cc108920cc43f8418381ea08fc29c8193077e18bc30d89b70ce600ac255895112e617040c1894700820f6467980bf0b1108fe021829513c9081640c8037040903de07787fd01ee130c3f58b810fe503de07b8819006e0724102c6630f6d07264be87ee81ef00dc16b85530a4a137407787fd0326194c3f940ef821e03bc07b82bf0fde11f431b85ed0a661f540e487f90caa33943e18d070ff507260e4842f0ff5072607780f7057e1fbc23e86370bda151c38582930bf103e65a987e881ef1c2c01b833b0f961fe2077c8190ff2150c0c980ef077e18dc2f682bf0fde03dc02487fa81ef1fbc08783ed1a0e1f0a077c81900eb1fe401b83350cc61fc2023c10f0f8632a43f74037808e00dc1be87fa806f011c03a80390f6e1fc4385808b032e15d401b80a8808f011c3bf40b981ee330a023c04708961fea023c0470ff2113c22884570fe21a6c3f44047847e1c2c025833b0c62011c2be803718ad02ae2a1833517f61b1a03ac31f089e1fe403a833b015501d603a804701571c2c01c823f0efd01d63fd80750e1600e4225877e80eb1fec3fc846506fa1dfa023c047031e1fc422d87e90112113c3fc853d087a1ab4354897f1862197c3158631172a0fc42df857d174e19a434a80ab009a101400f802d00ea16d42b985ad0aaa08140e482430c39011e3f8845b0fd2022402385750d29011e3bf87f108b61fa4044844f0ff214f421e8529032e0de43fa86050cbe18bc3158631172a0fc430d85bf0afa19a405581c5005a007c0238c1b0ace1fac2ab82f5096100de0cb85750d0e007c045853f087a1ab43548605128618ac02785bf0c060ca401780f90efe25f402187ef00ea15cc2d6855501de00dc14680b912f500de3ea843d0fd600dc31a85f78cd21fa207cc6050c5e186c027801f0d5a1aa41bc87f50fe612ac03a80f90ae515d62be86310c09115e40c844f0f6d112e355845708961fe222bc4c508ca08fc385445384c21aca11fc57510321fe419a87f1013629843f7823f0ff60a4c3b18c3f0c1908fe40c87f9066a) (ReplayFast.packedGroup 6 0x22fc2a280390f4e06440f082e30bce17ac2c5863306ee22ec62e8763019e0e5435188030ab219bc46181a3117902560158819117e151401c87a70322230414982e30bd618cc19488b70136119c61f8803199a22f2047c41b012900ae0f0802b03d600e43808ca9115e026440c88f50326081c11088eb076a0d0c4da84250c5e18b447c861b0b1e341c46880390e0203cc169881911ea064c1a1842511f2068c479841f0846150c37286e306ee2574478880b105612c42cb8173024e24fc17882ef068e16740a6808f01ae1582110c45b0c11081e01581eb1952081a0fcc42517e900ae0158819173a011e45f82bb10da0af415f880311860aac21280c9114d00ae45781f911e200ac4268c8d044100ae40c88f501321b9437184c500721c0405181df008e00ac64683b48057064c07a84ab0a7a26d41b78c2f0c5e18ac01786730c0600aa023c0610396169411a402b81ea12ac0c9836f005614f464889730b8230bc23983f30042011c4c04221903223d4475803904421c020fcc039103223d464688eb0e0207e44268221832602aa103c05d110107e664680390e0220641ea83b50ba623420f5c8f7173a23020eec75103ba2a8c1ae8aaa83d32cfc59d8205166d079e4b08023131907763a8835f06c62c9a0edcaab09962a9a001c00305e906de0018480835b000c2064155800605520d1c00308650036001800c82f7000c2924179824e14820bbc80d07360e941d3891a82a30e9c0c6890f173e2ff209ac1910c0d0416518811315510256316858f0c56175c5fe8c1d187901960328ac903e6079c5674065943a28bc0f48ac880a31f8c037882e808b01ec0a88007036232bc12f822704a605dc0bd80cd06320114130809b012a00e440c8037026a01445df810508d20b7413d80d915350146113831306320cfc0328050826b089c0e18261012e02640bd8c7103f606dc0ee85c90a9204d20a8c007036232bc12f822704a60c640228261163a054403d831300ca057e5df8c4882a301ec12f8227036232bc1298319000e011458e8261012a00e41898065177e041416e8af880cb0b346078896808b05dc0bd80cd067e02540b78069057e0b9c4ba82bd0556146428b8313020a0e4c44b8051008a2cf2028c03701362064034846904f603641b381510b261852022c037007201140928037047e076a022c79710e60a3443f4007814602641078045036232bc032815f02f605bc125827904be077c0bd80a30132083c02281b1195e01940af824b18e209a4130800700b2014451783e51449016658f83e516090146051805116622a9c5858aef0042056c0178b7c80a300e440c83e5161a2bd45878a9d08be044c26587d2800f01642008051035e0f0c5758aef15da001c510405180a205e45188a29144a28cc51081a1126e0ba431d417983462c845828af916462a840d0817880a32cbc5988339154e2c2c57781a102b60ba402841a3834606841ec8b328347001c5868af5153a117c0898220800f001c5808b33155205e608984cb07d5001e22f894512ee190c01080b51556001c54c405992be02dc02c415f8006098405b816f02ee070c0db848503be0f8c12f825300b301645188a2f145228945198a21143e068420282e9126e06bc31d405980b22c7c5908b0515f22bb45918ae315b2068420282e90c760dea02cc3130632057c58a8aa716162b7402c8021035a0e320afc15f08be2d2c3bd8b0116662aa4586836302f1057e0d1815f15aa2bd419e8af683472ccc5548b0d07b20cc20afc1a1128a088432181130aae2a7c0048a9c80cb011410781fb0385018603087c70f620a1c38040618fce1f3a022c04500d2018455d8ac1157e117c04a8099012e083c12281ff01362064139821903f216e441a8c8710a901860d181a9012a026404b820f008a0914030840100ca081c0ff809b1032057c4968a31145e28a4513845f05d60a8c1398a2103f2287441a885507ce0fe462783230c86191c2e186390ca211ec23b84270a7214520d1c3df07b62cba0afc20f008a01841e6816f02be07ac0d1802d04d62b420d1c1a302bd07ae10780a303d609cc4d68acc83d7008c051845f03d612241078acb04e701841e6816f04d707f418f415f812a026404b820f008a09140af802f161509160ef8cdd1561057e051815e8347028c6524045814609cc6688ad7069200bc0d1802303e21224022845f0ace155c0048313162d068e1a4827315ae028c5608ab308be0cf41898ab88303169c32081a282fb09143b2417180d61552097c35b0e2a1f22001c9891346000c4c382570006261c12a895719aa266c4d583d90996068c33685ab07a6259a001c00303d2071416d826b025e06044a481fb125e2e8466f871a825f000c1358957000607a40e2817d02e20b6c0fd892f023e1e1a00dc0bd01b5005600d801501ce04ba1bdc4cb03e627621baca81014e2c821a5c45f014e139a153c7cd0f8a0a9c3804339966211d45774331804225da194c33512fd08160178204864f02f423a8bde863f2e6c5f5405b8302016a17dc67b0fbd01061cf80408417082c61042f983321e0401c83b885eb113c2a7847e84e30c1413842d78f320b5c555835f15210b5e1ae836314c9094652d8a0915560d74503412b8a6e04aa121ca2f014e2c7a11fc0370a5a0e9c448423d86aa0e8c3ba415384ce)) (q (ReplayFast.packedGroup 6 0x248a06ac02501aa05c20a6c77b1651050e57c8b1f14522c8c0d98b1a827f0114059413594a20c84524400b842e002a08bc7a10516045a070c0e1071d045e393875b05061d3207cc009064208e42fa400b814e0f7c0dd88ff0b52002c07c4067886e045c03382d9026a07dc0e8837f16e2093424e846a826b019c16c8253022903ce5508a2916462c7c582811300420f645d940678566019c16c80fb103208ac235841b0df604d41658459025e0cdc5918b1f099604fc07985cd09c61a7403040f385b203ec40c86fb066e3192033c2d901f6206423586fb026a0064079812f056630ec033868b096e11ac40c801906220c5c18d85ff190903ce19b8b23163e132c15980f305ba30ec56c8201027f1ee447341359a12045e16c846b01ea135c188837f01820c5c60c411596e20dfa07ac2bd0cb903ce33287a30f4903760928201034d02ee2888230814b2b9c54982111589026658f81f31451025663288828107206400c8306805b1ce4016872c805300a418685a90b0e1684305822d18de0e845b7407795f22a8402c8a29160a0bdc4a58932808f066c46a815c805b1be401680470c5e01dc15f873a80ef1a0402ac2bd006d011e256828d01e614fc2c585d10ce6045c13b8d05038a07ec38b402d895a0a34079853f03261cc4023805500ee162c2e88673026a045413a8277099e26c4682802d004211d41b183d9093226bc33540778e62179c0244055851a1d8a023c28d032612b44a38734807f0554166403d93820372002c13f0009000e01e80470f4e00fc03b88af050a227c68388c300561d0468785eb0c66000c0c7871c8007011c3d3803d00561d040f08055115e0a14147889f10660cec19b8095117e22dc2188003041901560158741008e1e9c0c7803d03c2154402a403f80561d0402387a7031e00f40f0803f115e154457c805586760cdc45f88b7012a113c20d8431086a12d4461817b09ba060c5b28802807f00ac3a080470f4e063c17085e50b76179c2c585e3059e1b5436b8547013222ec07a8c5d0106263c3b18979004221b401f80a5014e02542b2841b028602ec10d805512a502661bb803c812b00f4015874106760cdc45f867f116d020e0158741045204a423588be808f0df401ec03d010622bc2a9804700561d0434288b7066e2be2041c04700562fc42f586330e82065401e88c101060cdc45b844f0cea0e5423787cb18f2230c1cc88bc810725e4023c03d118200ac3a0804700ee22bc14982870f4e227c3708803066e22dc22787cb188a230a03bc03d08ba1b5436b802b0e82154c15f8b650556230c40188a70d0201dc037844680ef0afc15588c30c1e229a023c077008e1e9a03bc03d118207841498295051a22bc419889f0aa624a4150816d0fb5011e01e8047197e22ba023c8c10a7e00f40158741050e227c21b86e110da200c20b806f02f2020c04588bd17de22da01ec02b0e8222fc0238129115d00ae02e8077005600f4419881910b600e43c68191181217ac3198545012a1d841df4095813225743ee867d0cde216201ec14d007200ac01e81990a8a05ac2f58633012a054c0b486811185054e015803d012a00e40a6816b0bd618cc0cc8545077e0cd4340890c812b05340158095007a05cc0be809902a631920bec8c3116e10940e34173829a00f4015809b02e625744014173807205ac0cc854502d105ae2a28b4905ca1f420b4c5eb0c660eec04c895d0cfa05da0a9c33512ba204a0a6c1690ef2054c01581e100ee00f40cc8335029a151416f80390346341c1448c230bd618cc64688130cde241a0a6c14d012905a6632802a82a71de401c802b00ee206404a803d09e60b7c2ee819917e2179c33985e90cb605a41fa81530bd618cc2d885451966134c2468513094e12a4230841b0846107c2ae8609054e05ac19486e682d71a240d481ab03e905a601582df007201dc2ee803d0ec625e42f9833500fa09c44854153805601dc1ca82df007217743b140ad800e02ca01ec819005600e43e6828f12f200ac40c81e1117e00f404c80390f9a0a3c16f895d17cd00f640c80390f9a0a3c01e88dd015a00e440c87cd051e2fc42f386730ba2162c2a3813506ee247464c84ad1a0902b601c88190f9a03cc5f885e70c3617ac2a3809903220b3c48a876302fa12c46468909064a05a44ae8143103500f601c88190f9a0a3c5f885eb0c66151c04c8763191a24244ae881b0cde245c03e839509d20c2440c809912ba206c0568bf10bce186c2c585e300721f3425f891d02a6245401e801d069e0e4201ec1d30079054e0c882cf01ea31744db814303090256015807710da20b401c879d051e2064646827b12f101de68480b103c200ac04a805d019601da066c17715f9032e12f81fc80ef00e44b581fb039631940e682df03be2064066815303d62c0c54d8a2300ee008400e80cb15f6093c166825309e608b455a415397e60a8c22c40cd92d607ec0e58c65039a05ac5c180cd06260cca066c06905be00e43c0881904f601dc00e80cd03d60b840a985e5059a16ec133817307d107ae16f84c1066a1f1414288d882a701a417085e5044616ec154815302e707fc0dc8218812b025402e886c812b02540a6c819117e00e43d3802b03c20534142889f0972341c056827d118609241208425114e13640e3880308ce22da0a6c02b1032) (ReplayFast.packedGroup 6 0xdfa02ac09511360afc02a40959132025401b805500821e7c0c985390d020e9c315862d0bae163c32c80fb024a138c6568ceb01922ff461e829d0cf211d424b859f16ed0256678805591062ef402a82cb11360e8c4464055806e01541d2888c80ab2ef44414041911a00e439b81970082226c4dc86370bda343c0868882808300e402a88090d9e0b2c01b8041112a0c144458079026d0106446803900aa202439b833701d6049c024889306820e9436f84ab02c218bc315861b0b7e1884646836d070e010443781650c0202ea02ac09500aa041c44d82bf0129041e48786370bda24940838882821b0af40838036809301241bc879e809304440c98377113204ac0868809111a04bc33a86370bda012415e8882825f0e8c1cb889b186a2252086c12b0e6e0ddc44c819312fe18c42be810d105e0a540218c7b191d04361bb889912fe18ac2df897d110604ac39b819302220b1444d8135111a2e044a38879094a144c086827f07aa0714097413586ee22644be8883022225fc31585bf021e0a3443c8b6516e20f5428b886f026a22244298776826b33fc119412b8ef2044601b8111113604ac441813510f20a142ac4135822204ac4ef82cc825f19a4437412b911a00dc088889b074e061c61680d90c5a163c5e980fa822300dc088888d16aa2f54142887d13be21e2088c2bf1105041e36886cd0f3603ee155887c81d70df444c401d80320c44196832b0f060274294851b003201e400e810712c60cb40b78079135101b61828b88804b0e9c3cd806f17f9006e2358435062e00f440c801904a6006c07d8553187232fc5e3837f09162cb41a68176803710dc1298af301d611ac12f803d03860c5c21881231752077c1888111184e10d401280210226006c54a8a8915161e54673402594be04d409780470ee205da00dc02503be206405381130df613943508001008e159c2b682cd0b0a303c00d846300da2d0c0ea8b448247176417d837e82232a1c0f48a4081c300e400c837901c1040e2958b1919e500a61ae80288107113c04140ff81fe047a07ac3d906f503ae12f8261155501d610a8074818f11e418140c3860a0762034c32f0a46306202fc05f01e9014e029890f02c6053c316405f8186219c08187e50222017c43188190e4e20c40378c8b0245017e061886702061f9408888310a7212f40c680eb084a1df419a81a510ae02bc5cd809b1746017c41b806902561a0c424886104e20c1409c8079018d044615d80f590a2040c07a80c3828e04442af886302061f940c6815b072a030c6088857066a0efc0a9863682b7051c088855f10c6040c3f2818d19de054e2f68c0b055e21420a3c1110abe218c08187e5031a2124092885d074a051c4188c050e4e00e43c880d9179d051e08187e510ba0e940888863028e1c9c2e286370bda0b0c6038850828f217442481030fca00e4161879117aa21420a1c33b00ad044616488190e4e040c3f2883100de300442b8c570afa17a460382bf10a1040e08882bd02062142091c61710ad0446165886682072f9442e40f5897a2ef2079c92518b20a72075c18d074e10940fc8511081d02b605680b081bf29dc4f78a7f14ea2a0c20a83d919e62d7c00440dd83b2019206dcb4f1812054a069c549077a1a62062c5bf0bae037205ac12f066a11b2048c16b0c71023e40481d900ca199a042c0c9074e023c34040778b1a036437f405983020c3202bc0b500b22a8402b81df15f201dc0a1809080b3032c02bc0c501e60164062826115422c7c55d83db03521acc5148b05005e0ba401080b5067e26544b0868f03ce16842d485a3031e034c08885570ade156c2aa8103010a015c027859a818b2c7c02c80b5067e28a406780c504be2aec359802307b62be4582809916460da4676861306d618bc0da86051389026626589b280b3036c5508b1f01be099457c80591646096404c84cb02fe11d457640df81b62a8458f80b5018a2aec57c80df164633b41b8837306f20ddc12e827d01ea03aa06fc3db024628a206dca2901b6044c57c40db816a28a401080db0b0a051c06f80bd15da210c35983790f19051e06d8585145200840a3825b01be02f45764147819e03ca0a1c36b108503ce5918af9163e026426580f281b715b45148b0515f214ac58f40b5816a036c58f8b2315760f845148af9024704742d1855b06f62c1206dc0db04be2a8206dc143016b2c6c51480db15f202d41328aa106be2c7418c8317061e026453c8b21162201dc582804f068224cc2fe8c5e816b2c6c05a8aa114522aec01186b315f22c7c582825d15da17bc4d9814703cd02d65148abb00461acc57c8113163e0f4c2d4856f0169036e2298b1b1452036c5508af9163e2c141328abb03fa008c1ed812304ba217457681e7037a051e14685da824728a401184c51365036e58d80bf1452008457c811301be160c2b480b4812302440fe40b599ce2c12048ca2915da2c7c0488b050a56159c05a815b02e10246576826d04de02f40d781df163e28a40898021132a033c03b8b0505d214ac01785670ada15542ab85850baa2ebc06f80db0122048c0a3835f163a0c641878a79009e2c420a3c36d0c32187c30885990316051c14b84cb06c905c61308b2282d7129c26f848f0a6a18f43384169875e04e415b84ae82bb13dc552408b811615920a9c5410a76))) (q (q (ReplayFast.packedGroup 6 0xc440e7803d184e018c02d823f0dd20bb42498033168e07bc562405b80b616ca031c31700be3184152871080b7132c3224033862e08fc5498b4716862b145a283db0066004a02cc317039e0c6c188805900b62cd45728b39168203e451e405b98a208fa02cc04f0f820c4400c822500c600f4208831700b203840664059802e304c085837e809f099c0278bc9001b073c0d6800d0945013e26b831b03fa13bc3e08317062210d428e86b513c605d43468b8700ce1e1201ac3d716b202a2019c02f03ce1b74050810f016e2dd2018c05b0d4900a60268c6b0405009e0748046802728cc0138317002627fc1b18a2c80270c6c01389eb00d20f840de85a10be200c418b831100da00a402780131412281c5028a010706022a009c04f05d60f840de85a90b0e16842f881a90282004c51e893b148a294c52b8321017e2dbc02c80c705fe15540198145098e132420380350f59004e0098a2a805329345018029149501b618d802700d200c418b8311144e2894027833f13d60f840de85a70c8216a42c385a10be201b451e893b1412294c0a0832105fe0bf41e4840708120e2424b85e1098e132431f406d93fe013c4f583e1037a16a431385790b0e16842f88149001e099c1ac838105fa0eac27a8c2a80d3009c01883111422286c0278a19062e285c4fe83630622284450983d9141a132c50783e500d2102c1fd406987ca0c841a2817e804f00c418b8311004e283450c8a0f1426284450d8a1709960f641f2804f06420fec32185570be20bcc17e836b07020e0c2848a14804f00c418b8311004e01a451a8a3f147a28dc51c83e5009e0c842f785a10aae17c417982fd06d60e041c18509147501a60188317062228cc01383e1037a16842d385f10c8201a45238a451486132c0278c4d078a0f1c180894f073a1252034c02707c206f42d085f10aae02645278a5d14aa013c19082ff05fa0f141c0838305e629641b5850880630c4418d89f713f627b44f889f507c227e426589f30642158c04c402b8a96212a00acb85037d0046015891f00da206c008876d010a0104037803111ea05e448b80150de212840698c48805701b440d84f300d201ea00ac06d103600443b686ef0de600541d38025177a23a415588f4802b2474036881b00221db4042804100de062448f8015057e23d42a08ce10bd616442bf802b18ae245c484888b0242052c06788d4802b247c15f801511e9021604282bb11e9021607584f300da01a440d402b80da206c1cd802a80db015c07d8031002223d41aa8bbd072a0e64036407b91ea00c615f891f057a206c008876d0dde1bcc01282ab11d1005648e87cd05261f34008876d032a247401885eb0c6625fc3b18355072a0054036cb73122d00561cc801480d3247c29c80110eda04f42f58ce0805718cc5ed4015999a03cc48f401181fa004401c87cd11ea064400a881b0056247c034828f00a20ac40e0808511d101a600a8be700570b240084015858e004603682cb00da067403d8093075e00ac02080390f9a23d40c886f1123e310c2f185bf002223a464180151212188c182806880230ebc015822f02d232c4008884280db00e43e688f50322206c0368167123d01b647a8041012600ac27483ad0612301c2f185bf012e242464188e9002201b204bc07d04e1024e47a89170ef231fc40d406d805608bc036820b0d7d01b668188f4802301b405789cd002101b607680fd11ea340c07e88f5005601b448480930de2025c607881b11d2301c06285e281fb06943e080ad01db017444640118de2025c07688f5103600e43e68bdb002218ac48f8be70bae03f2076c6f1012e206c5b9890900560afc48f82bb055601042de88e8815f1f043788097103603b41d381a5123e0b0c0568040812f06744ae8133015e025c25b40ed90360e9c48f801191ea00e43e68377123a0a4c07688f50a8e062c1b5801112f20b8c3b189170bc60e542df8b7312120d540158c830592223207ec10f09822dc44ef8241195a23a207dc2cb123d03ce165881a81db0ad447440eb8592247a05dc23d0eea1bfc34f8767087213fa03cc07903c502e62a98bc681170c8417e4051811602e43c7885b00a20aec16382b1109e1f8c423812501e5014604580eb0e4a02ec15e82ab0fc601443078846811702e43c788650596022a05cc0ed0fc602e407d80bb8176213a07dc85b01da1f8c0758725055a211c27183ff06fa017a076c0fb108e216c07587250d8a1b040128865057e03b2012c1890d022e7c01240fb8556216c076c3a51945014e1d3805281d702ec42782bb008202ec42781a50f8202b205dc85b0f5e0b2c5f2886481730b2c432408b8fc60afc15a884f108e2f5442d4083971628ba030c3b703fa02ec46882d311ee14fc075811b0172267403080390d42065c5d480fb00de1f84074819b170e011c15980ff01da03f41ca83af11ca020c1dd88f311d618ac096808a81f702e44ce8ba9017623dc1308c74817702ec03080390d42065c07d8413188617ac31980b9133a2ea412f868119fa1f841ca804681f7151c075811b0172267403080390d42065c16587e100de02ec0dc821d083611aa075cbe9076d02ee0fe83b68173018401c81430d41025622f805680ab07bc0118927017207942d0828d17f100365bd800c80931c4c1cd876a8083015426280410092) (ReplayFast.packedGroup 6 0x21e00e80550372105453f81fd012a014201ac1b900aa015c0188035145a1c4459480ef162500c61078030806b015427b805703720f7401a808300d500d601181bf16c6168c58a855b03e2117c01a40559462021c12f8b0d00aa2b0459783750535015600e88750626015c5608b2f160207f4065820f00aa2b440ec80c4819700c4043ca311602021c0f98b2e810f021c5808b2f155228c40898021161a339c2b8864d01ea0984599408796022b045978aa91462044c07f8b0c8103113451187bd01be010c1f7403182b200c203bc0d50c9d01be22f806b83fa13bc01e4029874e171431686590b1e18ac2eb8637067614e416884fd195a04945fe84e30bbe01ac27d847501e203b401485648093016c19d803f803a203a014c0870051005e02b82bf06fa0b2c164801b05b2005c02080e3020e0e5419d8048802f0b2c15f837d0036005c01f8107072a01245de8068809303ac00d84a10a92150c5de83bb00b6011c34c862d01b200642c78c80807f006c250854900da2ef434c8048802f005c19d8010802f0afc165801b020e0e5400b833b01f5005e03784a11382006c08382cb06fa005c065830f06560c6403b8a62802f0b24165837d007e097c00b808109de2504540845f00a100fe1bb81070592042c0e1803e821712844e085490d3206da01fc503094215240eb87d9007e0d8453d41078942057a06ec0dd003101561ed8054820b00bc65a40ff83e2079a07ec39b180903ee5de880e81bb0d0402240cd818e037406640f9867601b2016c02d154d03ce04882cb012d03b616a80890b3100b60ab8056800300040164077800201da018c001006101260008048811f00040474015802a1bb2072c01501c903ae000822a81cf000434f40e380021dba070c001022d037e000870481a7000435b40cf80021dd2066c0010e05031e0008354818b00043af40bf80021a3205ec0010261020600080808177000423840b980021cf205bc0010d2d02d600086928167000438b40b180021c62057c0010e1102b6000871e8153000439a40a580021cea051c0010df1028600087308137000439c409980021cba04bc0010e19024e000872a812300043a3408b80021cfa042c0010ed101f6000873280f70004383407980021c8a038c0010e9501b6000875280d300043ac406780021d12031c0010e510186000874e80bb00043a4405b80021c3a02cc0010de9013e0008742808f000437e404580021d5201cc0010eb500ae000875c803300043ab401580020062003c213002a142a000c00103fa02c402380450f82001c0d2805d00ae20640568070800f1f0440c804500ba015c0238071000e02cc02b8819008a011c3e0877900a200e40b680830a0213c40158c710ec2319c35781050226117c553402b9032014402b803900be0cd4015878a808f026c3124045800213ba015c293005500fe2838a82807b00740284033851e2f8a013cb2f166213dc5944001804e1f04058800104c200e418c815f06fd009e3e080b10002089c130802704be0ad40e181df06d6028c0d881fb00662a6c57f8a230042271457a403380fa0afc058805700722064019845906ee02d2019c0570072206466d8609016a17240af83150ee5009e01c8b8304a6011a000c0b10f82009c0198261044e01145c1803f0532055412f82530146070c0ef803d0001011e638811480032aa45188af11666041405e89e10b96000201ec1a103be015c05183130632303c0bb8aa5029a2c245168331165100ce01387c101620984113804504be094c54d8b8316022c0c5748aff007e06bc05e847505320c4c1238af705d6100c18c8ce30795009e3e081a5027e02c2009c41d0121003600987c100190076009846a80371f04009800d00ad004e00d831b062e009c009401b862e2ea426b84351032004c0338785062230643468afc8027206402b8311002600340e78261007a094c0e4801d0032006c1558cbf187202e44d2820906fe122c1a6817716522c4c5848adb01f228b200dc00d184e004c0e78261003600f40e4801d059a303c0bb803314ba29145268a3d09960c845de88ee8067003400981cf0862070c130803d0392048c0ef831b003a00cc030800d003600f40e4831b09aa2ef4667875a80672cd459c82051509004e006801d009e00f40068c27063611740fe84ef00be004c06f80a70e421c8c5468728803b10d4006c00d0066141400e403386aa0b2c15f858d17ae1a7a006c00d039e2dec188832b008e073c4048033009f095c131804e808f097c13083550eea16341d481cf06360c5c1e880e30622011c3b384391659011e1aa81c303be0ddc1be835700ee0b5c1288059155900360e783d10876038c5bd831b062e0c4400c841b18320034130806306aa097c02382bd017607741bb8352801b073c5bd831b062e0c4400c800d0066202437b80e700f100ce188820f062e00cc18d8d1908762dec00c805b00c70cbc185809f096e07b202dc3550eea08f405284390ece33c45f2869e8067083c18b80e316f60c44019817718ee1152019c311041e346418b831b006609545bd80a500b60cac1aa405b86360c5c1e880e316f60c4419584390ece0ddc1be835700ee09443888aad05ae01661028aae8067083c68c87c1062e07f4019801d0ebe0d543ba858d07521c42019c1fd009e0c5c3e0831b00b2)) (q (ReplayFast.packedGroup 6 0x94003801f004b22b4012802f01720aec16388a50b2a1ffa00fc01b0a9201ac00f82cb0ffd007e05c8039003e0b0c4344039914a00bc00e80b8804b01544344023859200ea003c0230286001a011c2c90059008615d82bf00060154438401f805e03f445440078006024402a82c90125000e003800300aa024a001c00700060b1c04b4003800e0aec0458bd70005001e00f82bd000e22cc094804e800f00840118025014e02ec149897d0ec600e41ca839916e6001a012c021004a00ec163801e804b0cec011801f12fa0b1c01240238042007c011804b0c6e17b417282c7007701544354023817603a40cd803b16c2008a01dc197095a0a1c4a38002804b01543c94021857a007e00f8143004d007e00f8021188a02ea010c01f004a1654459833b0da60e9c03f85c50c56175c316865900420ac4452402580aa01042ca886a80430e9c29c84e302a2177c07b8cad09f612442db401f8556050c00f8021004a00ba01cc33b007100660ef801880730cdc04a4019803200ae15d802a806b065c0c98046805701540208143012500763d580028033000c00e800b002a0064015828f06fa011a015cbf10bd618cc0158b55012d00ae165837d012230b402340198286006200ec01900160054001801d0286019a00ec19907ea0a4429785cf16aa03ca00cc00b002a00d40ca8019009e318c2f58633000626e436f80090596009a00cc00b0a8e00d40ca801506fa0ddc053807700860a3c20c40158006005400580190fae0b2c5f288388033000c05887ab0079005600c82c30582005441c401980aa209200ac0b1007a0cec3eb8d0b0016014c15d882480230074043400f80aa010400d85010101003602a800f058e1132005c0550016015c006833b05920102006c2c90141002e02b80cb002a0be400884db077618ac310800d0092002c19d802b003223341bb80dd01f1002e00a804901960be400884db077618ac310800d0016014446683770189005602a8057002a0cec0224015858e0282008c07b00ae00ec06c400f80aa1b841638108801b015c01c805d007e01d429f806901b201ec00a800d001e010c08c8010801b004402a804100ca01441bc806d0019019603d803b8186019200ac03900ea036406a8015007501b649582c90015017601c805b80aa011616380408073020c03d833b00720fd406c806d01d6011c07c852f005601bc00c83971a2a19d428784ab095a18ac165804500ba188402d89cf067e300a036c08300f60cec01c83f500aa0284047805d095a0cec2a182c700b601b468986de811f005406c40838676036406980e1002b0404286801502de027404f80e5023d00a6092853706760e9c014407b807a050c056405980aa02a40508b55006d011e04182bb059201ec0478059188a011a047c055058e028a041c055014500a601480d1057100a62e2862d0b1e065c01480d717a501fe1f88441192d01be1d68b7280d7128434c402d80aa010200ec057005a01fc002831306320c6c27781fd00d602bc00e83a50299015600d80050106250402a806f00ad020e107802c806332b45e9824113cd00b6066801b00aa015c18981c300d61404041845f157e2c2c1ef8105005a00c404740cd83fa00161308004815f00f419d80ae803b00740664011803a0042020c01d0081023e00e808e81b7007406d40d9803a039a067c01d019d035600e86ea818f007406340cb803a0c7201dc01d007502f600e80bc818b00745e040bb803a22c2053c01d0f51025600e88b880ef00744624069803a01a203ac01d1201014600e88fc809f00744644035803a013a017c01d1155009e00e8804804700744504021803a1b6a00fc01d0db1003e00e87be801b007447d400b803a240a004c01d1195001e00e88c6800b00240068aff000a006c02a4005966228bc08e85a90b0e008c1f0841b001629fc1898319162a009c5948007006a2d8c56e8aa7041e02ec1b181130009002e20d800a801b007400481b909de07f40288057001a117c02a4009801e015c00680550342117c00f800914662c0c0f98b0f0206097c5554009803e097c00e801f00ae003c006805508be00440d0802f00ea008454d81db13fe2a740da80f506d6190c32488430aae190454c800908ea2a7c24a830f02b9008600e800d00aa117c008836300422bd45848a25099607cc0898319078229d432580a709d90086006805508be0f940108a23145a132c187831907ee289c4f78643064210b2010c00d00aa008403b81df03e6070c57e820f044e0c3c539834b15ed01de010800d00aa117c0818977175a0c6457e407595f628ac5838aa303e6040a017c057001a015419f836103ba27fc54e830f06321ed454f86b114c5007e02b800f001a01bc02a400f957e2c2c00f801b145e015c007802706320c3c53f82051629003e02b8a2f15fe2c2c017801f00ea29fc1218205183e2c542b6856b061e16142bb8b2904be2cc45538363001d01d600d8055034228bc598831904be2ca4553836302260084193825315dd007e51781df0386089c53f801f041e006c02a8075004e0c3c02b8243162a17ec1908b0a80eb006c02a81a1145e2bfc12f8aa70226077c0e1822714fe007c1078b3104a6087c5778add035e0c9c585867700ea195c174802f00ed021e043800b803a06e427781fd00a2015402b800b0105) (ReplayFast.packedGroup 5 0xa015400380010906005c15f82bd003a0aac0168011031a138c329801e8003002c02a8007006a003c00b800100420024055801900190006002800b00aa001c00780010006111416a8047002e00d42a18023004a0af415f82ab005a00740088281074e138c09280c919d618ac316863d027610842c784a50952131c5e98c730026035c2b98014801f001402a8cf1005a131400382ab057e004400e84e3172603241ee800b00aa001c01a84e3074e049402385430d0204ec5c9862b0c5a175c2c7829f187a2f4c14e804d01ae126a003c055000d002e02a802e800b033400580550332006c0178005001e009c611850109f200aa013c0cd00aa003c0058291004e3192007c0cd00aa00bc0058129004100161be80cd00aa00bc005800f000a04a402340058036033402a802f001600cc1478501005100060028000805f0014020402d800a00da015c005047500a600280de804f001405e4025800a02da011c0050169008600280b2803f0014054401d800a029200bc005013500460028098801b001403e400780ae001c002c2bb000a00342778be9001d00361be801117d2003417c800b0592036c2f58633002e0a441e78bbc802300140084009845e0022001c6350005006664680028023004455a401780be0be435a86748023006c0084015811202340394009806a000c222800f07ea005419d8047052a0024005876309a2198427b801705960b2402c4017872a005c0674009802a003c19d8047052a0cd41fa84c5006a00641bf8009057e031c29780848033000c11b829506760fd4038852f057e018200bcb73017d005601a8003088a003c1fa8c5a801f003c00a82bb00aa02ca00ac1430079003e00a800f002e002c0c8803d003a340400c401d801600f435a89348033018c6168078802f015401e805706760b1c059400f802e006415f80170592003a00cc01500be0a4c15f800a802b00f40a1804680130d4406180c0800f0cec0204003800e00ac004803b0562000a004c0070056008a001c0550005001e003812900aa024c00482c90121002602a809309e60ac40014007805a001c1648008800f311402d80268007000c00f8007116a00541638806802b002400e8090800f007c0018021000e02ec6228026800f000c17c800709c6006400a8025067604a440083a7121e18ac31681c10bae163c32c8031091a2eaa012c0030116311404b4021858e007e001802d012604a401d40038006015400f84830041007e15d87928007008400b800300aa0aec438400380aa007c0cf82e70005007e00f82bb006d007e003801f05761b2c36480290125007e15d802c800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17595 : (runProg 6 (evenMask 217) (s17595,get4 s17595 0) p17595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h48 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u116 := (R u108 (R u100 (R u98 Z1858 98) 100) 108)
  have u68 := (R u108 (R u100 (R u98 Z1859 98) 100) 108)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s17595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5091,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,(R (R Z6739 u68 68) u99 99),Z1025,Z1025⟩,Z2700,Z3668⟩,⟨⟨(R Z294 u66 66),(R Z5366 u106 106),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1393,(R (R Z6957 u24 24) u88 88),Z1393,Z1393⟩,(R u113 Z2943 113),Z3875⟩,⟨⟨(R u79 Z544 79),Z5750,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3208,(R Z4744 u106 106)⟩,⟨⟨(R u79 Z754 79),(R (R Z6296 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2295,Z3412,Z4910⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5186,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R (R (R Z6793 u24 24) u68 68) u88 88),Z1108,Z1108⟩,Z2764,Z3733⟩,⟨⟨(R u79 Z346 79),Z5440,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1471 u30 30),(R (R (R Z7088 u24 24) u88 88) u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u90 Z3004 90),Z4038⟩,⟨⟨Z618,(R Z5852 u106 106),Z618,Z618⟩,⟨Z1978,(R (R (R Z7550 u24 24) u88 88) u104 104),Z1978,Z1978⟩,(R u127 Z3253 127),Z4776⟩,⟨⟨(R u79 Z789 79),(R (R Z6388 u24 24) u88 88),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2358,Z3488,Z4950⟩⟩,⟨⟨⟨Z152,Z5244,Z152,Z152⟩,⟨Z1235,(R (R Z6828 u68 68) u92 92),Z1235,Z1235⟩,(R u63 Z2811 63),Z3774⟩,⟨⟨(R u1 Z426 1),(R Z5492 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1540 94),(R (R Z7213 u24 24) u88 88),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u127 Z3062 127),Z4241⟩,⟨⟨Z676,(R Z6028 u68 68),Z676,Z676⟩,⟨Z2084,(R (R Z7682 u92 92) u116 116),Z2084,Z2084⟩,(R u63 Z3271 63),(R Z4806 u106 106)⟩,⟨⟨(R u90 Z901 90),(R Z6588 u99 99),(R u90 Z901 90),(R u90 Z901 90)⟩,(R u49 Z2509 49),Z3540,Z5010⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5305,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z6884,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,(R Z2881 u24 24),Z3832⟩,⟨⟨(R Z484 u26 26),(R Z5637 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z7410 u24 24) u88 88),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u63 Z3127 63),Z4502⟩,⟨⟨(R u15 Z727 15),(R Z6144 u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2146,Z3325,Z4877⟩,⟨⟨Z972,Z6668,Z972,Z972⟩,(R u49 Z2550 49),Z3613,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5120 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1071,(R Z6744 u68 68),Z1071,Z1071⟩,(R u49 Z2717 49),Z3690⟩,⟨⟨(R u15 Z308 15),Z5394,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1402,(R Z7008 u99 99),Z1402,Z1402⟩,(R u113 Z2958 113),Z3885⟩,⟨⟨(R u79 Z555 79),(R Z5820 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z7535 u24 24) u88 88) u99 99),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u94 Z3223 94),Z4751⟩,⟨⟨(R u15 Z760 15),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2318 u47 47),Z3420,Z4926⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5197,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1120 94),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u94 Z1120 94),(R u94 Z1120 94)⟩,Z2775,Z3756⟩,⟨⟨(R Z377 u24 24),Z5449,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1499,(R (R Z7093 u24 24) u88 88),Z1499,Z1499⟩,(R u63 Z3023 63),Z4125⟩,⟨⟨(R u15 Z630 15),(R Z5960 u68 68),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z2002 u47 47),(R (R (R Z7561 u24 24) u88 88) u116 116),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u127 Z3257 127),Z4783⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6396 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2367,Z3495,Z4963⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5256,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u90 Z1262 90),(R (R Z6855 u68 68) u99 99),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u63 Z2826 63),Z3797⟩,⟨⟨(R u65 Z449 65),Z5506,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,Z3084,Z4253⟩,⟨⟨Z689,(R (R Z6046 u24 24) u88 88),Z689,Z689⟩,Z2107,(R u127 Z3291 127),Z4827⟩,⟨⟨Z941,(R Z6604 u104 104),Z941,Z941⟩,(R u49 Z2518 49),Z3559,Z5034⟩⟩,⟨⟨⟨Z247,Z5315,Z247,Z247⟩,⟨Z1341,(R (R Z6903 u24 24) u88 88),Z1341,Z1341⟩,(R (R Z2907 u88 88) u116 116),Z3847⟩,⟨⟨(R u90 Z497 90),(R Z5690 u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3153 127),Z4630⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z6180 u24 24) u88 88),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R (R Z2160 u34 34) u44 44),Z3352,Z4882⟩,⟨⟨Z979,Z6712,Z979,Z979⟩,(R u49 Z2610 49),Z3617,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5147,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z6756 u68 68),Z1082,Z1082⟩,(R u113 Z2733 113),Z3708⟩,⟨⟨(R u15 Z318 15),(R Z5402 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1412,Z7026,Z1412,Z1412⟩,Z2976,Z3982⟩,⟨⟨Z567,Z5835,Z567,Z567⟩,⟨(R u102 (R u98 Z1956 98) 102),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,(R u63 Z3238 63),Z4760⟩,⟨⟨(R u15 Z764 15),(R (R Z6370 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2344,Z3456,Z4935⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z6804 u24 24) u68 68) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u102 Z2782 102),Z3761⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z5461,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R (R Z7174 u24 24) u88 88),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,(R u63 Z3036 63),Z4190⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R (R Z7565 u24 24) u88 88) u116 116),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,(R u127 Z3261 127),Z4788⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6464 u92 92),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R (R Z2397 u106 106) u112 112),Z3510,(R Z4984 u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5266,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1287,(R Z6862 u68 68),Z1287,Z1287⟩,(R u127 Z2841 127),Z3813⟩,⟨⟨Z460,(R Z5601 u106 106),Z460,Z460⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7318 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z3095 u44 44),Z4303⟩,⟨⟨(R Z696 u30 30),Z6088,(R Z696 u30 30),(R Z696 u30 30)⟩,Z2125,(R u127 Z3297 127),Z4851⟩,⟨⟨Z952,Z6624,Z952,Z952⟩,(R u113 Z2534 113),Z3575,(R Z5041 u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5326,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1355,(R Z6934 u92 92),Z1355,Z1355⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3858⟩,⟨⟨(R u15 Z517 15),(R Z5732 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1783,(R (R Z7499 u24 24) u88 88),Z1783,Z1783⟩,(R u127 Z3166 127),(R Z4662 u106 106)⟩,⟨⟨(R u79 Z745 79),(R Z6208 u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u108 Z2218 108),Z3359,(R Z4888 u106 106)⟩,⟨⟨Z986,(R (R Z6719 u68 68) u92 92),Z986,Z986⟩,Z2652,Z3642,Z5080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5173 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z6761 u68 68) u116 116),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,Z2750,Z3718⟩,⟨⟨(R u79 Z334 79),Z5415,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,(R (R Z7082 u24 24) u88 88),Z1447,Z1447⟩,(R Z2990 u26 26),Z3998⟩,⟨⟨(R Z591 u44 44),(R Z5845 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R (R Z7545 u24 24) u88 88),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,(R u127 Z3249 127),Z4769⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R u48 Z2351 48),Z3463,Z4941⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5221,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z6822 u68 68) u92 92) u104 104),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u102 Z2799 102),Z3765⟩,⟨⟨(R u1 Z408 1),Z5485,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1536 94),(R (R Z7207 u24 24) u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u127 Z3051 127),Z4210⟩,⟨⟨(R u79 Z658 79),(R Z6008 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2040,(R Z7663 u92 92),Z2040,Z2040⟩,(R u63 (R u48 Z3267 48) 63),Z4797⟩,⟨⟨Z864,(R Z6488 u92 92),Z864,Z864⟩,(R u48 (R (R Z2476 u44 44) u47 47) 48),Z3527,Z5000⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5293 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1322 90),(R (R Z6871 u68 68) u116 116),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u127 Z2850 127),Z3823⟩,⟨⟨Z472,(R Z5625 u106 106),Z472,Z472⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u108 Z3109 108),Z4357⟩,⟨⟨(R u94 Z714 94),(R (R Z6116 u24 24) u88 88),(R u94 Z714 94),(R u94 Z714 94)⟩,(R (R Z2134 u97 97) u106 106),Z3319,Z4856⟩,⟨⟨Z966,(R Z6646 u104 104),Z966,Z966⟩,(R u49 Z2543 49),Z3591,Z5060⟩⟩,⟨⟨⟨(R u102 Z282 102),Z5349,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1388 u92 92),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2929 49),Z3866⟩,⟨⟨(R u15 Z525 15),(R Z5737 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1871,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z1871,Z1871⟩,Z3198,Z4735⟩,⟨⟨(R u79 Z750 79),Z6232,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u108 (R u100 Z2277 100) 108),Z3378,Z4901⟩,⟨⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R Z6728 u68 68) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,(R Z2670 u36 36),Z3651,Z5085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5095 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,(R Z6740 u68 68),Z1046,Z1046⟩,(R u49 Z2706 49),Z3680⟩,⟨⟨Z300,Z5370,Z300,Z300⟩,⟨Z1399,(R (R Z6958 u24 24) u88 88),Z1399,Z1399⟩,(R u113 Z2946 113),Z3879⟩,⟨⟨(R u79 Z545 79),Z5751,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1897,(R (R (R Z7511 u24 24) u88 88) u92 92),Z1897,Z1897⟩,(R u94 Z3213 94),Z4748⟩,⟨⟨(R u79 Z755 79),Z6342,(R u79 Z755 79),(R u79 Z755 79)⟩,Z2300,Z3413,(R Z4914 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5192,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1110 94),(R (R (R (R Z6794 u24 24) u68 68) u88 88) u92 92),(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2766,Z3735⟩,⟨⟨Z353,Z5441,Z353,Z353⟩,⟨(R u94 Z1478 94),(R (R Z7089 u24 24) u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R (R Z3012 u106 106) u114 114),Z4046⟩,⟨⟨(R u15 Z620 15),Z5872,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1980,(R (R (R Z7551 u24 24) u88 88) u104 104),Z1980,Z1980⟩,(R u127 Z3254 127),(R Z4777 u106 106)⟩,⟨⟨(R u79 Z790 79),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u48 Z2360 48),Z3489,Z4953⟩⟩,⟨⟨⟨Z158,Z5245,Z158,Z158⟩,⟨Z1247,(R (R Z6848 u68 68) u99 99),Z1247,Z1247⟩,(R u63 Z2814 63),Z3793⟩,⟨⟨(R u65 Z440 65),(R Z5493 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1541 94),(R (R Z7214 u24 24) u88 88),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u127 Z3063 127),Z4242⟩,⟨⟨Z678,Z6036,Z678,Z678⟩,⟨Z2087,(R Z7793 u99 99),Z2087,Z2087⟩,(R u63 (R u48 Z3272 48) 63),Z4810⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R Z6594 u99 99),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,(R u49 Z2513 49),Z3543,Z5011⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5310,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z6887 u24 24) u88 88),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R Z2883 u24 24),Z3842⟩,⟨⟨(R Z485 u26 26),Z5650,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1629 u30 30),(R Z7416 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u63 Z3128 63),(R Z4525 u106 106)⟩,⟨⟨(R u15 Z732 15),Z6148,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2155,Z3326,Z4878⟩,⟨⟨Z973,Z6672,Z973,Z973⟩,Z2594,Z3614,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5141 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1072,(R (R (R Z6750 u24 24) u68 68) u88 88),Z1072,Z1072⟩,(R u49 Z2719 49),Z3697⟩,⟨⟨(R u15 Z309 15),Z5396,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,Z7015,Z1403,Z1403⟩,Z2961,Z3886⟩,⟨⟨(R u79 Z556 79),(R Z5821 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1913,(R (R (R (R Z7536 u24 24) u88 88) u99 99) u116 116),Z1913,Z1913⟩,Z3224,Z4752⟩,⟨⟨(R u15 Z761 15),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2319 u47 47),Z3434,Z4929⟩⟩,⟨⟨⟨Z88,Z5200,Z88,Z88⟩,⟨(R u94 Z1122 94),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u94 Z1122 94),(R u94 Z1122 94)⟩,(R Z2776 u38 38),Z3758⟩,⟨⟨(R Z378 u24 24),Z5451,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z7094 u24 24) u88 88),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R u63 Z3024 63),Z4126⟩,⟨⟨(R u15 Z632 15),(R Z5964 u68 68),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z7562 u24 24) u88 88),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u127 Z3258 127),Z4784⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6398 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2373 u38 38),Z3496,Z4964⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5260,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u90 Z1264 90),(R Z6857 u68 68),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u127 Z2834 127),Z3799⟩,⟨⟨(R u65 Z452 65),Z5507,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R (R Z7311 u24 24) u88 88) u99 99),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,Z3086,Z4255⟩,⟨⟨(R Z692 u30 30),(R (R Z6048 u24 24) u88 88),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2108,(R u127 Z3292 127),(R Z4831 u106 106)⟩,⟨⟨Z948,Z6608,Z948,Z948⟩,(R u49 Z2524 49),Z3560,(R Z5037 u106 106)⟩⟩,⟨⟨⟨Z249,Z5316,Z249,Z249⟩,⟨Z1343,Z6917,Z1343,Z1343⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3848⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z5725 u106 106),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7492 u24 24) u88 88) u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3154 127),Z4638⟩,⟨⟨(R u79 Z742 79),(R Z6188 u92 92),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2189,Z3353,(R Z4884 u106 106)⟩,⟨⟨Z980,(R Z6713 u68 68),Z980,Z980⟩,(R u113 Z2633 113),Z3618,Z5075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5165 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1083,(R (R Z6757 u68 68) u104 104),Z1083,Z1083⟩,(R u113 Z2739 113),Z3710⟩,⟨⟨(R u15 Z320 15),Z5405,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1413,Z7033,Z1413,Z1413⟩,Z2977,Z3985⟩,⟨⟨Z579,Z5836,Z579,Z579⟩,⟨(R u102 (R u98 Z1957 98) 102),(R (R Z7542 u24 24) u88 88),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u63 Z3241 63),(R Z4761 u106 106)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z6372 u24 24) u88 88),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,Z2345,Z3458,Z4937⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5215 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z6805 u24 24) u68 68) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u102 Z2787 102),Z3762⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z5462,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z7188 u24 24) u88 88),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u63 Z3037 63),Z4194⟩,⟨⟨(R u79 Z648 79),(R (R Z5996 u68 68) u99 99),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2029 u99 99),(R (R Z7566 u24 24) u88 88),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u127 Z3263 127),Z4791⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6468 u92 92) u104 104),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u127 (R u79 Z2443 79) 127),Z3517,Z4988⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5285 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z6865 u68 68) u104 104),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R u127 Z2846 127),Z3814⟩,⟨⟨Z463,Z5605,Z463,Z463⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7398 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z3096 u44 44),Z4327⟩,⟨⟨(R Z697 u30 30),Z6096,(R Z697 u30 30),(R Z697 u30 30)⟩,(R (R Z2130 u97 97) u106 106),(R u127 Z3299 127),(R Z4852 u106 106)⟩,⟨⟨Z960,Z6628,Z960,Z960⟩,(R u113 Z2536 113),Z3578,Z5054⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5340,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1356,(R (R (R Z6947 u24 24) u88 88) u92 92),Z1356,Z1356⟩,(R u49 Z2920 49),Z3860⟩,⟨⟨(R u15 Z518 15),(R Z5733 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1786 u36 36),(R (R Z7500 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z3177,(R Z4663 u106 106)⟩,⟨⟨(R u79 Z746 79),Z6212,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u108 Z2219 108),Z3372,Z4891⟩,⟨⟨Z990,(R (R Z6722 u68 68) u99 99),Z990,Z990⟩,Z2658,Z3644,(R Z5081 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5175 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z6763 u68 68),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,Z2753,Z3719⟩,⟨⟨(R u79 Z335 79),Z5416,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1464,(R (R (R Z7083 u24 24) u88 88) u92 92),Z1464,Z1464⟩,Z2992,Z4002⟩,⟨⟨(R u108 Z595 108),(R Z5846 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,(R u127 Z3250 127),Z4771⟩,⟨⟨(R u79 Z785 79),(R (R Z6378 u24 24) u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u48 Z2352 48),Z3464,Z4944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5236,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),(R (R Z6823 u68 68) u92 92),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2801 u114 114),Z3767⟩,⟨⟨(R u1 Z411 1),(R Z5488 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,(R u127 Z3056 127),(R Z4226 u106 106)⟩,⟨⟨(R u79 Z659 79),(R Z6013 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u48 Z2050 48),(R Z7666 u92 92),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u63 Z3268 63),Z4798⟩,⟨⟨Z887,(R Z6572 u99 99),Z887,Z887⟩,(R u48 (R (R Z2477 u44 44) u47 47) 48),Z3528,Z5004⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5295 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1323 90),(R Z6873 u68 68),(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u127 Z2852 127),Z3829⟩,⟨⟨(R Z480 u26 26),Z5630,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7407 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z3119 u92 92) u116 116),Z4359⟩,⟨⟨(R u94 Z716 94),Z6120,(R u94 Z716 94),(R u94 Z716 94)⟩,(R Z2135 u97 97),Z3320,Z4857⟩,⟨⟨Z967,(R Z6648 u104 104),Z967,Z967⟩,(R u49 Z2545 49),Z3594,Z5061⟩⟩,⟨⟨⟨(R u102 Z288 102),Z5350,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1389 u92 92),(R (R Z6953 u24 24) u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u49 Z2930 49),Z3868⟩,⟨⟨(R u15 Z531 15),Z5740,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1885,(R (R (R Z7506 u24 24) u88 88) u92 92),Z1885,Z1885⟩,(R Z3200 u30 30),Z4738⟩,⟨⟨(R u79 Z751 79),(R (R Z6238 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u108 Z2278 108),Z3380,Z4902⟩,⟨⟨(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R Z6730 u68 68),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116)⟩,(R Z2671 u36 36),Z3661,Z5086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5099,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1048,(R (R Z6741 u68 68) u104 104),Z1048,Z1048⟩,(R u49 Z2707 49),Z3684⟩,⟨⟨(R u15 Z302 15),Z5371,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1400,(R Z6978 u92 92),Z1400,Z1400⟩,(R u113 Z2952 113),Z3880⟩,⟨⟨(R u79 Z550 79),Z5752,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1899 102),(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u94 Z3221 94),Z4749⟩,⟨⟨(R u79 Z757 79),Z6344,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2312,Z3417,Z4921⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5193,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1111 94),(R (R (R (R Z6797 u24 24) u68 68) u88 88) u99 99),(R u94 Z1111 94),(R u94 Z1111 94)⟩,Z2768,Z3739⟩,⟨⟨Z360,Z5443,Z360,Z360⟩,⟨(R u94 Z1481 94),(R (R Z7091 u24 24) u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z3018,Z4054⟩,⟨⟨(R u15 Z621 15),(R Z5918 u99 99),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1984,(R (R Z7553 u24 24) u88 88),Z1984,Z1984⟩,(R u127 Z3255 127),Z4781⟩,⟨⟨(R u79 Z792 79),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u48 Z2361 48),Z3491,Z4955⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5253,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1259 u26 26),(R (R Z6852 u68 68) u99 99),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u63 Z2815 63),Z3794⟩,⟨⟨(R u65 Z441 65),Z5496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1542 94),Z7289,(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z3071,Z4243⟩,⟨⟨Z682,Z6042,Z682,Z682⟩,⟨Z2095,Z7814,Z2095,Z2095⟩,(R u63 Z3273 63),Z4811⟩,⟨⟨Z917,(R Z6596 u99 99),Z917,Z917⟩,(R u49 Z2514 49),Z3553,(R Z5029 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5311,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1334 90),Z6895,(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R Z2884 u24 24),Z3843⟩,⟨⟨(R u90 Z488 90),(R Z5656 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z7430 u92 92),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u63 Z3140 63),(R Z4527 u106 106)⟩,⟨⟨(R u15 Z735 15),Z6156,(R u15 Z735 15),(R u15 Z735 15)⟩,(R (R Z2157 u34 34) u44 44),Z3327,Z4880⟩,⟨⟨Z974,Z6696,Z974,Z974⟩,(R u49 Z2597 49),Z3615,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5143,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1074,(R (R Z6752 u68 68) u92 92),Z1074,Z1074⟩,(R u113 Z2727 113),Z3701⟩,⟨⟨(R u15 Z314 15),(R Z5400 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1404,(R Z7021 u104 104),Z1404,Z1404⟩,Z2965,Z3907⟩,⟨⟨(R u79 Z557 79),(R Z5822 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1923 u97 97),(R (R (R Z7537 u24 24) u88 88) u99 99),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 Z3233 63),Z4753⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R (R Z6366 u24 24) u88 88) u99 99),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,Z2342,Z3437,(R Z4930 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5201 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1125 u88 88),(R (R (R Z6802 u24 24) u68 68) u88 88),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R Z2778 u38 38),Z3759⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5453,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u94 Z1529 94),(R Z7141 u99 99),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u63 Z3025 63),Z4127⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5973 u24 24) u68 68) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z2025 u99 99) u104 104),(R (R Z7563 u24 24) u88 88),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,(R u127 Z3259 127),Z4786⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6416 u99 99),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u102 Z2382 102),Z3498,Z4980⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5261 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1265 90),(R Z6859 u68 68),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u127 Z2837 127),Z3800⟩,⟨⟨Z455,Z5596,Z455,Z455⟩,⟨(R u94 Z1550 94),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R Z3092 u44 44),Z4301⟩,⟨⟨(R Z694 u30 30),(R Z6068 u99 99),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2121,(R u127 Z3294 127),Z4836⟩,⟨⟨Z949,Z6616,Z949,Z949⟩,(R u113 Z2530 113),Z3561,(R Z5039 u106 106)⟩⟩,⟨⟨⟨Z255,(R Z5320 u106 106),Z255,Z255⟩,⟨Z1344,(R (R Z6932 u24 24) u88 88),Z1344,Z1344⟩,(R (R Z2909 u88 88) u104 104),Z3849⟩,⟨⟨Z512,Z5729,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3162 127),Z4646⟩,⟨⟨(R u79 Z743 79),(R Z6200 u99 99),(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R Z2212 u44 44) u47 47),Z3355,(R Z4886 u106 106)⟩,⟨⟨Z984,(R Z6714 u68 68),Z984,Z984⟩,(R u113 Z2635 113),Z3619,Z5076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5167,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1086,(R Z6758 u68 68),Z1086,Z1086⟩,(R u113 Z2744 113),Z3715⟩,⟨⟨(R u79 Z328 79),Z5409,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1414,(R Z7035 u116 116),Z1414,Z1414⟩,(R Z2987 u26 26),Z3986⟩,⟨⟨(R Z588 u44 44),(R Z5840 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u102 Z1959 102),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u63 (R Z3247 u47 47) 63),Z4765⟩,⟨⟨(R u15 Z766 15),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2348,Z3460,Z4939⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5219,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R (R (R Z6820 u68 68) u92 92) u99 99),Z1167,Z1167⟩,(R u102 Z2793 102),Z3763⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z5463,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u127 Z3045 127),Z4202⟩,⟨⟨(R u79 Z656 79),(R Z6000 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u48 Z2038 48),(R (R Z7656 u92 92) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u63 Z3265 63),(R Z4792 u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6472 u92 92),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u127 (R u79 Z2446 79) 127),Z3524,Z4989⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5289,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u127 Z2847 127),Z3816⟩,⟨⟨Z466,Z5606,Z466,Z466⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z3097 u44 44),(R Z4341 u106 106)⟩,⟨⟨(R u94 Z705 94),Z6100,(R u94 Z705 94),(R u94 Z705 94)⟩,(R (R Z2131 u97 97) u106 106),Z3317,Z4853⟩,⟨⟨Z964,(R Z6632 u104 104),Z964,Z964⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3585,Z5057⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5341,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1364,(R (R (R Z6950 u24 24) u88 88) u99 99),Z1364,Z1364⟩,(R u49 Z2921 49),Z3861⟩,⟨⟨(R u15 Z519 15),(R Z5735 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1788 u36 36),(R (R (R (R Z7503 u24 24) u88 88) u92 92) u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3189,Z4733⟩,⟨⟨(R u79 Z747 79),Z6220,(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2241 u99 99),Z3373,Z4895⟩,⟨⟨(R Z992 u24 24),(R Z6723 u68 68),(R Z992 u24 24),(R Z992 u24 24)⟩,Z2665,Z3645,Z5082⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z5176 u106 106),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R Z6765 u24 24) u68 68) u88 88),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,Z2755,Z3721⟩,⟨⟨(R u79 Z341 79),Z5432,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1465,(R (R (R Z7086 u24 24) u88 88) u99 99),Z1465,Z1465⟩,(R u90 Z2995 90),Z4006⟩,⟨⟨(R u108 Z604 108),(R Z5850 u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R (R Z7548 u24 24) u88 88) u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u127 Z3251 127),Z4772⟩,⟨⟨(R u79 Z786 79),(R (R Z6380 u24 24) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2354,Z3465,(R Z4945 u106 106)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z5239,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z1180 u88 88),(R (R Z6825 u68 68) u92 92),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2806,Z3771⟩,⟨⟨(R u1 Z414 1),(R Z5489 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z7211 u24 24) u88 88),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u127 Z3057 127),Z4230⟩,⟨⟨(R u79 Z660 79),(R Z6016 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7669 u92 92) u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3269 63),Z4801⟩,⟨⟨(R Z888 u26 26),(R (R Z6576 u99 99) u104 104),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u48 (R Z2478 u47 47) 48),Z3531,(R Z5005 u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5296 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1324 90),(R (R Z6878 u68 68) u116 116),(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2859,Z3830⟩,⟨⟨(R Z482 u26 26),(R Z5635 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3124,Z4438⟩,⟨⟨Z719,(R Z6136 u99 99),Z719,Z719⟩,Z2142,Z3323,Z4858⟩,⟨⟨Z969,(R Z6652 u104 104),Z969,Z969⟩,(R u49 Z2546 49),Z3595,(R Z5066 u106 106)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5360,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1390 u92 92),(R (R Z6955 u24 24) u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u49 Z2932 49),Z3873⟩,⟨⟨(R u79 Z539 79),Z5744,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z7508 u24 24) u88 88) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z3201 u30 30),Z4740⟩,⟨⟨(R u79 Z752 79),(R Z6260 u99 99),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u108 (R u100 Z2288 100) 108),Z3395,Z4904⟩,⟨⟨(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R Z6731 u68 68),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116)⟩,(R Z2672 u36 36),Z3663,Z5087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5101,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1070,(R Z6742 u68 68),Z1070,Z1070⟩,(R u49 Z2712 49),Z3686⟩,⟨⟨(R u15 Z305 15),(R Z5390 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1401,(R Z6981 u92 92),Z1401,Z1401⟩,(R u113 Z2955 113),Z3881⟩,⟨⟨(R u79 Z551 79),(R Z5818 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z7533 u24 24) u88 88) u99 99),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u94 Z3222 94),Z4750⟩,⟨⟨(R u15 Z759 15),(R (R Z6350 u24 24) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2317 u47 47),Z3418,Z4924⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5195,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 Z1119 94),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2774 u38 38),Z3747⟩,⟨⟨Z366,(R Z5447 u106 106),Z366,Z366⟩,⟨(R u94 Z1482 94),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u63 Z3019 63),Z4122⟩,⟨⟨(R u15 Z622 15),(R Z5956 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2001 u47 47),(R (R Z7556 u24 24) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u127 Z3256 127),Z4782⟩,⟨⟨Z811,(R (R Z6394 u24 24) u88 88),Z811,Z811⟩,(R u48 Z2364 48),Z3493,(R Z4959 u106 106)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5255,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1260 u26 26),(R (R (R Z6853 u68 68) u99 99) u116 116),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u63 Z2824 63),Z3795⟩,⟨⟨(R u65 Z446 65),Z5500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z7293 u24 24) u88 88),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,Z3075,Z4250⟩,⟨⟨Z684,Z6044,Z684,Z684⟩,⟨Z2096,(R Z7850 u116 116),Z2096,Z2096⟩,(R u63 (R u48 Z3274 48) 63),Z4812⟩,⟨⟨Z922,(R Z6600 u99 99),Z922,Z922⟩,(R u49 Z2515 49),Z3557,Z5033⟩⟩,⟨⟨⟨Z244,Z5312,Z244,Z244⟩,⟨(R (R u90 Z1338 90) u92 92),Z6897,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R (R Z2906 u104 104) u116 116),Z3845⟩,⟨⟨(R u90 Z491 90),Z5661,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1657 u88 88) u92 92),Z7485,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u127 Z3152 127),(R Z4623 u106 106)⟩,⟨⟨(R u15 Z738 15),(R (R Z6178 u24 24) u88 88),(R u15 Z738 15),(R u15 Z738 15)⟩,(R (R Z2158 u34 34) u44 44),Z3351,Z4881⟩,⟨⟨Z978,(R Z6702 u116 116),Z978,Z978⟩,(R u49 Z2598 49),Z3616,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5145,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R (R Z6755 u68 68) u99 99),Z1076,Z1076⟩,(R u113 Z2731 113),Z3706⟩,⟨⟨(R u15 Z315 15),(R Z5401 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1411,Z7023,Z1411,Z1411⟩,Z2966,Z3978⟩,⟨⟨Z565,Z5829,Z565,Z565⟩,⟨(R u102 (R u98 Z1955 98) 102),(R (R (R Z7538 u24 24) u88 88) u99 99),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,(R u63 Z3237 63),Z4757⟩,⟨⟨(R u15 Z763 15),(R (R (R Z6368 u24 24) u88 88) u99 99),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2343,Z3452,Z4934⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5205,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),Z1129,Z1129⟩,Z2781,Z3760⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5457 u106 106),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u94 Z1530 94),Z7148,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u63 Z3030 63),Z4158⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2027 u104 104),(R (R (R Z7564 u24 24) u88 88) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3260 127),Z4787⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6460 u92 92) u99 99),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u102 Z2383 102),Z3501,Z4983⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5265,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1267 90),(R (R Z6860 u68 68) u116 116),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u127 Z2840 127),Z3810⟩,⟨⟨Z459,Z5600,Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z3094 u44 44),Z4302⟩,⟨⟨(R Z695 u30 30),Z6072,(R Z695 u30 30),(R Z695 u30 30)⟩,Z2122,(R u127 Z3295 127),Z4837⟩,⟨⟨Z951,Z6622,Z951,Z951⟩,(R u113 Z2531 113),Z3572,(R Z5040 u106 106)⟩⟩,⟨⟨⟨Z261,Z5324,Z261,Z261⟩,⟨Z1345,Z6933,Z1345,Z1345⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3854⟩,⟨⟨(R u15 Z513 15),Z5730,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1782,(R (R (R Z7498 u24 24) u88 88) u116 116),Z1782,Z1782⟩,(R u127 Z3164 127),(R Z4661 u106 106)⟩,⟨⟨(R u79 Z744 79),Z6204,(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z2214 u44 44) u47 47),Z3357,(R Z4887 u106 106)⟩,⟨⟨Z985,(R (R (R Z6717 u24 24) u68 68) u88 88),Z985,Z985⟩,(R (R Z2645 u99 99) u116 116),Z3620,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5169,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R Z6760 u68 68),Z1095,Z1095⟩,(R u113 Z2745 113),Z3716⟩,⟨⟨(R u79 Z331 79),Z5411,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1420 u26 26),(R (R Z7039 u24 24) u88 88),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R Z2989 u26 26),Z3987⟩,⟨⟨(R Z590 u44 44),(R Z5844 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u102 (R u98 Z1967 98) 102),(R (R Z7544 u24 24) u88 88),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,(R u127 Z3248 127),Z4768⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u48 Z2349 48),Z3462,Z4940⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5220,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),(R (R Z6821 u68 68) u92 92),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u102 Z2795 102),Z3764⟩,⟨⟨Z406,(R Z5481 u106 106),Z406,Z406⟩,⟨(R u94 Z1534 94),(R (R (R Z7206 u24 24) u88 88) u99 99),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u127 Z3049 127),Z4206⟩,⟨⟨(R u79 Z657 79),(R (R Z6004 u68 68) u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u48 Z2039 48),(R (R Z7659 u92 92) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u63 Z3266 63),Z4796⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6480 u92 92),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u127 (R u79 Z2447 79) 127),Z3525,(R Z4995 u106 106)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5290,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z6870 u68 68),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u127 Z2849 127),Z3817⟩,⟨⟨Z470,Z5607,Z470,Z470⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7402 u24 24) u88 88) u99 99),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u108 Z3100 108),(R Z4343 u106 106)⟩,⟨⟨(R u94 Z711 94),(R (R Z6114 u24 24) u88 88),(R u94 Z711 94),(R u94 Z711 94)⟩,(R (R Z2133 u97 97) u106 106),Z3318,Z4854⟩,⟨⟨Z965,(R Z6640 u104 104),Z965,Z965⟩,(R u49 Z2542 49),Z3589,Z5058⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z5345 u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1366,(R (R Z6951 u24 24) u88 88),Z1366,Z1366⟩,(R u49 Z2927 49),Z3864⟩,⟨⟨(R u15 Z524 15),(R Z5736 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3194,Z4734⟩,⟨⟨(R u79 Z748 79),Z6228,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 (R u100 Z2276 100) 108),Z3375,Z4897⟩,⟨⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R Z6724 u68 68) u104 104),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,(R Z2668 u36 36),Z3649,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5177 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1107 94),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2757,Z3724⟩,⟨⟨(R u79 Z344 79),(R Z5436 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1470 u30 30),(R (R Z7087 u24 24) u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u90 Z2998 90),Z4018⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z5851 u106 106),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1977,(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),Z1977,Z1977⟩,(R u127 Z3252 127),Z4773⟩,⟨⟨(R u79 Z787 79),(R (R Z6386 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2355,Z3467,Z4949⟩⟩,⟨⟨⟨Z146,(R Z5240 u106 106),Z146,Z146⟩,⟨Z1181,(R (R (R Z6826 u68 68) u92 92) u116 116),Z1181,Z1181⟩,(R u63 Z2808 63),Z3773⟩,⟨⟨(R u1 Z415 1),(R Z5491 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R (R Z7212 u24 24) u88 88) u116 116),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u127 Z3061 127),Z4234⟩,⟨⟨Z671,(R Z6024 u68 68),Z671,Z671⟩,⟨Z2083,(R (R Z7672 u92 92) u104 104),Z2083,Z2083⟩,(R u63 (R u48 Z3270 48) 63),Z4802⟩,⟨⟨(R Z889 u26 26),(R Z6580 u99 99),(R Z889 u26 26),(R Z889 u26 26)⟩,(R u48 (R (R Z2479 u44 44) u47 47) 48),Z3536,Z5009⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5297 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6880 u68 68),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2871,Z3831⟩,⟨⟨(R Z483 u26 26),(R Z5636 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1606,(R (R Z7409 u24 24) u88 88),Z1606,Z1606⟩,(R u63 Z3125 63),Z4482⟩,⟨⟨(R u15 Z726 15),Z6140,(R u15 Z726 15),(R u15 Z726 15)⟩,Z2143,Z3324,(R Z4876 u106 106)⟩,⟨⟨Z970,Z6660,Z970,Z970⟩,(R u49 Z2548 49),Z3596,Z5067⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5361,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1392 u92 92),(R (R (R Z6956 u24 24) u88 88) u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2940 113),Z3874⟩,⟨⟨(R u79 Z543 79),Z5746,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1894 u38 38),(R (R (R (R Z7509 u24 24) u88 88) u92 92) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3203 u30 30),Z4743⟩,⟨⟨(R u79 Z753 79),(R (R Z6294 u24 24) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R u108 (R Z2291 u106 106) 108) u112 112),Z3397,Z4905⟩,⟨⟨Z1023,(R (R (R Z6734 u24 24) u68 68) u88 88),Z1023,Z1023⟩,(R Z2673 u36 36),Z3665,Z5090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17595 ok17595)
