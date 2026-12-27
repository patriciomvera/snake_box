import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s32115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 7969939296925250109496) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9298167905236374257692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714383) (lf 1004423672578670604) (lf 16040714383) (lf 16040714383)) (node (lf 110620845065368920025317422) (lf 1044912086343385100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812045835) (lf 3342691) (lf 1062970466124005468) (lf 1812045835)) (node (lf 16308986035) (lf 1008906378532012076) (lf 16308986035) (lf 16308986035)) (node (lf 1549304248956297302) (lf 1062942977796333610) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528440393817) (lf 801731996492808212) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5570207763) (lf 131954818023491) (lf 5570207763) (lf 5570207763)) (node (lf 33539064438813) (lf 1117002671233892410) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 1004418178912763974) (lf 1827031) (lf 1827031)) (node (lf 1139548160517701820) (lf 129750157590548) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 51131384569869) (lf 9150666003643397701648) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 9298239994716249522262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1062924286098046984) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 909820591002435626) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3293511) (lf 8560172059089269456956) (lf 1204363)) (node (lf 1333122667058085896) (lf 109962840096808) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1728595) (lf 107758515421204) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 765688910251900940) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 123158724870188) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 122607492825138) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136904835801273) (lf 93466273333268) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 450583) (lf 9297861653864642740240) (lf 450583) (lf 450583)) (node (lf 12953559197) (lf 1117002671636545600) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 1062960569982378058) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 8560118003799113007142) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 819740897712635932) (lf 270363) (lf 270363)) (node (lf 128107668906183) (lf 122610042732607) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 765686711228645384) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490077) (lf 7453331380370105925682) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3342675) (lf 972880881390387260) (lf 1543577607)) (node (lf 59926403964941) (lf 927847081589604392) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960776290500) (lf 14966226964) (lf 120960776290500) (lf 120960776290500)) (node (lf 16577880243) (lf 8117396131735627300876) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 3219847) (lf 5301723147) (lf 5301723147)) (node (lf 4362543145) (lf 1117024657037197356) (lf 4362543145) (lf 4362543145)) (node (lf 53332555816989) (lf 1004411581171810364) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 1044936275599491092) (lf 16980598971) (lf 16980598971))) (node (node (lf 5972860937) (lf 1008885487811002384) (lf 5972860937) (lf 5972860937)) (node (lf 96718788228421268288241696) (lf 1117005970708299854) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1044957723861254236) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 990883185271996454) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 9297978754052024352796) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 1004411577682149384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846266603) (lf 7231970428395444469768) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 8707809056576439468082) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3178845) (lf 8707854102468317904964) (lf 13356032135)) (node (lf 12953444497) (lf 1008923970718318632) (lf 12953444497) (lf 12953444497)) (node (lf 119311441748167) (lf 1004423674323501094) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 8560172032700990390284) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 85766403620892) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124557991190806554) (lf 1080973873946427446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980386013) (lf 1004411581708681284) (lf 16980386013) (lf 16980386013)) (node (lf 68727329235005) (lf 1062957271447273492) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 981894679593959440) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 1135043458961997944) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 7231754255613330292744) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 8560118005998136262698) (lf 3260675) (lf 3260675))) (node (node (lf 10805813393) (lf 1080973872201596956) (lf 10805813393) (lf 10805813393)) (node (lf 1941701) (lf 1004393985764278284) (lf 1941701) (lf 1941701)) (node (lf 13429788191944845590572) (lf 8707836055084459556872) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326259) (lf 8560136028093227171896) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 548869) (lf 3522881) (lf 972878682367131704) (lf 548869)) (node (lf 127005338427527) (lf 95660598984744) (lf 127005338427527) (lf 127005338427527)) (node (lf 1974479) (lf 76973599350796) (lf 1974479) (lf 1974479)) (node (lf 8855513644349823500462) (lf 6789149493632830849036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033287691) (lf 3342697) (lf 5033287691) (lf 5033287691)) (node (lf 1548467) (lf 864793387331960876) (lf 1548467) (lf 1548467)) (node (lf 136903762043081) (lf 846774590708875314) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528305946681) (lf 972868784883023892) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 1135043458626453624) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311917) (lf 8855419042361449857082) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555800609) (lf 1044943972181205062) (lf 53332555800609) (lf 53332555800609)) (node (lf 1056879) (lf 8707628905994274553894) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663780156267462668) (lf 783712100156768284) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118210990497927) (lf 9298167939321234718810) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642341) (lf 6936723444023752441864) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 1044928579823796266) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 8560181066288524214332) (lf 1409359877)) (node (lf 58827831877675) (lf 109963377033256) (lf 58827831877675) (lf 58827831877675)) (node (lf 12470404365078690807826) (lf 122609103093780) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105585) (lf 7748434228663000907788) (lf 2105585) (lf 2105585))) (node (node (lf 9887580933094851559428) (lf 3195253) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 1008919572671741996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 1004413779926663224) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531562716496056) (lf 909824986230177812) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5838921751) (lf 109960826781712) (lf 5838921751) (lf 5838921751)) (node (lf 1135012671898730652) (lf 8265105220901695832128) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 990907373118521426) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 7969840207837843128358) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 963856087935975452) (lf 188431) (lf 188431)) (node (lf 15638012101) (lf 1004379691844468744) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 7969795155348894924808) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440927) (lf 8560136024794692288562) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 8707908141265799938108) (lf 4764852231)) (node (lf 1351139265865949196) (lf 1135012667535654952) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14765719748) (lf 1004400584578973734) (lf 14765719748) (lf 14765719748)) (node (lf 1126035163082014898) (lf 7231970430594467725324) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11745222795) (lf 3441021) (lf 11745222795) (lf 11745222795)) (node (lf 11511308769138242404392) (lf 927851486078681134) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1567305453124927516) (lf 1004421476776607804) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846250171) (lf 891816085010481172) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573015638220111880) (lf 7895990169053459496976) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 12953559201) (lf 1080981571735781462) (lf 12953559201) (lf 12953559201)) (node (lf 7852597349) (lf 122610311397468) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 6789203553321033809962) (lf 17249050849) (lf 17249050849))) (node (node (lf 8191210140627507527822) (lf 8855274910680699322396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 1004421473286946824) (lf 15772377291) (lf 15772377291)) (node (lf 16040943787) (lf 8117414143935113560072) (lf 16040943787) (lf 16040943787)) (node (lf 3326251) (lf 972875383832248370) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2751537159) (lf 3318163) (lf 1062957271984472132) (lf 2751537159)) (node (lf 16107700398) (lf 1080983764853276712) (lf 16107700398) (lf 16107700398)) (node (lf 118211661586583) (lf 1062972118746890278) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 891789699818504204) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 13422100515) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 9150548930943806783542) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 1004418178778546244) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 990902974870536212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 1135017066924834832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178125514752004) (lf 8265123242996786741326) (lf 178125514752004) (lf 178125514752004)) (node (lf 7986798631) (lf 8707493781512778776584) (lf 7986798631) (lf 7986798631)) (node (lf 3326211) (lf 7453331375972059414570) (lf 3326211) (lf 3326211))) (node (node (lf 15100813457) (lf 8265069172313467502620) (lf 15100813457) (lf 15100813457)) (node (lf 1941645) (lf 828739301478432780) (lf 1941645) (lf 1941645)) (node (lf 139104396091621) (lf 8707908112678497615880) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522871) (lf 7969876246530466807864) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 8707908139066776682552) (lf 286739)) (node (lf 126456052375686) (lf 13422133288) (lf 126456052375686) (lf 126456052375686)) (node (lf 1974473) (lf 122606955347988) (lf 1974473) (lf 1974473)) (node (lf 13577380161132323242088) (lf 8560036924712169029644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9597722763) (lf 3309933) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1135009369000722476) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454570696) (lf 1004411580500721714) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643749955258445950812216) (lf 828755793682972692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 6862891436130552741904) (lf 14161240211) (lf 14161240211)) (node (lf 11658900736126696767516) (lf 9150666026733141884986) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 106390194929471084095537184) (lf 122608835002438) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 7969795171841569341478) (lf 974959) (lf 974959))) (node (node (lf 103914654638221) (lf 109961632088092) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466154191170060422) (lf 9298276029010826690656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040680) (lf 747672312719130632) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326229) (lf 7748461271151486107698) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 8117477222917199183932) (lf 4630683653)) (node (lf 102816082649227) (lf 1116992771199516712) (lf 102816082649227) (lf 102816082649227)) (node (lf 14430134419) (lf 122610311200788) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 8707664920497642422284) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 3342709) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653868811560468630) (lf 1117010363385823276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 1004421476508172344) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615723) (lf 1062947375842476052) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 1008885487810969616) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 9150593972437638709312) (lf 516143) (lf 516143)) (node (lf 942115) (lf 1062972121699680338) (lf 942115) (lf 942115)) (node (lf 8658067577) (lf 846767997195878438) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 1116978477548273692) (lf 1319063) (lf 1319063)) (node (lf 14564270217) (lf 1004396184519131144) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 7231952413996934955016) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 7748515314347014651954) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 8707755023276515573828) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 123158724870184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106488855) (lf 1004406082137194534) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936103172250681444) (lf 8117414146134136815628) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 3359103) (lf 13892968591) (lf 13892968591)) (node (lf 16711688377) (lf 1135017068938100782) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 1062952873400721468) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084845) (lf 1044938474622779412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 7600896307069098344464) (lf 1269787) (lf 1269787)) (node (lf 17248559265) (lf 1080983770759037018) (lf 17248559265) (lf 17248559265)) (node (lf 7852564549) (lf 127558315049064) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 8117369126630537445418) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 7896071240443822080028) (lf 4362346525) (lf 4362346525)) (node (lf 1810635) (lf 1044957718224109576) (lf 1810635) (lf 1810635)) (node (lf 1941613) (lf 7453367386077380771848) (lf 1941613) (lf 1941613)) (node (lf 3440943) (lf 8707908135768241799218) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79174032212100) (lf 3473761) (lf 8707908146763358076998) (lf 79174032212100)) (node (lf 1466419) (lf 1135030259721961512) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1004400584847409194) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 8560262104693537964044) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187981) (lf 13422321708) (lf 1187981) (lf 1187981)) (node (lf 9224227824150620029098) (lf 9150666024534118629430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353181) (lf 1004423676336767044) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180221) (lf 990910671452045332) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237069845) (lf 9298086833846011674640) (lf 51129237069845) (lf 51129237069845)) (node (lf 1646789) (lf 9298167932724164952142) (lf 1646789) (lf 1646789)) (node (lf 15638257863) (lf 801715503818244104) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 8707709972986590625834) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 8265105201110486532124) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 882782499154460684) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 765688905285664780) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 882806689819557944) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 7453367414664683094076) (lf 1204357)) (node (lf 57727112241161) (lf 123151745122344) (lf 57727112241161) (lf 57727112241161)) (node (lf 1974417) (lf 103358321360916) (lf 1974417) (lf 1974417)) (node (lf 1657395039200723048) (lf 7231889365801174908940) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 1116998268757737516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 1004423675128807474) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775325369) (lf 972870983906312212) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1243008891726479364) (lf 7895909104260166680592) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 139101174472891) (lf 963880284305670208) (lf 139101174472891) (lf 139101174472891)) (node (lf 17248821465) (lf 990902975072010314) (lf 17248821465) (lf 17248821465)) (node (lf 2105591) (lf 7305739406784581795878) (lf 2105591) (lf 2105591))) (node (node (lf 990895282853224602) (lf 1080949679992406044) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 110514274869385) (lf 122607895044152) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 7453250292487068925960) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522841) (lf 8707691962986127622194) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1155205) (lf 3162451) (lf 8560235109484052758588) (lf 1155205)) (node (lf 128654538793098) (lf 1080966172666970152) (lf 128654538793098) (lf 128654538793098)) (node (lf 14564352197) (lf 129757338238996) (lf 14564352197) (lf 14564352197)) (node (lf 8255332435) (lf 7305739392490930634764) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973579) (lf 3449251) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023607) (lf 1135026961187029036) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1062972119954849848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 891813885987192852) (lf 8255135803) (lf 8255135803))) (node (node (lf 5972877333) (lf 819734300642869264) (lf 5972877333) (lf 5972877333)) (node (lf 1564847) (lf 963883583377424462) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1044957723592818776) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 7969885243834116915238) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 9297942725255005323292) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 846751503112175624) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960491) (lf 8117396129536604045320) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 8707746006181656166450) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 8560262135479863541828) (lf 11208351879)) (node (lf 11745419407) (lf 963883575726948392) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151174) (lf 1004413778718703654) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1675407239156768868) (lf 7305793435686459179020) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1224988445433233416) (lf 3506559) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 32439015923739) (lf 9150449851752004452406) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 103361878155324) (lf 14832853149) (lf 14832853149)) (node (lf 70926889492573) (lf 909834881834975252) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107389979) (lf 900825488254566416) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 1117015866312949856) (lf 614467) (lf 614467)) (node (lf 1941733) (lf 6272523563778688778248) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 7231952432688632627242) (lf 3162371) (lf 3162371))) (node (node (lf 794657) (lf 927851484870721564) (lf 794657) (lf 794657)) (node (lf 13624713357) (lf 122604674252808) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930605) (lf 8707745983091911983112) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162419) (lf 7305757431078695960632) (lf 3162419) (lf 3162419)))) (node (node (node (lf 109960827576454) (lf 3162467) (lf 1044953868591235160) (lf 109960827576454)) (node (lf 12550856883) (lf 109962840096812) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 1004410480452206634) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 8707908114877520871436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 138546787147820) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 9150449853951027707962) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1062972120760156228) (lf 778327) (lf 778327)) (node (lf 1153060609606910172) (lf 1062970465587003412) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51129505521677) (lf 9298122862643030704144) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990151) (lf 9150566962934502342742) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 909801896485748744) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 8560172049193664806954) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 8265123215508996046876) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 945832893937762316) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 882782497342128140) (lf 7584210991) (lf 7584210991)) (node (lf 3309885) (lf 891813889074315320) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 8117540271112959230008) (lf 90117)) (node (lf 88859811120685952352403462) (lf 9150666010240467468316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092016033906830) (lf 1044957718492545036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 1062926485121302540) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 3178857) (lf 1062977063193772136) (lf 2885787659)) (node (lf 1089973376620322962) (lf 1080963973643681836) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15101272279) (lf 1062972119015325738) (lf 15101272279) (lf 15101272279)) (node (lf 70926621122665) (lf 828753594659684372) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422740499) (lf 138551887888419) (lf 3422740499) (lf 3422740499)) (node (lf 68723570860077) (lf 1135017069743407162) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 1004421477447696454) (lf 1827023) (lf 1827023)) (node (lf 1153060608667254972) (lf 6789167522324991524902) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 85837127537679366701088780) (lf 9298239956233342550032) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 9298276023513268551766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 74774575480840) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 8560262121186212380714) (lf 3457297) (lf 3457297)))) (node (node (node (lf 873778601320824964) (lf 3342663) (lf 8707746011679214305340) (lf 873778601320824964)) (node (lf 1333122668064743432) (lf 1116988373152940072) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 50033618214931) (lf 122608700391444) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177961) (lf 6789203536828359393292) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617327796375) (lf 131954818023468) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 882806688410271800) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186392) (lf 828760191729549332) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 712727) (lf 79167790317584) (lf 712727) (lf 712727)) (node (lf 16980123837) (lf 1135017070146060352) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 111058459811914) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 8707691956389057855526) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 864776894657429532) (lf 270351) (lf 270351)) (node (lf 119310502125705) (lf 122610311200831) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579048063176) (lf 6789203534629336137736) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522845) (lf 7748479285549995622450) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 8560280145480326545468) (lf 2617319431)) (node (lf 59927477723149) (lf 1008911876090232872) (lf 59927477723149) (lf 59927477723149)) (node (lf 14765719762) (lf 860280998456541222) (lf 14765719762) (lf 14765719762)) (node (lf 16846315731) (lf 8560117989505461846028) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 3375485) (lf 5301723143) (lf 5301723143)) (node (lf 66524816023593) (lf 1135039055815114796) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 909830485197799484) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 1062950674377408532) (lf 16846315739) (lf 16846315739))) (node (node (lf 5973155861) (lf 1080943082922672144) (lf 5973155861) (lf 5973155861)) (node (lf 11806492703664705601568) (lf 1135020369217814606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1089999768121016514) (lf 1062970465587028060) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8657838145) (lf 8707908129171172032550) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 7084387479601361141788) (lf 1564823) (lf 1564823)) (node (lf 12175328519691862294538) (lf 909801897895477256) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726091) (lf 7453331357280361742344) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 945853786067976242) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3244381) (lf 990899677946413124) (lf 1122313)) (node (lf 16174817455) (lf 1080981565829988392) (lf 16174817455) (lf 16174817455)) (node (lf 135804250415315) (lf 1044940128051331110) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896983) (lf 8707745985290935238668) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956873) (lf 109961632047132) (lf 9731956873) (lf 9731956873)) (node (lf 103916399648939) (lf 1117002670965456950) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304989) (lf 909834883244310596) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 107759924707348) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 1008916277358231568) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 8265105228598277226574) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 7969624018563054534664) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 8707691958588081111082) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 1117002669220626460) (lf 12953329821) (lf 12953329821)) (node (lf 1613965) (lf 765688908842614796) (lf 1613965) (lf 1613965)) (node (lf 13429788193594314358828) (lf 972852294088065032) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359031) (lf 8707709980683172020280) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 8560280143281303289912) (lf 90119)) (node (lf 100067236438150) (lf 100059182366760) (lf 100067236438150) (lf 100067236438150)) (node (lf 1695889) (lf 122604942688268) (lf 1695889) (lf 1695889)) (node (lf 1974385) (lf 6936723446222775697420) (lf 1974385) (lf 1974385))) (node (node (lf 2885902347) (lf 3178861) (lf 2885902347) (lf 2885902347)) (node (lf 1548473) (lf 109963645501484) (lf 1548473) (lf 1548473)) (node (lf 15101272265) (lf 846774592856358962) (lf 15101272265) (lf 15101272265)) (node (lf 70926621024345) (lf 1062940778772611092) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12013723795) (lf 702640709391581200) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311901) (lf 8855446063959214129210) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313249) (lf 1044957722384859206) (lf 70925010313249) (lf 70925010313249)) (node (lf 1056831) (lf 6789203551122010554406) (lf 1056831) (lf 1056831))) (node (node (lf 85837127663781805736230924) (lf 819740897712603164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489772093634) (lf 9298276025712291807322) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500738601) (lf 7231871349203642138632) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227925) (lf 1062942978333311018) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 8707755018878469062716) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 927841584031383592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512451469747699730) (lf 122609640030228) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1990771) (lf 7969795157547918180364) (lf 1990771) (lf 1990771))) (node (node (lf 9887652990688889487364) (lf 3228021) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651925158) (lf 1117005965339246636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 1004418177973239864) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302006923448) (lf 945853783786012692) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12282159251) (lf 927820693310341136) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 9150548936441364922432) (lf 532543) (lf 532543)) (node (lf 876611) (lf 1004423677276291154) (lf 876611) (lf 876611)) (node (lf 2023615) (lf 8117414160427787976742) (lf 2023615) (lf 2023615))) (node (node (lf 516119) (lf 981870486713892892) (lf 516119) (lf 516119)) (node (lf 13490495625) (lf 122604673466376) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465800) (lf 8707664918298619166728) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473695) (lf 8707709977384637136946) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617434119) (lf 3539287) (lf 1044938475428446268) (lf 2617434119)) (node (lf 1433647) (lf 113263120072744) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 860288695038050342) (lf 1761367) (lf 1761367)) (node (lf 68727597867123) (lf 7305757406889440149516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 3473789) (lf 13892706443) (lf 13892706443)) (node (lf 12953526455) (lf 1008916279371497518) (lf 12953526455) (lf 12953526455)) (node (lf 1567320846287716380) (lf 990895278490615868) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846119099) (lf 909830483788398612) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330573028833030750228) (lf 900819990696345616) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 17248559293) (lf 1117010368754810966) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 1062977062656868447) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 6936777505910978658346) (lf 17249050817) (lf 17249050817))) (node (node (lf 1318945) (lf 9150422815860589019164) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 990866691188293640) (lf 14698504331) (lf 14698504331)) (node (lf 16846250187) (lf 8560136001704948105224) (lf 16846250187) (lf 16846250187)) (node (lf 3391789) (lf 8560280139982768406578) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1140924421) (lf 3375457) (lf 8560262136579375169606) (lf 1140924421)) (node (lf 16107552912) (lf 1117012562409111592) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 105014501474342) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 7969903243938975268876) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 100059182366755) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109995) (lf 8855446061760190873654) (lf 138001260109995) (lf 138001260109995)) (node (lf 2072797) (lf 972885278027612228) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672121417788) (lf 1062960569982205972) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 7896134284241535614992) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 9298140911126400680014) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 630578722407284744) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7969840210036866383914) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 8855364982673246896156) (lf 15101075617) (lf 15101075617)) (node (lf 15906414733) (lf 1004403881369075724) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 1044909888126124040) (lf 16980517101) (lf 16980517101)) (node (lf 3326265) (lf 8117450199120411656248) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1044936276405190712) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 113254932512808) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646737) (lf 122607492284436) (lf 1646737) (lf 1646737)) (node (lf 13577380161132323242088) (lf 8707610877302113878028) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 3342701) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 109964048203820) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1004413779524010034) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 846770192460890132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 7084252365015470014480) (lf 14161436819) (lf 14161436819)) (node (lf 11658900736126696652828) (lf 9298239979323086733370) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 12987084341976450695200) (lf 945866978798223434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909375) (lf 801732000922091558) (lf 909375) (lf 909375))) (node (node (lf 121506840682637) (lf 927827290380107804) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 9298276037806919712880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 6789167505832317108232) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375385) (lf 7969822200036403380274) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 8560199080687033729084) (lf 9463472261)) (node (lf 129205167055019) (lf 1135007169977434152) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569875) (lf 127558314950676) (lf 14698569875) (lf 14698569875)) (node (lf 7852679219) (lf 801717707270930444) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537279629) (lf 3252619) (lf 10537279629) (lf 10537279629)) (node (lf 1515577) (lf 1008926169741606956) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 990893079467360312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 97864319909908) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 1080943082922639376) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 9298167925027583557696) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 122609640308818) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 7969876236634862157862) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 1134992876326191132) (lf 1319055) (lf 1319055)) (node (lf 15638012041) (lf 1004400582565707784) (lf 15638012041) (lf 15638012041)) (node (lf 7315742795) (lf 7453313342881852227592) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 7969876243231931924530) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3293529) (lf 8117477227315245695044) (lf 10134560903)) (node (lf 11745452199) (lf 131954818023464) (lf 11745452199) (lf 11745452199)) (node (lf 65426781003847) (lf 882810541465698342) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675407239156768882) (lf 8560136003903971360780) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 9150512897748741242926) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890977949) (lf 1062954528037240892) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084829) (lf 1062952873400696852) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959660571) (lf 8855274904083629555728) (lf 3959660571) (lf 3959660571)) (node (lf 9445602264933595545760) (lf 1117012567778066522) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906709733) (lf 129750157590623) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 8560090984400371990570) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830173) (lf 8265006121918684200988) (lf 6509830173) (lf 6509830173)) (node (lf 1941707) (lf 1062924286098661384) (lf 1941707) (lf 1941707)) (node (lf 68727060930667) (lf 7969876220142187741192) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 1044932977870307378) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900799099506311300) (lf 3490145) (lf 1044943972986585158) (lf 900799099506311300)) (node (lf 11289920815357227327522) (lf 1117024657037197352) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002144061472918) (lf 828755794152849450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 8707836057283482812428) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715081) (lf 131948911886371) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150620029082) (lf 9298276005921082507318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1044942872669577284) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1044953867785797652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143888187405) (lf 8265105194513416765456) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613957) (lf 9298239990318203011150) (lf 1613957) (lf 1613957)) (node (lf 15638257831) (lf 828737101985120264) (lf 15638257831) (lf 15638257831)) (node (lf 3195149) (lf 846770196219133994) (lf 3195149) (lf 3195149))) (node (node (lf 417827) (lf 8855401011470265925660) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 1004410478438940684) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211051) (lf 801717702841499660) (lf 7584211051) (lf 7584211051)) (node (lf 3473723) (lf 7969885253729721565240) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 7748515319844572790844) (lf 1597573)) (node (lf 57728185999369) (lf 131948911886376) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079625) (lf 105015977410580) (lf 16175079625) (lf 16175079625)) (node (lf 1657395039200706664) (lf 7453250294686092181516) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476885643) (lf 3408241) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 1135012667535654956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 1044957721042681906) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185305) (lf 990885382684229652) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237015) (lf 8264843985735028801552) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 981894682815184960) (lf 12685107357) (lf 12685107357)) (node (lf 15101272225) (lf 1004423676739420234) (lf 15101272225) (lf 15101272225)) (node (lf 2105583) (lf 7453313359374526644262) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 1116978477548240924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14564270279) (lf 122608163479612) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 7969759126551875895304) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375389) (lf 828760195756130354) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3195219) (lf 8117540273311982485564) (lf 1613957)) (node (lf 128655344099466) (lf 1116994970222805032) (lf 128655344099466) (lf 128655344099466)) (node (lf 14832787653) (lf 7785144340) (lf 14832787653) (lf 14832787653)) (node (lf 8255332403) (lf 7453313345080875483148) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973575) (lf 3506553) (lf 1140973575) (lf 1140973575)) (node (lf 3825655849) (lf 1080987063388209196) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956382669815962) (lf 101162855161912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 909828284765110292) (lf 16980599027) (lf 16980599027))) (node (node (lf 5972877321) (lf 864770297587662864) (lf 5972877321) (lf 5972877321)) (node (lf 1581121) (lf 981897981886939214) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1062968266563772504) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 8560262118987189125158) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 900819991501651996) (lf 1269903) (lf 1269903)) (node (lf 58829174300683) (lf 1004406080123928584) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255266891) (lf 8560117987306438590472) (lf 8255266891) (lf 8255266891)) (node (lf 3375401) (lf 882803391284674610) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 8707836088069808390212) (lf 13355835527)) (node (lf 16040452263) (lf 1008919572671741992) (lf 16040452263) (lf 16040452263)) (node (lf 103366625961301253300994070) (lf 1004418176765280294) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 7453367388276404027404) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784716) (lf 3539327) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 67623924949035) (lf 9298023804341949300790) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353243) (lf 103361878417468) (lf 16980353243) (lf 16980353243)) (node (lf 70926889492541) (lf 972885277557686292) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537361555) (lf 7896071233846752313360) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 1135030264822464608) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 6567671468958578475016) (lf 1876165) (lf 1876165)) (node (lf 3187075) (lf 7453313361573549899818) (lf 3187075) (lf 3187075))) (node (node (lf 4362346513) (lf 963880281889751068) (lf 4362346513) (lf 4362346513)) (node (lf 15906611403) (lf 76972189450252) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314408036) (lf 882780301540491272) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227955) (lf 7453331383668640809016) (lf 3227955) (lf 3227955)))) (node (node (node (lf 109960827576452) (lf 3195235) (lf 1062968267100749912) (lf 109960827576452)) (node (lf 12282388627) (lf 837769590141796396) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 1004418177033715754) (lf 6510288983) (lf 6510288983)) (node (lf 9150697582724241866934) (lf 1044912087149379596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675923) (lf 119860189937699) (lf 1543675923) (lf 1543675923)) (node (lf 35738222026797) (lf 9298023806540972556346) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 107759924928580) (lf 778319) (lf 778319)) (node (lf 1153060609606910140) (lf 120954064437268) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 33537050976269) (lf 8855446040869469945872) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 8855446079352376918102) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 972852292208459784) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 882798993238163498) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 9150566931048665137180) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339913230) (lf 1004418175020449804) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 909804095509004300) (lf 7449960527) (lf 7449960527)) (node (lf 3326269) (lf 7969903268128231079992) (lf 3326269) (lf 3326269)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 8560262128882793775160) (lf 155653)) (node (lf 100617059360903) (lf 9298239962830412316700) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695945) (lf 1062926485121916940) (lf 1695945) (lf 1695945)) (node (lf 16175194287) (lf 76973598736396) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033271307) (lf 3211625) (lf 5033271307) (lf 5033271307)) (node (lf 12685090995) (lf 1116992771199516716) (lf 12685090995) (lf 12685090995)) (node (lf 14564384969) (lf 122606955954218) (lf 14564384969) (lf 14564384969)) (node (lf 66528306077785) (lf 846767993437601812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422773267) (lf 1080987063388209187) (lf 3422773267) (lf 3422773267)) (node (lf 68723570860061) (lf 8265105217603160948794) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 990900776048754758) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 6936741474914936373286) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 9298275985030361579536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 8855446081551400173658) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243881) (lf 6272640657369000624136) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490065) (lf 8707836073776157229098) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3162443) (lf 882808888842813500) (lf 1089541)) (node (lf 1400875) (lf 1135002771930857512) (lf 1400875) (lf 1400875)) (node (lf 63228026183699) (lf 122608834625556) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974509) (lf 6936777489418304241676) (lf 1974509) (lf 1974509))) (node (node (lf 24740957888523) (lf 3539313) (lf 24740957888523) (lf 24740957888523)) (node (lf 135801968418983) (lf 136352864600108) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 1004410481391730744) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315186360) (lf 846774590507466772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3691175955) (lf 837748699420753936) (lf 3691175955) (lf 3691175955)) (node (lf 139101174472861) (lf 7896134310629814681664) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 122609103437898) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 828753598686363686) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 109961632120860) (lf 221207) (lf 221207)) (node (lf 128106595147913) (lf 127558314950719) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465828) (lf 6936777487219280986120) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 7969840214434912895026) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 8707854098070271393852) (lf 4764803079)) (node (lf 1351139265865949226) (lf 1080969471201902632) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14497235140) (lf 1004396186532397094) (lf 14497235140) (lf 14497235140)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 3391869) (lf 5301985295) (lf 5301985295)) (node (lf 8120705081) (lf 1135043453861691436) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 1004413780195098684) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 101162854842388) (lf 16846315707) (lf 16846315707))) (node (node (lf 5973155873) (lf 1116971880478507024) (lf 5973155873) (lf 5973155873)) (node (lf 11806492703664705568800) (lf 981902379933450326) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 1062972122370768988) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 1044926380800540710) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 900822190524940316) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 1004413776705437704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 7748479262460251439112) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 8560262125584258891826) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1140924423) (lf 3277149) (lf 8707908145663846449220) (lf 1140924423)) (node (lf 16174669969) (lf 1117010363385823272) (lf 16174669969) (lf 16174669969)) (node (lf 119311441748119) (lf 1044957720237375526) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 882782500563746828) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187983) (lf 2953117731) (lf 1187983) (lf 1187983)) (node (lf 103916399583387) (lf 1135017069474971702) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 1004413780731969604) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 1062958370958917652) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 1080973871396290576) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 9150548944137946316878) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8117197971152999383048) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 828755797709619242) (lf 3293443) (lf 3293443))) (node (node (lf 15100813469) (lf 1135017067730141212) (lf 15100813469) (lf 15100813469)) (node (lf 1941725) (lf 801717705861644300) (lf 1941725) (lf 1941725)) (node (lf 139104396091627) (lf 8707854069482969071624) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 846777892800528440) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 8707854095871248138296) (lf 155655)) (node (lf 126456052433063) (lf 102258474057768) (lf 126456052433063) (lf 126456052433063)) (node (lf 13893181585) (lf 105014500835348) (lf 13893181585) (lf 13893181585)) (node (lf 62129856946281) (lf 7231871351402665394188) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033385995) (lf 3244397) (lf 5033385995) (lf 5033385995)) (node (lf 12617973938) (lf 1080966172666970156) (lf 12617973938) (lf 12617973938)) (node (lf 16711950553) (lf 1004406082942500914) (lf 16711950553) (lf 16711950553)) (node (lf 66527500640313) (lf 91267250044948) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 702640709660016656) (lf 14161207443) (lf 14161207443)) (node (lf 68723570745373) (lf 9150593969139103825978) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695256) (lf 1062958370959122502) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007735) (lf 6936777503711955402790) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186381) (lf 837755296490520604) (lf 103914386186381) (lf 103914386186381)) (node (lf 7896134315035445444742) (lf 9150666047623862812768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 7969741112153366380552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277077) (lf 7231952437086679138354) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 891816088097570876) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 1008906378532012072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512453668770955282) (lf 122610042732564) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986913395) (lf 8117369110137863028748) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887652997285959254020) (lf 3277173) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653869361651925142) (lf 1008923970718318636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 972878680487878712) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058409375531192) (lf 972875381952888852) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14429642899) (lf 963849490866176016) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 8265123235300205346880) (lf 516155) (lf 516155)) (node (lf 876579) (lf 1044957723190165586) (lf 876579) (lf 876579)) (node (lf 1958111) (lf 8560136018197622521894) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 1008892084880769052) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119310502109321) (lf 860278797419986952) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621449416) (lf 801715508247674888) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490079) (lf 846774594265645106) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3178841) (lf 1062952873937961020) (lf 4764917767)) (node (lf 61026049777679) (lf 117661166649384) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106587207) (lf 1004403883113906214) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867109) (lf 7453331359479384997900) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222791) (lf 3506557) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 1080973873409556526) (lf 16711622839) (lf 16711622839)) (node (lf 1567320846489067548) (lf 1004423675799896124) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9298289549712696230074) (lf 972880879511109652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330573028833030750216) (lf 9150404794865009737744) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 12953526433) (lf 1135024767264325718) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 1062977070374420584) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 7231925411090868355114) (lf 17249018097) (lf 17249018097))) (node (node (lf 270365) (lf 9297996768450533867548) (lf 270365) (lf 270365)) (node (lf 8634058124478159274122) (lf 1004423672310235144) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 8707709954294892953608) (lf 16846250155) (lf 16846250155)) (node (lf 3440941) (lf 8707854092572713254962) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2751602697) (lf 3408225) (lf 8707836089169320017990) (lf 2751602697)) (node (lf 131954281660560) (lf 1080987063388209192) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571270) (lf 91267250511910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 909804098328018956) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 100060054863916) (lf 10805715085) (lf 10805715085)) (node (lf 138001260044443) (lf 9150593966940080570422) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810589) (lf 1004421477313478724) (lf 1810589) (lf 1810589)) (node (lf 114852675792886373586534460) (lf 111058459639828) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15944730714125) (lf 8265069165716397735952) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 8855446074954330406990) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040927463) (lf 747672307484491784) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 8117414162626811232298) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453062800) (lf 9150512887853136592924) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15906611341) (lf 846753702135431180) (lf 15906611341) (lf 15906611341)) (node (lf 16980484325) (lf 1062924286635638792) (lf 16980484325) (lf 16980484325)) (node (lf 3359035) (lf 8560172056890246201400) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1062950674914705464) (lf 1106053)) (node (lf 31338833174537) (lf 117653515894824) (lf 31338833174537) (lf 31338833174537)) (node (lf 1974497) (lf 101159298072596) (lf 1974497) (lf 1974497)) (node (lf 1657386792662171752) (lf 747674511742386188) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258023) (lf 1008911876090232876) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 1004421476105519154) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456473) (lf 882798990016725012) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1946329107) (lf 900805697044971536) (lf 1946329107) (lf 1946329107)) (node (lf 12953559227) (lf 9298276008120105762874) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450662432) (lf 1004418179181199434) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 115457138689183988937637950) (lf 6936804525309719674918) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 846764701413228684) (lf 963856087935942684) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490512069) (lf 14965792788) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860044840) (lf 6936741458422261956616) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424537) (lf 8117396152626348228658) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122437) (lf 3490127) (lf 8707773033276978577468) (lf 1122437)) (node (lf 102266259726474) (lf 109963645501480) (lf 102266259726474) (lf 102266259726474)) (node (lf 8929206034056095482002) (lf 129755190755348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896979) (lf 6936804511016068513804) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246853) (lf 3375481) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558569) (lf 1080983764853276716) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 1004423675531460664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 846777889042399252) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 1116971880478474256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 9150666030031676768320) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 990910671653404760) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 8707745999584586399782) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 900815593455075356) (lf 1564833) (lf 1564833)) (node (lf 8560262138234951729288) (lf 828737102455177224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 7748461248061741924360) (lf 7315742763) (lf 7315742763)) (node (lf 3260711) (lf 8117450195821876772914) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 8707773037675025088580) (lf 11208302727)) (node (lf 11745452175) (lf 136352864600104) (lf 11745452175) (lf 11745452175)) (node (lf 47834326425623) (lf 1004410480183771174) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675405039932162148) (lf 8707709956493916209164) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9346855575561) (lf 3408255) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 900825490804703286) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 1062952873400983612) (lf 1810651) (lf 1810651)) (node (lf 68727732084797) (lf 103361878130708) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 9150422809263519252496) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 1135026966287581274) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 630578715964833800) (lf 1908965) (lf 1908965)) (node (lf 17248821441) (lf 801734199945347114) (lf 17248821441) (lf 17248821441))) (node (node (lf 270353) (lf 8855301932278463594524) (lf 270353) (lf 270353)) (node (lf 1663117) (lf 1062972116733624328) (lf 1663117) (lf 1663117)) (node (lf 62129722712109) (lf 8117450172732132589576) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506479) (lf 1062947376379822130) (lf 3506479) (lf 3506479)))) (node (node (node (lf 900799099506311300) (lf 3514795) (lf 1044946172009840714) (lf 900799099506311300)) (node (lf 11289920813158002606098) (lf 1135039055815114792) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 1004406082405629994) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 972854493111320588) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187977) (lf 136347495268387) (lf 1187977) (lf 1187977)) (node (lf 9224227824150619963546) (lf 900825491073138746) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 1044957722250641476) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 1062968266563715092) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537319477269) (lf 8855401004873196158992) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 9298276019115222040654) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 846751500763037704) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 7453367404769078444074) (lf 3244301) (lf 3244301))) (node (node (lf 1876101) (lf 9150548916650155622428) (lf 1876101) (lf 1876101)) (node (lf 43435743043599) (lf 1004411577950584844) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 828739301008375820) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 8117459206319666413624) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 7969876248729490063420) (lf 1138823)) (node (lf 1333096278779019272) (lf 136347495268392) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 15101141137) (lf 103360468844564) (lf 15101141137) (lf 15101141137)) (node (lf 132507192107241) (lf 7969759128750899150860) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624369291) (lf 3441009) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 113263120072748) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1062972119552196658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1044928579017981972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 188435) (lf 8855139796094808195088) (lf 188435) (lf 188435)) (node (lf 16980091067) (lf 1008916280579457088) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191840) (lf 1044946171204460618) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105567) (lf 7969822193439333613606) (lf 2105567) (lf 2105567))) (node (node (lf 990895282651873420) (lf 1134992876326158364) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15638012103) (lf 122608834625599) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803301) (lf 8560054936911655288840) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 7231970451485188653106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3227987) (lf 8560262131081817030716) (lf 1105927)) (node (lf 33538124898317) (lf 1135009369000722472) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832836805) (lf 12818743316) (lf 14832836805) (lf 14832836805)) (node (lf 7718199347) (lf 7748461250260765179916) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 3539321) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136297) (lf 1117015860944044076) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 122607895478328) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 972878680487821332) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214764553) (lf 109960826814480) (lf 2214764553) (lf 2214764553)) (node (lf 11806208975238779568160) (lf 1008919579651211342) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 122610042962008) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 8707836071577133973542) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 8264961085922410414108) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 882780300131205128) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 8707691939896383438856) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 8117477217419641045042) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 972885279436898372) (lf 11208417415)) (node (lf 96218744414351) (lf 1117005965339246632) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 1004421475300212774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147507) (lf 7969876222341210996748) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971784712) (lf 1008885487810928656) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 94905178124558541550665754) (lf 927851486615552054) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 122608163913788) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 990899676335603732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 8265006115321614434320) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 1117024662405972080) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 7969822195638356869162) (lf 3219847) (lf 3219847))) (node (node (lf 6509830161) (lf 981894680399265820) (lf 6509830161) (lf 6509830161)) (node (lf 14832722061) (lf 122604941901836) (lf 14832722061) (lf 14832722061)) (node (lf 13429734148749317144620) (lf 909801899304763400) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277107) (lf 7969840217733447778360) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1138699) (lf 3260771) (lf 8707908158857985982556) (lf 1138699)) (node (lf 16308953267) (lf 864791188308672556) (lf 16308953267) (lf 16308953267)) (node (lf 8120901719) (lf 1004423674591936554) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 1062926485658894348) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 123158724870179) (lf 1812111379) (lf 1812111379)) (node (lf 35738222026781) (lf 1008916280176803898) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 122608700784708) (lf 1843423) (lf 1843423)) (node (lf 1153060609606779068) (lf 1062977062656868372) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51129237020685) (lf 9150593946049359642640) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 9150593984532266614870) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 990866690986377224) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 8560199070791429079082) (lf 3375377) (lf 3375377))) (node (node (lf 56628540137479) (lf 8855446047466539712540) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893198023) (lf 1004421473555382284) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 972854491231715340) (lf 7449927727) (lf 7449927727)) (node (lf 3350935) (lf 8117477220718175928376) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 8707836081472738623544) (lf 286725)) (node (lf 127005875364007) (lf 9298275991627431346204) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843407) (lf 1062972117002059788) (lf 1843407) (lf 1843407)) (node (lf 16040714415) (lf 6272640659568023879692) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 3309929) (lf 2885804043) (lf 2885804043)) (node (lf 1515699) (lf 1135007169977434156) (lf 1515699) (lf 1515699)) (node (lf 16711885015) (lf 1004403883919212594) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077753) (lf 882796790993436692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 1117015860944044067) (lf 5570256915) (lf 5570256915)) (node (lf 35738221912093) (lf 9150548933142830039098) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313305) (lf 1004423676470984774) (lf 70925010313305) (lf 70925010313305)) (node (lf 1056887) (lf 8560054953404329705510) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 85764860084252) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 9150593986731289870426) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 6789149491433807593480) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522833) (lf 8707908131370195288106) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3195211) (lf 7453376421863937851452) (lf 872488965)) (node (lf 32438747504683) (lf 864791188308672552) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668972421186) (lf 111057050353684) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1974505) (lf 7231925394598193938444) (lf 1974505) (lf 1974505))) (node (node (lf 24740957921293) (lf 3178869) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968320663) (lf 138551887888428) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 1004411580903374904) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315055288) (lf 882803388063301652) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5838659603) (lf 864770297587630096) (lf 5838659603) (lf 5838659603)) (node (lf 16980091037) (lf 8265069192104676802624) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 1004421478253002834) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 7231970444888118886438) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 927827290380140572) (lf 221199) (lf 221199)) (node (lf 14564270277) (lf 630578720997998600) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461640) (lf 7231925392399170682888) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408159) (lf 8117414167024857743410) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 990895279899902012) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 1116998268757737512) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14765670596) (lf 860285396503117862) (lf 14765670596) (lf 14765670596)) (node (lf 16309182643) (lf 828739305035202572) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 3416479) (lf 11745239183) (lf 11745239183)) (node (lf 8120639529) (lf 9150449847353957941294) (lf 8120639529) (lf 8120639529)) (node (lf 1567320846489067610) (lf 1004418178241675324) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250203) (lf 882808885621522452) (lf 16846250203) (lf 16846250203))) (node (node (lf 5973155849) (lf 1134986279256424464) (lf 5973155849) (lf 5973155849)) (node (lf 12953559225) (lf 1008923977697722454) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 120954064461916) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 1062940779310055462) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826959) (lf 8264979100320919928860) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 1004418174752014344) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 7969840191345168711688) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 8707836078174203740210) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541129293831) (lf 3293533) (lf 1044942873474957380) (lf 22541129293831)) (node (lf 12886327440) (lf 1135024762163740712) (lf 12886327440) (lf 12886327440)) (node (lf 119311441649815) (lf 1062954526560845862) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 8560181039900245147660) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 4496654376) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001394393259) (lf 8265105215404137693238) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 945863680263340100) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419772) (lf 108859436351508) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 1117002668415320080) (lf 14698373275) (lf 14698373275)) (node (lf 178127595151426) (lf 9298122896727891165262) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449927751) (lf 8559919828922833928200) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 7231970447087142141994) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 7896134290838605381660) (lf 12953329809) (lf 12953329809)) (node (lf 1810573) (lf 1004400582834143244) (lf 1810573) (lf 1810573)) (node (lf 16980484331) (lf 990866692597579784) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 7453367412465659838520) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 990893080876646456) (lf 155659)) (node (lf 126455515504774) (lf 105557411594280) (lf 126455515504774) (lf 126455515504774)) (node (lf 1843401) (lf 122606686879764) (lf 1843401) (lf 1843401)) (node (lf 70926084186217) (lf 7969741114352389636108) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033517067) (lf 3260781) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 1116994970222805036) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 1004410480989077554) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950943288) (lf 801734195516096532) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013756563) (lf 6420169578360718196752) (lf 12013756563) (lf 12013756563)) (node (lf 11658630518499585654812) (lf 9298167921729048674362) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 12986944728738600517664) (lf 108859436556358) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1007727) (lf 7231925408891845099558) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230797) (lf 864776894657396764) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 9298240000213807661152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044900) (lf 8707610875103090622472) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 7453313365971596410930) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 7969903270327254335548) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1080963973643681832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 120952655151124) (lf 14698602707) (lf 14698602707)) (node (lf 8255348851) (lf 8560090967907697573900) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537246859) (lf 3309941) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651826838) (lf 1080981565829988396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 972882535221231672) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615731) (lf 1044932977064558612) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 981863889644093456) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 8855446067257749012544) (lf 516151) (lf 516151)) (node (lf 942147) (lf 1062964968028889170) (lf 942147) (lf 942147)) (node (lf 9445859000902036996286) (lf 8707709970787567370278) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 1080949679992438812) (lf 1319067) (lf 1319067)) (node (lf 15638143177) (lf 1004393985495842824) (lf 15638143177) (lf 15638143177)) (node (lf 1925227) (lf 6936804508817045258248) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 7453367409167124955186) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 7453376426261984362564) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 119860189937704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254343) (lf 860290894061338662) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172250681444) (lf 7969840193544191967244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 3539325) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184567) (lf 1117002670428586030) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 1044938474622804028) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 990895278289027092) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028833030733832) (lf 900822189719633936) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 17248559289) (lf 1008926176720978010) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 127551134302303) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 7453286339975785627690) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 900825489059872796) (lf 2214830097) (lf 2214830097)) (node (lf 1663173) (lf 1044909887320743944) (lf 1663173) (lf 1663173)) (node (lf 15772246187) (lf 846751504521461768) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 990889782341763122) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 972886378948526150) (lf 9740061023700435124228)) (node (lf 16107700368) (lf 1117015860944044072) (lf 16107700368) (lf 16107700368)) (node (lf 8191327264458147414166) (lf 122606687518758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 8117540246923703418892) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 13422133283) (lf 10805715085) (lf 10805715085)) (node (lf 7010609527555859234970) (lf 9298167919530025418806) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 990899676537126980) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 115456506216468) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537051025429) (lf 9150512881256066826256) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459221259480481796) (lf 9150593980134220103758) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 765686706262409224) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 8560136020396645777450) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 9298086840443081441308) (lf 319523) (lf 319523)) (node (lf 1062970471896088716) (lf 1004406080392364044) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135039063399416036) (lf 747674506507747340) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391803) (lf 8707746009480191049784) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7305793462074738245692) (lf 1138821)) (node (lf 57728185999399) (lf 119852807585832) (lf 57728185999399) (lf 57728185999399)) (node (lf 1843345) (lf 122607894986772) (lf 1843345) (lf 1843345)) (node (lf 1657395039200723052) (lf 6789167508031340363788) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 93694038668630720082395158) (lf 1080969471201902636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978123) (lf 990889780932476978) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 909820588183601172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946329093) (lf 7600761199080276983824) (lf 1946329093) (lf 1946329093)) (node (lf 106115557187741) (lf 927851487286640704) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101305049) (lf 972888576562495562) (lf 15101305049) (lf 15101305049)) (node (lf 2105595) (lf 7231952430489609371686) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084556) (lf 1008892084880736284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119310502125765) (lf 122606687084582) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860028456) (lf 7231889363602151653384) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490073) (lf 8560118010396182773810) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 909830486607085628) (lf 13221568645)) (node (lf 128655344124075) (lf 1008908577555300392) (lf 128655344124075) (lf 128655344124075)) (node (lf 14832836819) (lf 129749620613140) (lf 14832836819) (lf 14832836819)) (node (lf 7986896947) (lf 7231952416195958210572) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 3424633) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362543159) (lf 1117012562409111596) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675162) (lf 1062950674377465912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 882806686598234132) (lf 8255332443) (lf 8255332443))) (node (node (lf 1543675913) (lf 1134986279256391696) (lf 1543675913) (lf 1543675913)) (node (lf 1564855) (lf 9298239982621621616704) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1004423677678944344) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 882796794214907942) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 7895990175650529263644) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1004403881100640264) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 7969822176946659196936) (lf 7449960523) (lf 7449960523)) (node (lf 3309863) (lf 8560172053591711318066) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 909834884653596740) (lf 13355786375)) (node (lf 16040452267) (lf 138551887888424) (lf 16040452267) (lf 16040452267)) (node (lf 65426781003799) (lf 1004411579695415334) (lf 65426781003799) (lf 65426781003799)) (node (lf 1675407238955417700) (lf 846753703544717324) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 18143082815497) (lf 3441023) (lf 18143082815497) (lf 18143082815497)) (node (lf 33539064487979) (lf 8265006136212335362102) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 1062972120223285308) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558125) (lf 891820483057057812) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959644179) (lf 9297996761853464100880) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 1080987069293920352) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 6124949611188743929864) (lf 15906676933) (lf 15906676933)) (node (lf 9482761497348356702400) (lf 6936804527508742930474) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 532513) (lf 9298023790048298139676) (lf 532513) (lf 532513)) (node (lf 15906463941) (lf 74774576095240) (lf 15906463941) (lf 15906463941)) (node (lf 68726792478765) (lf 8560172030501967134728) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522863) (lf 7231970454783723536440) (lf 3522863) (lf 3522863)))) (node (node (node (lf 109960357789828) (lf 3539297) (lf 8707908156658962727000) (lf 109960357789828)) (node (lf 11289920815357025861650) (lf 1135043453861691432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 882798991828877354) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 990868891620835340) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 136347495456812) (lf 1319057) (lf 1319057)) (node (lf 9224227823600260169882) (lf 8265006138411358617658) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1062957271447494724) (lf 778331) (lf 778331)) (node (lf 139104127525053) (lf 118755041148948) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129505521685) (lf 9150548910053085855760) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687948871) (lf 8265123247394833252438) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 882780298318872584) (lf 16040911015) (lf 16040911015)) (node (lf 3260685) (lf 8117450191423830261802) (lf 3260685) (lf 3260685))) (node (node (lf 1867908) (lf 9298122869240100470812) (lf 1867908) (lf 1867908)) (node (lf 61028197556239) (lf 909804096918732812) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584211023) (lf 846753699786293260) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 8707755016679445807160) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 8117450201319434911804) (lf 1204359)) (node (lf 1333122668064743462) (lf 138546786959400) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1080987069697294480) (lf 122608163454996) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974511) (lf 8560054939110678544396) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 3457393) (lf 13624500363) (lf 13624500363)) (node (lf 101717107859607) (lf 117661166649388) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 105015306780722) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956054201) (lf 1062942977795899412) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 188423) (lf 9150287701274697891856) (lf 188423) (lf 188423)) (node (lf 139100906021021) (lf 1080973874617516096) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 1044957722653294666) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 8117396146029278461990) (lf 2105535) (lf 2105535))) (node (node (lf 990895282853224588) (lf 783712100156801052) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13490512009) (lf 122609103093823) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899593) (lf 8707628889501600137224) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473693) (lf 7305757427780161077298) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 8707836083671761879100) (lf 1006706695)) (node (lf 59927477723179) (lf 109964048203816) (lf 59927477723179) (lf 59927477723179)) (node (lf 120960776290500) (lf 7785406484) (lf 120960776290500) (lf 120960776290500)) (node (lf 16577880275) (lf 7969822179145682452492) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 3187075) (lf 5301739535) (lf 5301739535)) (node (lf 8120639543) (lf 1135030259721961516) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 1004410481660166204) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 990893079265738772) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825377289) (lf 927820693310373904) (lf 3825377289) (lf 3825377289)) (node (lf 11806492703664705601592) (lf 1080977173689270350) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 1044956066809110620) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 972868786762481702) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 9150404801462079504412) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 1004410478170505224) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960235) (lf 828737106011947016) (lf 16040960235) (lf 16040960235)) (node (lf 3522857) (lf 909824989048946738) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 8560280149878373056580) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 1135020364117164072) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 990883183862710310) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 8117450174931155845132) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971768328) (lf 85764860043292) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 94905178124558541550600218) (lf 1008916279908368438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843421) (lf 891820484734795844) (lf 1843421) (lf 1843421)) (node (lf 68727329366077) (lf 1044942872669356052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 927851484065415184) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 1135039060915486832) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 6936606350433440595976) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 8117396148228301717546) (lf 3252619) (lf 3252619))) (node (node (lf 6510092321) (lf 1008916278163537948) (lf 6510092321) (lf 6510092321)) (node (lf 1810629) (lf 860278797688422412) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314407980) (lf 8560262102494514708488) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309875) (lf 8117414170323392626744) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1006739467) (lf 3309923) (lf 1044956067614490716) (lf 1006739467)) (node (lf 12550824083) (lf 109963377033260) (lf 12550824083) (lf 12550824083)) (node (lf 8120967257) (lf 1044957720505810986) (lf 8120967257) (lf 8120967257)) (node (lf 66528440393833) (lf 765703198936973332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422724115) (lf 131954818023459) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311931) (lf 1080973874214862906) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 909835982755938374) (lf 1827035) (lf 1827035)) (node (lf 9445872513899808129212) (lf 127551134302228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51131384569877) (lf 9298167898639304491024) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 9298167937122211463254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 1044909887320129544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408145) (lf 8707773023381373927466) (lf 3408145) (lf 3408145))) (node (node (lf 88859811084653856798556166) (lf 9150593952646429409308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 990868890211549196) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 990868890009632780) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 8560199078488010473528) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p32115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc32b90c504ed1f6645f87d8a21f044c21a4299865e0a62356c6ad101d1db6195876c86d700ac1b5510586be016c0688392a1ff096c10750f9853a422a877c8d30f9d43b6436879d918e1e723b1c6610ec5439685d88308d7b1af435d8542a003055424f4ffb8bf218627f9c5f903f60942446c4f503be1db42898885900e21ce43a8872904b15543d8c03903ed1db60ef83448ec70cbc0fd85f904a206a414d419f8d72056416e419d833a06bc0cf475f8a66444c2f0475d81fe04623adc56b009e0e02356c8c10ed914c607583b300e90d9e87683671b6e43944128ffb06b215142ad85591fd2401c1b5880d101e1d6c3ae87b110f21db444285310d5a3c743af888d1fe6158c3b19110911b14ec29a8061210d1d8e29b853503e207cc7ae8f9304a608dc13c820c8ebf156c804853b0a7218c48879001086a135422446ad83de159410c804303fe01bc87f85908a6340241b38db721ca20947fd83590ab63fa42a28559200e0dac406875b1072112c35690ef10261d8c45688110ebe22343d885b30a7614dc0fa82891fba1b7c2ed91010cae196411f82430a4e14c42c68f5d1c7e025411c90c70046092c78e803d03fd43be07c910f022610ac80046ad86ce36dc2ad8fe921ca20947fd83590a8a1564803836b101a1d6c43c90090a6a32bc7c990f103e618cc88885630aca3fcc8458f1c8d531ab438c86a8a1cb00ac87c4825904a0f3c7f4482587a20d94224452f9086234c3c943dd8dba17821b3d0f9104a14bc1ee854506ce20443af888d21ca38fc04a8f5d0ab243ba881d0b7101943be80488250c663e4c294900721de08fc88150ef8a8a43ba872d009104a18cc7c985310a5e14a4293855921ca401a877c5e10dbe440a872c02f220a0a241218fdc904b43bc1ee807d0a8a156c7f48355222e2034408875b0ebe21e441287751ff6027c04b8f5d1c7e07c42da802f048202ac29980d30ac643941cf8ff2a22f0d541b348258b660f742ad8fe906aa01f400e90090a8a209443c83c107e2446c7f985630a66445c0f891191eba3f7436f80950bc2090c71f511b8a7614d41cf838ea23307cc1448f92a22f0d542a2888d0ebe20441b351158a66444e44588bf10f144461ac85b30a65443e31886332002044c7c9510d8dba195a885c5b30bb944260b58118a20f0d541b748198b6a09042ee43dd87ba00d43e0c0f500e1128e075807087bb0f742ad8fe900623af21eed0090a8a14dc6578cb10ab63fa42ac90070f823d742518e3f047208ec12588191fba1b7c02b8ff300aa3c740f7856306ae00f41b58ebd101a2044409875b0ebe1d8c1ee87b1111a22b42ed81ff0b1a196240cc05300a2005407382e50391128e3e08f5d00aa3c742ad8fe90ab2401c02b8ff303de158c1ab803d2012151429b836b101a1d6c3ec881906fe0fc4251824304763f7416a82891f2618cc13b80ff1d79128e2a28559200e0dac0f790090a7614dc88285290b663fec1e688130ec615648038545094544162a2836b101a1d6c43c8559200e14cc88086330dbe3e4c881c2891fb91f062ad8fe90ab2401c2da80571fe60d5c80485450f823f7411f86df22030dac2f090fd902243ee459888c8f83015478e855b1fd2156480385b500ae3fcc0f783570a8a43f487d8e3f01060dac40688110eb61d7c3e08775111a08ac05585dd21ff092c069860b04d543ee0298051002a32bc65890fa81cf064407380b6a1fb014c0288015195e32c41208e3f21f703a405b8191031a072287cc55b1fd1439e29b82388947128c75e483f8dbe195a295d0e70f81128e41f88ad0946195c36e900287bb16cc7fd852b0a520f74871900310261b7487bc763115a195a87ac22d0f821d6c879c80d06dd43c633c8133055943be2ac9006a1db155480250eb81ea01d2874c82521cf22fc40650e58ab2401c2da855b1fd20d54804836b102243943af8ffb111a178436e83d120054396406875b104a01f42de83c107e220443af888d0ab2402480385e10bba1b74305900309be107a871c55100620dba870c1010231437e33c813308e143760e981ad0a221e94469886a8947124c251900121b70d6c318810108591e3644b878ca1b3048c32f814d0d26435e3cb88751175435635f84b680f7025405b407980f6005403c50d3875e168c868c6950d361cba2f1c29f0bbf017410845218bc614842ef50cf8b661782866ced505163b12865c2891d65432636482f0a18f02541298238a18b1f6445f88a6a16742cc3d850c38ab207da381c5030c0e100a380c7010e2e1c0a860c05f004542b61ce85a68f7308fc856476b8ed61ee285fc7b7104321a4410509da13a1f0285ec7150c32234485dc8d3113142e645f8824a16f1d6c40c50a3800e001485150b5903242ce45f8882a16322fc3e050af9036209a856c007000616d411547eb8ed61faa855c763107d42a62b1837ea14f164c852c75d1109428e16b863304ed1f763b187dc90371d7440d50a1905222cc41e509f8aaa07da84ec8bf11151ece46087b2905b15542ad855920c91d9e3b3882ca1371ce43485099917e1ec23e2c8b30f89425e2b28592a12b037c849c8710f0722843c15091825a04c4011508f825e04ac011508d817a0372845c0610421230e3f688d311854226195834284bb097411a5087872210141c9436986aa0da2842c1df0681) (ReplayFast.packedGroup 6 0x465a880c1ad110143ce06d86170f0f1e1c45250dd806602dc86cc01d00e143162a89184a1530e142395087817e0372842c735200313142884ad98fee21da518c7ed05b9289e374854d0dd5236e2a890f291b307c456c48d789ea437246ac35522010a560f7829491a707cc8624763857a1d8a468c47d21b1231e3999126918b153488643dd8a9a0f72446c32b11190db6015836c8ad30cc42b448c1944e28c245fc32b22490dbe1aa836e86d70d541b548b9806244ea459c5bd2221228627b900090eb0d5c85440e78066039a3aec0310eb914c6019853090d31d1437e434586560d12127c331049d08b60f8822c845f07c4117422b83e208aa1e2c3590789144e27a851286f70d5c1bd438186ae0e0214dc32f053508060f7820083ff07bc0ff420383de080a128c33104a10f061ac83c0852f0cbc14b427783e609da139c1f304e52176195908486830cac1a0433f86560cfa19ec32b0679202e1af908688570d6c215437d86ae0df21bfc35706fd0e0e1ab8382884f0d6c213442986b610a224fc4f7093d0fe627d83f88f53202c3d44809901620223fbc80b0fed1fa640587e88faf202c3eb47bf90161efa3ccc80b0f311e1e4058786835b21d40d647a190ea1e8241ac87510691ff643a885c8f0b21d43c2479790ea1e5a009c7fd00251fee3fe87fa8ef71ff43bd476f8ffa1dba3f0c7fd0fc11d96434876490cf21a4433485390d2214a3bcc8690ef1227e450889e9067228441947d391421f4a423c8b9108d22b646388c490af231c42b47ef918e1fba3e5c8c70f9521f6469887c8ed3234c3b4485591a62152421c8d3108520c646988308fdb234c3f647e391a61f8a44bc8971159219644b886490a3225c42848639166218a414c8b310511dd645987748c032304300484f9182213a43cc8bf10f11d6645f8758907322fc41c471591b61c5244ac8d50e29220646c871490ff235c38a487d91a21c52300c8950c0114ce43e853290f721ec299487990f214ca3d7c8810a651eb643f8532835b1eb40d647ab8f5606b23d4c7af03591e963d481ac8ed31e940d640138ed2004a3b2c76500251d863b080128eb31d6400942e1865a0b8216ec32d05b90b7e19682de894313dc250449d89ee127222cc4f908b1117627c845c88b713e422d445f89f2117a1fdc4fb07f50efe1ac83be87870d641e143bd86b20ef2216c35b0859144627a85108a1b13d4286450f89ea143a8bec1df22f945b619a916ca1ab13fc86a51578666455a8acc33522b143e62be90f8a32f0774891476d8e861db289fc5bd227d443e323910ea1c70d54871419f865a067a3adc3570eb5432619a90c884bf0ce412f44038a06100a259c4ff09650f361b083cc85570cdc15542af866e0aba158c33705610bde19a82f685e30cd417842ef866a0bba12ec09904b910d61b1843487230d7c1c844758a0211d2239c50108e511c6280847085530cdc15442ad866e0ab21c9c35f07250e3e1af838e87170d7c1c5438d86be0e32236c50108d911be280846e86a70ccc1a9451d89fa147225dc4ff097512de27f84b6896b13fc25a44b989fe12e229dc35f0a7546562ac87b0a1bf140486f50f1866e43c288fc0ff04ea447c08c519382964646437879591721e528c7d08b042215cc1da47a78f4e06b28c6c031220d462e08c9137220d1ef645c87bca3131f9c424c87510911f9645c87e4a30f00c48c2c6552307441c8c0c815115d45fe12a8099047117a63c788ae8bcb17942f485428d77015403083b48a7701842be8392819b1b0435d82828193033406480228037006c29d81f6a2fb13d43a1851095ab2b5416082b714512b5656a82bb147d45ee01a915d22f314d40fb51778ae6427c8bac015042145ce0a981848b53154c2d4517183a621dc0c287a390161e8a8b7c1850486060a8b2c1df22c945b636082f08a2b13d428a516990de22de45c88b6944f0b1c16282bf144d35f68b48d7d02fe06046aa4d7d9afa05ec6b2516b8ae616928b4cd751abe05f46e451358ab644d28b3c7190e421be21c3c5010cea0e1c239516589ea1d0c28888852111458e537806d12f90bce19a82f2a2c300d402a807095b316d40418533045622043e4c7fd0f9128c656c82c1056e28c256cca4705762b628afc01f00e1457602a8210a2b715ec2bb872e84eb07cc13a51598d820bca8abc74b06a542ee2b9820c8f9f42ec3e74569817a094214ac5690c6e0a5429982010ed6220217ac33505e9455619a86c105e9454e0af819aa2a3173c04f823aa29f152c2c9514d83e2020c11643ff876a0ffc1c950f5848243d28a5d087076945264be80a713fd451e23e847b16b145168a28147028237d28a2ce3f027e37f21b6c54b06d9450e6c98e9102823d728a0c02f06dd44fe0f8808f04590dbe2a7836ea1eb153c2da835503e2020c01790f4902b21a440a478f90d21e3a89ec2c70ca944ee1aa817d21c644e63ae9137902e1e463fe8790a26b00ec0fb51338a7a14fc36651318a6e14e4366508b8afa422a897c3330eaa07ac1a9512d8e961bfa895c5f9066202f41275129918a231c44d43438e6a0cac0ef83090685449e2fc85d90c2d449639b8340a24713d439f8512a243153436f85e0a23f1f643c4511d8d7a1d14397511b86be140c2808392a233051c0a08eb6a2271a5c34e872ea223023c11550c58c66)) (q (ReplayFast.packedGroup 6 0x8f4633530385160a1c6278c6b188e30349818bdf260a314e89a8c52a60b05ec31980ff06aa1d743c4878d0fb2204c13b914105ae319e633930118854c0e19c833301e2099a980c3350672488297fc63301fe0adc13a87d9114e0b1432a52fd8c6603fc15d82750fb2229c89e52fb810602b297cc2d70b6a453297bc09504694bd62b192f3808a0e02978c563229d4bbe31e810908554bb644b8654a5d718cc32a5189a312117a974c5f90c2d4b3623e92cca5cf0cb435a887ca3ff076c8ff46418c8a1902946c6b50dd54a0e2c092830769490606292408dcb4a34372529583ba02fc94a8514833702cc0f0819aa183072408690c0a5cb07640a5879510de1452971c1670d9612da970c7450d4d468639a91a0a5b3138c3a792d8a5bf47841a252dd82a61ad416e52db8e6a12fc28952d983ca14728dbc74f236d495e0ee9256a5af0dc422352d583ba1452969c66702520a6a968c30d044e4892967c4c5030d4b36091865f08b94b2e3f287f0919f0c1446752c990de21c445b889f0d261c4430847e98fd221da963d08f004609ec15652c58bee185a961cdbd02823b0a8ecc1d302aa13048ec85108f43074c3d052b3857e4aca960c2bf0242198414d52bf8b1a404295ed2bd20221a2484152bd8d0a1a3480a5147a28e2d1a6fec17f030237f24d5c9ab157213044d949ab897e13144d551bf8b1a46fa907c1d9241d4aee35991f8a57307640a652b788f611fc5a552b58cbe1a42959c12125610436088810d0391454e217846c82bb066c8a9815d04754ac639d81d908fe483a584c6b50d662c22957c15f06360652956c33502be0722938d271220d493e2e28238a3bf077c8ef521589b648523d0c1530d72130416f87a1030d16b643e924e8b5716ac29a85aca44f17e405e879b0f3e43bc3c1889f244d4aae1e683eea55302fc0e7922ba4564a9e84980da8ec31cfc0ee8760a54b1eac06d52a383ba13d406e877d0f061da443881390a294a862178470a27713d423d81232276145294fc04304014a762e6823aa537074c91552998d661baa94bc7a103094a561fc8833906621c2949c13308e5468628891a10dd14a4621a8446a51f07543b051f98e6a47e2946d1a10a254a2e0af8198a51306a406e52878796059425c50f38e66073c2ec80a721e54a163d48836a507018c06e5281a37203728d5c0dd2356061293fc7a3030d49f626a91ea8f431e843fa48cf82a61ad44678186a4f747f40c25279808615948885277885e437a93ac0ab24e71dec40b47658eca1f1a938c59324df4294407526da24a01c2935d1a10a2149a62108444a4cf1e740c3526582c2134c0cd445b88f6048c28a845b24c7211c4375261a12648b292fc85710d949760ea806d01b9496e844818724b31e844035257817e036a3b0c5f7017e43ca08fc84310d6145208ec11f023a09d43ee8760a447054c91147cf8bf23fcc3e78616a4ab056c0ae8022a4470c14911525382c2066a928c1c90546097a3d5c7830f55493e44c8616a49b43bc91f524b83c609ba8c8c15b0331053e28a9191029d49268749106a47717e405e886b10e243bc3c1889f225648ec06d52478e321c8437f52458ef6224a921c6710e5d49062ff83f88c831904397523f8bfe093a91ec1e322a548ee1208616a47318cc43c5237900e48d64398514a46700bc05646c98d920bd2918c0bd0bf243ca8fac30b23e948be8dc80da8bfb0c142fe522d817a036a915c4c50e6a144a914c871113e1e0c43590ef017a17e4913cffb0ad2086406e522582a6488e35a82dea443171411b521f8e6e487684486eb243722b44005219844e0b7a90bc83511011dce8528772a42b1afc8f6c16123d9484e0ef919aa423471430b520f8a2a46440a6520d816a065a8d1c73f2346465a905d0930a294826877877c8f2f0d043cb814ca40f423c1575205818a0fea901c5d921e5480626291db83a6029c8cb91db10e2069c3c180da8ccb199c094845e8bfb1ad40a9832d098a1cd40e984f510d621b43f6879d115a0b7c16e8185030e1bac3748a27010616d431980ff0bba222c85887d910f208ac13a86650bfa21f28ebc5f723ad47fe84491e101b547f63ce87a6919f1bac3d1c7a3119d47ee02a820ea3f3468c28951f7824605328fac737211147ce0b084b8a3e315f41c8449f82aa130c359849ea3df1ff446651ed878e12e28edc1d323b5478e39991e3232d470e35a88c70bf2089c44c90ef0fda470c12751eb878e1c260b386cb0971186e39384728c2b186c3848614a3d3074c28951e783a247928f1c86d10e222b444f91e2a3cb1d0484451e38dd61c3c30b51e18f0a201a8efc743211147762f686f8a3b7465c8ecd0ed030d466e3a1919aa3af02fc1fc51d58f0603728e9c73f0bee471430c51d1913e18628e7c153030d473688b91810cb1472e40488a4a3931d6440651c7835205228e2d1bb0a291e5e3cb8806a387069c16f51c1a24a01d28dfc5f70c3146f628991bb90e6228a8dcc8310ef946de26f851ca36b03d403c51b38bfe09428d8c57322b946be06e91ad8f0e18628d5c7830f3d46a68558812a34f1acc24e51a58a22468e37591a1915a21b28cfd197233b424c06e519ba112201c4398512a33320543d647c98f921eba89dc76910d5449e03680a701bd44960288053039144463b287aca21b154c2d25095a12a) (ReplayFast.packedGroup 6 0x4bfc42c83cf1a3d216642c83df1a81216604293991a160d5c01b835d0a0213fc24a8d2d221e326c61981f301fe00b40be81190f121e2c3ac8775007a02a4069807087bb300c0db81bf09fe0eb421e84391a8234b4619819702fa0f7468f849513b90f7621c8d2d087a35049ca83d718fe353412085b507b9115642c8d1f07ee115242ccc0317a20fdc67a81b7037e13fc45d8d4110b20e9c21c8d2d1866065c24a817d13b922ee1fb8cf5087a216669c814118650fde9c38d510aa2441c409889710b218c432a8d5110b230cc21093a506ca0fdc223485fa2d21a4a1fbc4bd09fa140433e86310aa2441c4068839020210ac23e8d390922197c0918813112e205c3c890b9174a13cc8708657039a1acc39883f70d2604fc1d88bd087ef055445d88b50ffa06b443e88a101120fdc2db83c090b34e946a88551220e204c44b880d0fb2205c5d2850109e613fc6968363221e326c61987f78c661e442a883550eba03fc32b8655039a055431d827704ea130c24e83050242216442f87e50fee1ea4960804724494e966a88551220e204c44b88170f2220343ec8355174a140427f93a51a5a0d8c8878c9b03e618cc9d38d4118661d7407f8655039a05c413a93a9098a195a9d4c4fd0a0213cc27f850316ee2da409492cd0182211c3d252ff8e3a13f4280872909fe34e435192ff18d731ac5bc52ff89fa140427f92fea74f354428084ff06c6443c64d86331026225c2a884fd086e34e432a92ff88fa4bfa9d2cd510aa2441c40688390c6210b40808c32a7470b1c46853a18cfa1242874d0e906dd4e7e29b823aa237015c88d539d80861d629ccc5010a064e629cdd0f710254e6602b839907194c861209320a72f150421a539589fe140c9c9c09f0b9e0f3222ac3cf19e9114e22a845307ea0fcc880524d803a02da060c0c101861d624fbc8ad0dcd274628084ff271126de14586fc8bd317a432b495b93ee02b42ec89f2929316cc1aa9141101a42e404283c326a6204487d88170ef6153c01785010c1610649be85db0482090c9c99213129202a44e881dd017e098c96d89b7249a21aa4a4c1d3014e4b6c4ad886b04c643bc4a4923f818a48fa9c9c4fd0a0227c40538972a72317ac20f43a387464e029c6c1d32376144a9c3c0311865213e427880ea3a31d042fb81db23a20d129c2c73f232e46ee8dd8618a3a34744402538381a6107a443c887268b205488b52f1a706300c9c6854b268a2fac883880f214a4e149785345a70e2fbc2a59344a71b4e1c5f7854b271a2fac9a2c28717ba302c5f380310c6603fc883880d102e204c3ec879126894e261b1910ea70f4e249c69386a71f0a3c13a538d84362ea49c5c03521854e269c1854b220e203c85292f1270a4e1e1458beaa70b1a1c605528f901e429440b876f101a42dc2b19355008a1644947806ea70700c45ee538180ae0e32978c54b0a02140c9788bf50a76425c5f046ed8e6a1bb29bfc6cb02ce0bd290ec7370d6648729bec5b326f7153c995463b8c761ad413b51f180c247c29bcc31d22b14dde3a686aaa6eb49bc2c853738a961a3410b8592a143428498f53718a922f7a9b7c2d504754db602781fea6d7094c107531f810a4c7a9b4c52908594d9e31c863d05b90f761ee888f112e18c44625365885600341c0536382f643829b0c6bf09654d7e129924ea6bb1a142c7535b8a7a083a9acc6cf0a414d5e04280aa820f0d6c08380810eb14d4e0429352a6ab158c022837ea6a716cc1e05351a64e05ec457878f21c14d3e2da824122994d3614e8210a6971b0437d53498aca4a7a9a3c5630b254d1644b934384ee1d741828656a68347d43b487fe80e70e8c039525b83a2496a99fc1090c7a10b2633cc6711014cf60078276a677225c447533984ee1f843d753378e7a1a4445e880906894cd639e834495230c2c548404783de021c0238012a667125421653318ed6205a997c7590f114cb62da85dca657441c87e85dca65316d42f08305227d4c9e318883ea64b1a1c32a53238032007c87553218b6a0f7298fc49507854c7619c833304d9156e2ad87b0a2f3158c2c850afa15e0f023e3d2f90f8e1de497d41b5a2f206d298dc02b220e1ab40375319886e12e298bc8210f594c564069106a627086c40790a5057e453a8bcc3370672082c00a8337067245e41065311802a07da109c237042608d2987c7e50f494c3609192b52617435c0a553098e3e1cac3525307810602aa982c81506d54c0e2da8878a46b16f41e047e7a46a1f9a97fc47f16ed4bde08086310855318e2a48c62a4b342ac40f4c6b88f62e1a4bbc97708f625f2633c4fb018a06b2631c63317bd314e2d086a2842714f400e8212989f49640c24c4b8ac60dea621c08f0b7a0f0a606c56310f12f7e342865495130c145444bad8226191c1414af9913218623ebc7d70e2906d660681b506720ccc57c80e904cd2be69818bad18952b1e19a833925ed06d69818c4b066a1c7c3958339066631ac62781b517be318c352868715f22b1c1138c43188f08dc11a8537002e07da5efcc0d2606312c84f8035175b04fc5d641b5836a30346358289188e4c0c6258bdf25fd313e0da8c0d0512311c635930318960ccc5ef92ff25fa283a5efcc6b0aa2314a0dacbdf189e319c9818c4b036a06f419b8333181a06540bd89a113460ad44c34c678486))) (q (q (ReplayFast.packedGroup 6 0x14ec6284c1f902243ec2ed4bc18b020d842b28563172a2f040a18d029823324429d8c48978315942b18b9517822ebc09f8bdc981f14042818c5b0a7634025eec58106c12f062b28563172a147c293871d09fa14043948581178234b4352868709220eb48c28508978316041b08031226a14225d7c5010a062f0429d8bae972b14042818ca70a76313255cc09504712426280850327011eae27f8503012e0f321b0c36107ce030c5ee45bb83ba425224cc1f10a8e4c0a1b0cc3106c230e462086dd0e4a1c7437c80c317ba00e45ca83dd038a1404279872909fe140c2dd87ab1572130460780b30516305c352868716ea2e0c4c28909017e07741ea83e31852111c24c910f254a0ab40948af2981f0a2c62083dd0e3a1ca460b86a50d0e281a55cc28b18820f7438e872909fe305c352868717151eae1458c4107ba1c7427e8729182e1a943438b908b7730c461c80c317ba06dc0df8199183e16ec11f8c1101e201ea2ddc4fd09fe1eac4d9436181860fa497883e117e5030e06183d306c1114611e818101590d86061939507ba30e42a39387182207c42da8361185a114421b843d18563104611835b181d11461b08c2d01864e546088c3907ba30c49c38547188216d412081f112921b74611843918560d6c55c43619872030c05083dd0e3a13f40db81bf0e5211dc62086a30d0a0d846188197250a11221b0cc410d0a11dc9ca8c110b6a07c49c3854706c216ec21d8c2b06b618c422845bb8a0213fc611844506aa450488785bb10193096937914e8c9f1b743274c0f8c6246648a04ab98c621d7a4a4c355264243f48a047ad8c6219523d5cabf09822ae236dd26f220d16de8839273015914b60e791aa884b1594021821903fd108e2a5910682f3171411d40c382f230a40618425184600bc1ee854b220e20341ac9387097a0f9461c85b309d613b42db8c1313a230ac01783dd0a96441c40690b9010a30e42d983c309364e1c85b88170ef64d4c1fa852d102243ec1ac8b950db61eac21181ef03e2303c608825304d6182c20885dd014e238a3d5c02f07ba152c883880d21724d4c1fa88170ef642dc042850109e60e044a48045009a256c0e787ab01b91b6e0558243183e0a242ddcc130b6f31040f992388a5b2e5427980d3015602a40aa80f5175601141c081cd024647f48b7450b868e09ba22cc32104dd10961ee871d0e52310421e8c2d0d461a1421d8d0b089a30aa061c17901860f7c61143798eb2109443c40c3985200bc1ee854b220e205c3bd880d21722054612817906f2140c280853b181e07bc0428359270e2e5427e84f308b2307c1f28c390b664d4c12187ad015623549be86b701a61b6c305860d083e030c1cf821917551166614802f07ba152c883880f214a203485c8815184a05e41bc85030a0214ec60781ef010a0d649c38b9509e611643d683c10d6e142c2c985910e7217dc061c80f214a203484c85930cba220441a83fb018603140ff450b842e4d921bcc3dd0e3a13f4280872909fe0de46168c410d461a1463544598b660f9461c43798a061404612853b181e4e1c5ca84f307462eac21e8c23188215240218219004e0214883880d101e426485c90a5040207fc1e183bf0b26164433080c50bf216ec341921707f505e605083dd0a0206dc0df84f30a0630c46148b95032e31041ac80850a924894611802f220e203440b880f213242e43bd90a5089211dc9c38459078614b42db85bb02f2309429d83a3181e2eac021915f04321d648a78201024a19fc34386831aa2052a0bccc411862308c2a4802f220e203485c8085014206dc0df819708ee11641e185bb0b6e14b429483bf270e42dc1ac850109fe0fd4285817907022d1402283b1175505e62a4802f220e20341bc81790eb1142e210844682f3049c2a4802f220e204c4328897172a140427984ff18560d8c8878c13020a05e432f865482f3117442588470f5221fc0bc850b099111669c38549005e441c4098897101a42dc1ac8b950a0213cc27f8495092e30ac1b1910f182607cc31992eb0cfe1a0c43c85b70772220442493a508b21174026837ea74b13f4280850316c613044f353878a02140c2b28563181e14ec61253658516305a912cc4107ba1c7427e8729244a30b43518685250b4a141b892ff93c613045ac528589fe0dc45a952258a9210e46158631074e4a14612856324494a16280850307161574912c01107c216cc61c520b876246d28b4c79302990fe694283f8a2bf00bc0bc80d7015135463cc87149a9b14a429293648847108c1bc87588747140428183a29a8302fc0ee8767a4160372008c49506b24c7c415876721561eb4008842c8a13140428185650ac6141e62a853b19c1114643c88a70ca9113e27e850109e613fc2818b4116b22d4c5a583f507e614242838499092e114422791009a73034c98d4d038a02140c62e853b1a0501de02a80769a5b14042818c6f0a76344268fd0c307dd342e2808371169533d628085030aca158c64dcc610a76341a63fc5c50bdd30ce247841e98070da440b879102312f4600c915e974b05f408c4b65848222ee97d927306dd1b6640890fb1026219445d84c9098e073436c845291770764229873f0e6a176a42cc04f0ad60dfa22ac6310bd243821fbc47f16c90f761ee83f707c633d21eecd5107ee33d4601845507ba) (ReplayFast.packedGroup 6 0x4aea8c2c1d3259d45be18191c28d171304345411f88f2047a8a0c54b2319446e2b29372a21f00b49b15095805e441a7f9c54f219d353611f92f89a5b13b49064d0b89d64772681c30d240133d60ee919a99830cc47f94c4d84823132637c30723cd31ae10c934898d30c1496e4c6583a247d2630c1e524c9137626e91ec98bb0d548a048b383e222ca42ec74310b9316e01a909e98b3123496c4c5780223192628c54b06d5313604185b5045531262a89106988b19e49494c118ada15bc3974c0f8ae64daa5efc4d917bd2f86330829897bf10bc0b084b697bb017c1c64baf837206c40cb4ba580b607225cec56503fd163e23c858e972f218c41e488d8e8622325a5c5d90e66185a4edc0bf0bee0fea4adc1eb0eaa147245ac0950475210e3a286a29077078c1a946d9891e1aa235bc5f727091a2e0aa86348c73074c0c2463583a6061a2c7c73b2569142669293951909141e3198274894713f427f8b4f13ba13145aa411f8e76076408f92cc89370404999442981ea45821edc0f908690dee42188b4811b00cc046436d8e764762046c055094500462c08361002231a404683e518c100461b68c5b053a004462a858106f6152c883880d011a3184637863107b6316440b879106ae0e5c2d9887903e631241f38be126c60a2462843db853a0d5c1cb939507b6311424c8c68811b0a740088c550b020dec2a59107102e1e44406883921720db462d849b172e13cc283850918b21254214842d0a5218e41e183bd011a0fa436c8c688a1300442c08c5506f6152c88388170f220f54283c49b174a2f82026c49526d24c7a008c36d18b6013462e8397087a31bc63085490c620f8c5f083cf07c2316463485b300210db60268c5d06da10e462a436d809a317414e83570b02152c1bd91071026225c40b8791101a1f6428084ff06c6443c62481f30842126c5cb84f3086e3184637863318ad01362c0804d0a0e31541b680c307c62f82283c58106f6152c1b28477220e204c44b84450a0213fc1b1910f0a11126e28084ff020203fc62d93891891113e23b8448809b140427f858106e231542a5804d06c6443c624837b220e204c44b85068883008400c80b686f700c41b0404d86e231542a5829d072e316c226804d107642ac40d881307020004883404d853a316c226837118aa152c2c08477089e31645cb83970a0213cc4ed8be1018600b404291070202203440b880f088210ac21490b70ef6429431a86b709360e041bd804d00920fcc27584ed08220f94634895b02e606b4440868b0c1e163a4edc29d06e2113462a854b089e31641cb9117101a42dc85c83811a9a002c1e1849507ce3182284cc490a0f318c637444f87a211dc1e7844886db11dc38e84fd0a0206dc0df872909fe16041b68c61089e31641ec8be1032e05f44ed89df13ba11e435192fe86db0a7423b871d0a021ca42c086a306da2d2c21d844d18b5113e14e8b9718c231bc23b871d0e52160434286a3089d0db6637868518b90a7614e85491a590a7614e8baf0b020d8401485010a060db469685071a0610f421c8c0f027e2e54284853b18c232441458c108a13341c6488cc08a0f16041b0829d02822eba1b6cbdd181e140c28085090a76141c1aa829d175e0db44098897102e20342c08361005234b45ce8c6b18c12f7621085010a120d7c283829d175e16041b0802909fa34b42228bdd230a19f41cd84908a13141c1aa829d175e0db44098897102e20342c0836117be00a46968b9d1a0e31ac607844508ee3134284829d175e16041b0813f050e2e52626c35506da203441c87d9027e04dc6264c6b8a0213fc1b1910f086e14246318d02973b34b43c887d90a0e0d545ef8b9d0a0213cc27f84bd088e0d8c210910f17ba14240f98c578eba461432b827502e205dc3fb84c52751141e28085030a0d313631e827508564b4c333918897bf040407f8bdf181e191c2844c118a02140c6264bdf8a0213fc07c8101086a303a484c39f12112f7628084ff0c6218cc607910f0a110a7614e8535178300d40fb429d8b02446c14e850913a22f046078b9506c234b43438bdd226a33825eec6310a96461a14ed11b18ae01540e2872904e20a741568210875b1f640f9887904ee16bc9b7429da236315c8ae8bdd1a5a152462b8633053a1f7c3ec8815114e2f7c68183ad231a33825e0d11b1a151b5621a84448a1314042818c10872f158c2b2855d0b0231ac68186d50a120e5c62b83ad175e2f041b043ad875a00dc03b4bc18052158c2b28c6b1a061b542848439181e15942b18bc10daa14242ae8c6b1a060e5c6608d2d0a3e324421e8cf4872f14042818397071532460bf86e108a91b562b185650daa34b214ec28f053a324407f827490ff00d403b46d597ba00c42b1856518d6340c5e085610abe147c293855d0a02140c8c286830daa315c1cd838a8dab00c48838813112e195c8c28b9d0a0213cc281853b0daa21fc3f28d011aa30a1c6484d018062441c40687d901fe4b0413a46d58a06140429d86d519830a2c6604b9d8a02140c5ce853b172d31ae23b8bc10ac615942ae8d0117ba05046358445175e4e64685cc5700aa4d32680c50109fe16041b1910f06c231ae2b185651a5a1a1428f85270caa229c3ec855d02822ebc63585092732315c648915d01fe4e3a635c6850a3e149c8c34c4d9982)) (q (ReplayFast.packedGroup 6 0x16cc2da8f5aa3cb4794a1f4d9d952622345504d859bae085c6c54d679b3a085c6c24d579ace085c6ab5449941e287415c8a0aa85f283c1628a1ca85b3d0c6f482171b1d3d0e10d82151e854fd62aa93f4a42350c41d79444a3cb479490853f79b5e3c5410c8fe0a3cb0f848f286f70891464e0ec9192a76f005486151e5a3ca4846391871b28c1479620b9210a397472c8f25211864e104ca2893f728625174a2484770ba20be42f887272422514ca17828905564edca1681df28bd51861f286fca7ef0a2c9fb5453a8a617c4a17942d263e517e0e989cea85b17c4a1b942ea397472ca165235811e48d2a2ec1e70646455a888c04f222151262bb944904b6079c13442c385860af453e545b80564a1287fc57721fd516619186fca8af00ac86254558c62195aa29cb57263e2c7a31ac1d30c6951462b6944f8aa6169a23cca5514a211e4526428585a60a149ea544d9e3a401410c8db6a85f2c745ac8b57285e277a908ca55147e294c528873d03be4842a17c1d10b1a50baa25ca5508fe2942a24c25b04d2083419182cb22ad511e2a3854f20b1511638d87270d4d510e01890c4a87f1c8c38d940095eb50fc4e78a9306022bd2a0cc1d72831510639f91baa87f50fc18382fd151550fe4d282fb138950f618e82f4a6170afc985543b8e7e076490847f38fe61f4c91f541983b25062a1cc741068948de91b876ca86f1cfc908543588fe2c72442c1df0e86145444291dea867050475a54318e361c9c352542f8e82184c8e591e4a85b1d0430b542b88fe277aa14c47f15410d761af835d0769509ea1382ff0616271aa13cb0f05fa2802a12c4310921508e08984448f471ad40a987a2a8431acc0aa84c309391e8e3d186ea95b34a6c56c9222a83f12f41f7541d88ca04d295ac04f0401435e09190d725694006398847f2001506e245895a9187230c91148898f222222489c1d7039a244aa08c48521bd217e39d865f08f2217a98cc19103d9134626886f8a4d709e4a0882f28707013c1c146d589aa1b52452c4c524d51e663cc88a486831cf41a04af793a62bdc1828b32852f048414b44bba63212ea170cad905c14fc66229146a56f15d41c546098a6a18228a3d2b7228d4fb69f893ec9e73159479c5419839a274a1ffc3ff0aea0ed2304c5370c11505e2a7931aa82b024c04881c88b93172411c5413813607229e5c28905ed04a623c81292795067e138819ea82306e4156540f802e08e2461c8c325194f2e260815511ad461626293cb230950362e48236a81721244035409a07e145c8225407807201eaa02c71b0e4e123c62954038ada169a985c1210cc24c2a297c52f2599500627586f8a1ab06e486a53ff86e211229fec42125994fee2df85eea7f313b40ce53f78e461c6c27586fca7eb15b42d253f398d20c140a99296a7e30d8c1af846c8c8f0d8c3238542a7df191c22253eda12211ca9f5c161032d4fa626d84b88c6b18d428753e7837211d29f2c1d90242464a3d1c7a303091e5e0918796a7c71fbc3d3526ba4d64a32992c2c526494f8639a920ea7bf0c2c4d653dd82a64d8a985d30b0d214f6e1718236a7b31cec28a5193a326143a9ebc27921e14f5609982b08ddb073439884c508fe49ac37653d3825211729e8c06d256545c68b88512a79f0b3c35253cd83b2075449853cba1da14429e4c73b14e518d68768634a78f16349784a6588f629929e2c82115614f0e0d784b6a6df4dbc5ab53c18a5e053242ec4c506162172978c1d925e14efe09082bf21ae4be2308c7390c214ef6090920e97c304845f051cf83a60c048e747e78e761f9a9ddc65f08bd1f9e0ec87e6a7731cfc28a47e7a58211fc3f353b795c22c7c15c8b5ca76b11fc59053b38cc20afc34952f18e7e4bc428a50d7a1ae05329d8c6e30dbe403a9d7c6d110f94eb62178490870715ac1c1442b820210aa9b6c133055d49fe9598940863f0c7c37f4ab18ad64db2556caad156122fe0e8830b117d200642b88008343055493f929883171a842d54189831206840c553ab89be256a8a7c48312b5221e443914ea75313b41f753a78d4a12429d2c491086e11d29ccca45056e28ba3cbc1d70f2d0636049818ca71f136c37c538788f62d229bac061041d42ce2b28425216616429b9c05f08ce0e429b7c47f16b94dae26a842f087d0db623f836ca6d316448598200a6cb11fc55d53638cc2048488053518e76076423f8514a49b00549264aad88fe11f45564ab1957a11ec558418d831a02da410c7b710421d6a8fbc47d23ed4c7e0ef931ea69b011498d5349901a42dc1c0533385ca08ea992c1d726494cbe15f82c714154c9623f931ea2fb282c15f8a1c90bb45f4442885ca63f1d0c91b885c98671234619530d8d0e41ea981c10d0869217e42f8514a5f3198434946118c221a4c45b889ca5e321c496ec89f0c214b662098aa6a59f4cbc08c52bb83c20652949c031250b18cc86252718246483a937c24b0849499653a83091489489631980ff04ed485e9ba9106a41b3144900d331084947f6017937ca3eb1b846f251ed8232003c05651e781fe141a8eec01d0471236e1aa88daa387152c93851b7891a46da3e3c2430f8d46ae23e930c829f07640a7513b83b244ea893c1cf224d236612088d891ab153c46a519b8a924c92228c08308a1193e2a6864ea31315349a85187897e) (q (ReplayFast.packedGroup 6 0xc48c553c188fa048c9e093baa9c70554a7153d983a61304289512983ba4f62309d1290c2518ee319863aa9db2844036893ca7ab19e49ea4c25984a31429eed01527ba391a270c4e10e921472a75c017213d53a607c844b0869173e1fe94a8813f027c2e78238a9cf189c2d551e1a3c20362987c121261e2f8284ec23f0bc2427489f54e582a60c140c341a189860682a71c1d30982448c92f849c83fb1f640f7863301fe21e43ac81fd0a0d490e2809242a6b70b2c10844338c820a0a0b1c163086612d2235c259041d068e235839281bf094c9ad90c681b303640d180dea9c30cbc09087a8a9bf06e41795281817e4a044ed41298e7604a2a6dc21504321a4a896c6c12259535ea3f910ca827152c98d51dd841a082c29e91dca7bb09047b252cba09a09047b95273a5960a6a8ddc2350132504a6a4c1fb017a17e42b4920901b9351631982d704e534de167866f0d5534ae2fc873f2376524a31ec73f2476524a084c1090c79347e3438e689a3749cc0544d078a9e152c2a8908299e31a148624ccd8a7a14dc2d24cb5988a430499c4c9b8cde0ab264cc27b055131f6199833904cf09a420c8266986300b40bd80ac91271dec4499120980311fc39d92d4979b16d42f0463b8aca0a4410b8593110642643ec8201001a09d2075d13519e230c41ee854b06c200c48838813112e203431d8bcd1936346c6668c0101d632d464c8c7c996b00d41ee81b7037e01ec0cc828b1969333689a8cf118620f742a583610062441c4068c9b006a028468f4c99a26a33c461883dd072e152c1aa81f10b7a326443c4c9ba26a33c461883dd072e0d549ca83d318fa351424c8c99a9ae352231dd13519e230c41ee854b06c200c4883880d1a560d5464d863b1a364e541ea8c7d18022e8e0f880830eb118ee89a8cf118620f742a583610062441c40b8791226a33c461883610c761d74a6d463b99363524a6b8813112e20343ec90b718620d8469583dd072e44d4678854b174613f428084f30caa4dc432b81cd0cfa1a0c69b8491088e0e6c4e88d0719320dfc1f983f50c7609d49ee8276996b352465a94d7233530c689a8cf129be20946008c311a5635242a894d721c6203440b88130fb21e4444b81190caa05ec66682890516326465a82bf0a0d537e2aa913519e200bc3d88c00a22307bc88854dda4ea0daa64dc5010a06010c0228c9aa9b732644e88446a12b42548c09454a9b3154c31185ee9a57040407f8d2aa9af18cc3188d2b9932274469554d58c6210b28d0c4c503a64682a69c6e70e1e184aa68c0bd2549215e336846c908b215c422521b89b64a1a363c1650d8d0d06374921b0681059e0b386cb05e51b1e0b180228d871b0c3638542a99f154484a54cd8aa246a2338c56f0ce2150aa65c2532181532601c80b6a98f05f441594c590ca1322a61c4371a8549260179249296d0f1627d84f7011e16f41e254c189f613dc27c84f516ee0e145b44861a972218426354bf989642dc46d54b789f613dca5b54bd849609aa8d4d1072352109e31884f709f2109a5cbc4f709f218c42638b97084d131e27b84f5098d52ee27b84f90c6252ec1b744c78dba131aa5dd1a9084d207e428881ea97313ec27b85b30779312e27d84f9189552de04283bea96b05f42644861a17221820abd0b725e9022e858808b045a055c3ac463d8c7a09d2a59c5b307854c4e013806ea4c71594406931321324a7a22fd3b924c6117a920c0c5248152c601a805500e91efe0fd92f9043e1efc45e54af866e19bc39753a383aa01b49d154a980c252a2a56c3270e0152ae33686a4a95315f41c754a78cea11ca1b1c3630862032294ec2e7253952960368990a52f054c94b92228c7f190c31f872e88eb19c4397864308e9528e0e7830d014e061aa50c1db23670c248444cb1818a46ca657ccb1195e072291bc743246d4b56403887325a948de0ef9236a93f19ac3348542a93b1d4416894948bcb1d342f286690d494b7e0ed92dea937076c05f87410bee46baa4cc65f08fa1a4aa4bc1db00da4b7e96f80dc9113222408c53bb824611f49dd5495864220eaa48c59b2921524e39f92d4a923167c35e548f858a1db2a46d0e328d6132aa45c5510eba18cc2f454898b860f32a43c38b256e52162bc872ea907454412f5481882e09ba02dc05b071951460ed9088a48317fc920945104a11f5e27d83310bfe1f5c128547f8a6a14f42f7547d80ae01d2a3dc5c10bdd453e27787008b3b13848a745998b3a166435e5451906a1f52a13c5530a7a170488985a4a71b1cfc9c64af7a84e2bdaa1ec73f0e6a2cda993c54d264d46260169188a6eb1b04a1e491383aa244a5f0c2bf17c148162ff9204a6db00ac62453398cf24db2860c57d26e90de61ad837888a713ec229435f86be43021fcc4fb07f14ca60f99338a4a308fc99447cf86621f3a8a5c33924a10476090811c86bb0d748a543ff86ba0ffaa20d4412771187630e9450a8f32d5c5a884c113c151de39d8510a8eb176ca39d0fd222d51c62538168a8df29bc23e8a60a8db0c044ff44b7837212daa35c863102151a604e84ad02d1080e0278202a307154401891830cb1479630f91e4a8cf286423f8a1ca8cb16343085463818a33022bbc57704192b5e15d8ad6a37b1cfc8de8616a8c328fc1628a5494cb11fc532545f8ada514e2aa85a6a87f) (ReplayFast.packedGroup 6 0x315e28084ff193a4e246984af78cae14a489049c187c21be2179c0b7004210d20fac28b0e52071414382b103ea5684179848f05a50bce14395a108ee1c9438e84bd0dfa06dc0df959f03320d8462b83dd03ea0acc0e284fd0e520ac417995a70cfa44d4ad5854b0062450440b88130f22225c6468af702fe270408c86e101fe3282646ccdd25d63232ad5c7250e3a12f437e84fd197e33f457b817f0dc227064ce89c113ae08643a193bcab4f568427e85010921567e25e95a70d42567aad4c47b1699569e39481c5050e0ac40fa82d2ab4b006484f52ab875e1242396c62329ad07d625e872509fa140427f850328b20b4414582872b4212441b892d70e5a005c00c803903ea10d42a084110bde4aaa396c4bd25ae0dc439281bf05e61cb40e3850109fe140c861841103ee14dc29c8435004208ec1e6825f07de03c413555a389fa568c65f8bef11723232ad1c6e102fe28044908a0713824f444ce55a1897a567e89a8448ab3b32bc5e4813f1859566e0a08143176d56669318c50a40702fc2fb920280eb007403a52e582464b92ab5c043008a0a729e9c6310c6633a44e88c8e895713ac8b344a9895212aa333c66727a549ae165951324d60ab438b956aab2f1d44ab58c9aab2b13fc8f287450d7e1be439795938bce17b4a4f559185a2517286cc01721b109a61908268ab1f00cc93643f788f60fda99ec6330a9a1b7c2da8657114e42c43ec933ca16b4bd410d90b4ab1b154436e9219a7360dba127c24f0e1e4862915c0a72455562e33686a68f2f11f43cb55898e7e1862ac3c0bd233d20062618800ab0b10bc23745958242048c2ca55838f3a528a3f9c2270fe64b42ac0c5530bdd2e9602f8ba4aaff167c2cd8542a3d31cfc8f4557d814e47faa2cc74b28b155ee43b8809291d033e0678022a5770c1c90940b181624aeaabcc4bf149d55de05992baa1ab10bc95084d721a920060aa91a7100222fa8cfc1dd233d4c5e98b837e885b040421654858d7e1bea410c6b3097e21f443595408b2f133c241851d03624a822cac8212569147e2cb851f0b2915d62ba9484a17f42fc55846c3a32a067200dc01b0d8519c600d86708d8f006c363525580364952a48c01b2921166600d85988bcb006c2f2549f8036527a903c01b240d4b1e00d92c6a23b006c88e46bd80361af2847c01b211d424600d90908047006c01145438036150a321c643094a10d289ec8972279193e990933b0c9d55d624386a6aae713149c2557181fe18cc994552f805e0da2a8ac1bd2a5d22960e988a4a30b074c8c253e98606545219bc751066d498e10a9262a71f1afc9c741a38af2068a64cc6bf27d104ae0958c98a87b1d0ca1e40c9803603223fbc4f70fed4d8e19793628dab1b5422447a3860a1e8a8b8c1d322e1229639a88a4823b07cc08e52f18bee4bc2800c1cd200155be2a785daaa9b1cfcaa6556d8cde210a309c7330c254bee01792faa32711fc8c9556b83620d4a309c6132531494e0f19252aad3189c2d2476783ba01b43b3554983aa01b4aa4556789d61c028d6c73f0bee46b492b543986e20fba96fc0bf25bd076e0ed9438a92f0b04a4b556589da4ffa0efc5f703be472aa8ac7332a29558e1659494aac3073463484c50fea4fcc43981432a81544e3908719062a544c17952f98e764be2aafc46123e155762a892fcaab7006c24787212922210a1bdd49906f64eeaaacc25304d1307e2928c1eaaaf2d6c4ef84c3169d5556393871b0d45554e01b8074aaa3131444651118ad644424aec1d303a2073c4ae53a5826619e49d28c44867b075c19e554f81ea09baaa6c1dd2461314e3a68c52aa97100c20f55498e7e1d9e05f8766aa8f1c8c37e5341865605549a055458d820c742758868aa8719bc15755418e6a1442358c6b10d5e21eaa9fc849259954f639086fc98cf13ec63350b5a16a4d1a8ccc54b2282158c8cc553b8bf24e3231ec1dd0c7952860ee919ca5ab1cd496a94a0aa73089c56c55378ea65252945c31b251554d616288bea2e70c148b9513b817e44ea633c5ff18cd1d3e3a7851caa671cdc96f553190d64f62627cc4f28a1496e053925aaa5f06fc397552d8c4a09baa95c66f055554a62a8854d20b5549ea849492aa4b43ec7f951858e6a4612a6fc27905560aa439094de9e53383c1218f28aa47153c1b545dd8a9e09042ee90fd06d5548639087170d4d547e24a8c42a56b15ac95a551d882609baa8dc0bd254f077406d451383ba4a9c28951af8e7202fc2fb858d235d54661508210aa2f07748de55158bb24a32a89c1af06a54f1e2fb93c6aa23078c1929156a553029c954550f8e7216349d1550d8bee50daa85c5fd25355426438878324ad541e182928caa0b06e40d88198a41306cc12f50ff844e495c904923e8e0703443814337859e19bc19b82ad0556071409790ff0e5d138624184e0aa07078c19081988fd3076480087e917c14f5e1638a068de70b349eb46ef8de61bbc3975501860a230aa7fc461088d3c860fd8f20a9fb111c9c4828ca3f313140e991f8a9f71d1435254f9813a0f32255c4ab088d17062df85c10e5d53de23f8121057e4ae2986d30d20ed34de3a88d36a8df265c23f899a94cb2994a37534b8e964d2a93acc5d005e49d2a7ac5510a96404aa79c02f29e3152c2b29216a9df05bc07e8118a67b0b5c99e822ca317))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1c318843d177e154427e85010f622ea422184910cfa195445783e5102a193a221c3af072f2f240a18baa84eb141c13a8397092a0a2c00880eb087a10dc2218cfc872f12541cb43d9810a47221cbc3d907ba09d4283801101d610dc1cb8ba91816301c5fd8c511026225c993828b17dd0e5e00880eb0a0e10dc1ec836100620d5413a83dd0f56203431d9395072e55ac45d8c831a6204045d148bb87b20f7413a83550a0e004407584370f5620341cb956b102e1e441b0803117360a2c63d8cc7047a05ec45d4b9b820204645d1817b051631d21cbc39717b22f1c5ea8bb10c6212623d5cc510c9f31745ea463b87b20d841ee82750a0e00440758437051600c431d956b18a2203440b87910ef6193c0bd8119001e040461882431a61193e41c90b90a9600c41cb8b9b19ae331466e8cc726a602142d986310202425487094d508560de4a2187310da207340b681ef08a60a7231dcbbb178e443c89b91408a0f0a2c1ec871d0e521a8c24a913507b20d84280844513a2141c36a853f0a724c44327450787ba13f428080f90c7629948a383b506ea0a7410c8bbb0a0e2efa355c6852885193e27e850106ba451c6648ced192a03fc283463b9992141c676449580220f9c07543d9a26a0f642aa8501092a569436a853f2ad1141e601817b175205045fe449587b213f428092aa888732fc6118bf319f2462467443d9a26a1a841438443092a31041ec8bd8892b18cc6098bb302823252221c9b70cfa0eec2218ced0282308a221d0c518820f660a08d3c87772efc8628bd886e70d541ab8ce084eb00441f280ea81bf00441ef80ea80ef008411d401187760f7406f84bd06c21aac0a183d913a2110c2248d3d11f64ffc64a837301fe18cc8cd88a70fb209d414880770021110e22184fd07761ca406f871d0d4a140424883d913a20d84355813f07ba152c8a084950a0e0e8c327444389fa0eec39480df0e3a1a94280849107b210e44e883610d5604fc1ee8cfd177e323c2a486870c76110a355c3bb06c20f7406f86ab194a4504409889707b232f44e88c87117218cc5f588c518ad1aae1dd80df0e3a13f4280872906e24e9c1dd80df038e071438e84fd0a0206dc0df87290d561c968a38cae8c9f203c852880d21320e5c10b85930d0e328468882912569141e1dd83dd01be2edc5ec8bb30d0e18ea24ac3bb06c2037c25e92d7088632145db4443838a037c39483bb097a4b5c4e882ad07ba45ec00843d98776037c25e871d09fa140439486a508864b5c24843bb8a0e0f8462d80df077630e45ea43bb8e4a037c2838c5b18e21eac24a83bb19720f3c61443bb8e4a18c41dd84fd0a0e0dc42808c5b092219f45e2939507b22ec43278ba89973037c09f83cf195131c665e8c7118811eae62d80df0f5630e436e8cbd027e310261ccc39027e32e2392c3bb0a0e037c62d8439185632ac09f8bc6892b141c38e8725097a174437c837109fe12545aa404da17220e40264c9d8cfa4aaa283cc5b0a0d315e1f48cb89383438c40687d918ad141e4e080df097a111c4e8850109fe26dc64e8c171882304c2a88633220e5634862880d102630e43ec88970cae1b3c15f850701f210d42a094d8993b27441dd80df190a32f46438551075e56aa642c9d1193a321440690e318e1327609f8bb2990b1f646388c578c66315c8f34c71827e2f6262bc55121c6204c15f92ec9383071406f8729097a111c4e882ad194a308c67e8c8f138204fc5df49c18c6603fc06f8ca52362315414885070fb2229c462938b19f126de4db803100562eaa4dbcc2300522efa481c3af0b550eee48183710775240e06f87290e3a1a9ca7348fd889a568492c92ee91f7071c0e281b7037e5672471c32504dd1eae5ec86dd17a914262b985a6894756a45ad40dfa26a037c1ddc4bd08910bce1cb935c81bf037c25e92d7082606dc0df84110a16066417987250e3a1bf41d7836107ba2744247837104de0b2cad18cfd1942302c2a580ff02fa462a179c50109fe00e43d8853905e507d69cb83cc81bf07d443f80df07c612f4392871d036e06fc0cb89c10945037ead383dd097a4e842a580df17b20eecad5844713a22eca1ddd5a706c1037ead38361005607d40fc83dd053a01142a59117101a0d5c25e87250e3a14040db81bf09fe111c21089d101be0eec284875901f210d4315854123321eac0cb89b709451eae3d59195193a16cc62b4509897a1c9438e84fd036e06fc27f81f111f623f463884bf0982240c47186f9032e02bc9af43bb80fa0eec64e808f010a31c45f387b10a6e431a1ddcca109fe140c9ca9489079a31c462b853712921ec45f340df87ba07d40fc829d0a96445c40690b726aa00ac0228357072e140427f81f301fe1d64ad583bb10f218ac21a801f01be3494284808307aa302a06fc08f010a321406f8c0a877701f427f85030b5e0eec1e68d24ab57445c4098897102e1e44319875d0cae05ac36784a2a743569c1ee81f503f20a7427e850119fa2efc2a4804506c20a1c0148c8f03e603fc31995ab114e4e8432a55ab86ae0e5c27f8503216e1d6443c887500fa16bc1dd83cd19c9569e313818aa5ff4bfc5a95139a22e00c489c4c038062300aad0c44d0eb5128e27e84ff2aae128c26084bf13c9567e12f826a98f333949ca8c789a2b18ccac64c9d8a0213fc64993891a29) (ReplayFast.packedGroup 6 0x55ec9a8410984f20c5493540478d72074c23f947710d62154450835902aa1274436879d0fda21bc3f2832d0e761a2c31c82df05ba4d9c0428117022a047497788d71082011c3f092c10211214e21784d525c5212e0aa8733061a130c94c91ef234d0326064825e8f57094c04f47a78736557a02ec05d00b20712375c549220d022607f86330aa2438c406881710261f6485c8791112e479c13b92350eba4bac32b812102a6488c0e687310fea06840d68089077d01262a8802f0c660d5c07f90e30e52203440981cd218a05b43ec889723ce09dc32b81210d6a1cc437588c3115a2e8c02487a68e833b4c09f8dcc8e5f152484b47298eba44dc62447258d820c6437e471d891e1122377c09b02d1193e04d81c48c8319bc9e7463f8d6a0c148d0463b83c6057c18b81948b830e7c1d884728aeb02fc0ee8783113e4a0cac4401180222e92297c01124d9141e008958e8a0700442ba45018022170227fc0110ddd13f600890d089e700448dd4433802210ca23ac01108e912560089414889b004431f43f78022521a1f9c01123810f76008942687770044a5743b9802230421d1c0110c810d7e008835e872f0044956410d802204321b9c01122950d860089124868300448ad42f38022444a14ec011223909d600890d28393004439741c5802207220dfc0110c7e4c0a0dbc32701d713bc361870081bf003c00280aa818703f40b68118802300440df80c301d6349a061c0df036e00440df83b307ba2e84061806309fa140427f842113a234f46168c9500624504319880d102e204ca2187d90f22225c34387f723ce1d749598121039a2ddc297814c837f037c1d881b681d7030c1b2926881bf46d40db4011836e316c1ee801101be113406183612282205c4098791112e125407580c306c200c41ee854b038a34cc4e88ca101fe050c08c847d037e32f20e2c0c306ca152c23b86852886318c3158445018600c428084ff13a210d407c81430232321c0dfc17b05163232075cbfb13a2302c6318be68023004407581bf038a0f9c5fa41c5921206da0dfc1bf036e24241ee829d0186152c0179107101e429488d8ca71026225c6888c631aa106fe62d81b681bf06dc27e8501037e071406f8b470766004407583d107ba11dc38e84fd0a021ca43518d250d0a2df206fc1bf038a037c1798275173e0f7423b80c306ca140427f8361006245044068817102611fc0a187d9112e2de46548287088a349464984210fed0bce28084fd01be0eec8a3426583f649020dfc47700221c7427e85010e52140c5b181bf0d4e0acc168888d1649071600880eb0a020fd41f980df09d613b4132834106e60bcc94d886b10ee1fb40e981c50a0213cc39484ff08fe2de40aa94e115d20ab4138827918d22c1a1b9c47f13e90d0623f8b8285e70acc94d8877101222fc0e9850109e613fc23f8b791656055416594e115d1099600881c509fa1404279872909fe2df45bb8b7f13e21acc3988155039a4d8c5738265055a0acc1658b29065654d418583410ffe1a0443e4265839a140427f84fd16ee055400884f304e209e4582832d27e631a409c93e281bf11dc0db871d0e52316c35140c381be030a0dfc4fd0a02140c1fb8b62818706dc07a81bf19da12545f98397036e0ec41d18ce106e633f49e9801101d613f4281841f29620f441f2860b18aa339467c81ef0ad615342d988791116442c1218c5b197e030c144802d191e03fc88841bf88ee1c7427e85010e520bcc8a386a7037e11dc38e87290a0213f417991470d4606dc35382cd2362315499180790a064e0467084ff168e2b7c528844d03f633a4565843504ca0dde29f85390b4d06fe15980110a0222340df42f385e611dc0db80630e3a13f428087290a060ddc5b1847d16de1a9c3518c5305a20acc2c08b6d14b62c9c3a081d7068a200c3de822286ef0bcc23b8cfd27a606dc00880eb0e3a13f439484ff07660e7c1ee86a319c21524342890706ee2e1c1dc83d119c90dde1ab8655114e22bc43c885306ee1202179c477036e1c7439482f307661a8a179c1b707660bca1fbc5010a060fda179ccfd27a6140428183dd0a921a1432a88a9214a0bcc1fb8cfd07ba1a140db84fd0a02141c07a89768a0f06dc0318011088702fc8cf442d8ad621e21ddc3b3036d0e5e042808318f109d600883d101d5071e29c85a4837f0b4423d8b18836f0eec13a8397002203ac0e381c5036e06fc21b842c877709d41cb8cab077606fc0e381c5036e10b6657959b182d10ae00a909e877709d41cb8cbd0c622edc00880eb09e610f46528c17136e15448628c490202203440b8813213220e43c88897027a10b421581190cae055439883bb06ea2e541bd93bb0432010c2128c6b10964c6c05e94e0877700440758275072e32f4318843d194a15445db83bb136e312440988970cae305c08088170f2204644068839085a1acc862873102aa10ac09e90b71732329c1d783dd26aa0f442298ca8877732f400880eb09fa14041dd8437092232ac60b843d0cfa18c4a218ca48777071c0e2871d09fa14040db81bf0e521a9c3924397802203ac1dd843d136e10dc1cb827509fa140409f8c7106c2308c6158631193a43121ddc39704ea051c47d439797b2110c1ee8687072e2f6400880eb087a10dc4db8bc70c620eea221cbd9002203ac2aa8397086e)) (q (ReplayFast.packedGroup 6 0x28ea8f7d2b3131547b657d94608f2f1cf43cb51c988921114267843497e72fcc8f28bc6a3834d9456051bf83620652842c47b25c92f16183957c8f2f0b143cb41d183a246fa5b2c41917891bae01886ea8e5300c439440c3805a030a362c02f16c90bc636282f0994b1ce465243cb83a642120b2c16507951c963a5872483470b3cacb405f80be068a1a0c1f906811fde3f087f6989f073c62747bf8056537215ec2bd0f7d319e1988c66a37f13dc9a051bb8e724b222eec5b50bb946c6197930e811707c404551a58e7246fa8d0c73f0c2d452e183925a82530cbc09445bf860a4a5a1eec5bf07b942ce10c90b28c8f43c41038646a18f431ca1748d98c6623625d6c445051a2eb49bf938880eb005c03a4b319662452a8c4c7592629456e29e801d041d2cc616082c71661452e52182c514dd043e08781c485e30a0417851379322295c1858a3ea24b1d343524471a12211c2868d48502d1331e2cc8cc68faf03143eb46e5959e07ec57146438c861122079c7350dc9011e260804681c703cc07146758cea0722452c305114921764d28aa7154221745494a95a1a22a52674c20d19d2082a88ecaa1246e2a4a88ac05d041d1f5e35a87d6a2271b040bc511186ea4812548c2fd1521443e35f81c8a1cf0b0491b50d38cde1a925d0c7230dfd17962f28ba0a1a34f7c55f4a9f954e0c2c4d24a999532372c10a8f2c9533086c10b8d8885872a8423d8a9e856b0b0c54c82b51509431e16382c1153142d6a148aa4a13b283c15b8a0aa12f2a4c4428aa08bcb179433594faa12b07e41068341836a0d02847ca93263e2a822e5c1c9089a12a42e55027801e300a5aacf17043236c2345d5570d1627942608b549a3700bc68d952e89771b2c25d4f579fba38fc11e8f5c9e3303143eb4adb94920aec56d4e1f8e6a4692332c8470cc928b652182b7145932be39a93bc88eb11d4a538542825b04b465742b1855e0a1c1584e19802a007487381f6865314d429e940f03ed0436086844485ef0ca413c82f69c0f086478243899c2e08fc71a40238712008a57dc2c705822c824ebc54f0dba51d22e5c5cb0d99270e2e6823685f72bec17d89c30606275a6b4c23f1c3135666ca82411abd012645c80489aa33fbc71b82411eb134f61ab91109a6717340e44d31947e48dc5284639947e294431c8a3489e708d45e484f29a4f294423d8a4c936f00444db81c487ef27d4a5583f69a4b19e409982af050e4f52688ce791ad208647094cfd848608fc67c8d590432381a67cc243047e387a676c38b071a33a629a931099cb3cbc6e68219209133866708243047a3d8a670cfe304823d5a66ecf5d200e090471f4cd7a28e30e4a5493d4855b0a2414582ac99930bb4a8a46438c8611124e6c20500450bee17d830913992bee183830d06022bea663c7470df53316a1a8b309817075448d4bfb98162fea65fd3cb065132f604d93329973026c11d4caf886211ba4bbc97729ad32ae2a98c9492ef25dc8864ca9946e1ad45384ca78e721a4a652c73b0e622e3a650c44d0889212e2ec884a993b15c4a5341c38e56070c23942e585ca13ca64ac5010bdd0b9e2e682e699272eb4223446388c61242647c033031a141a646c5650ac63c622bfc57f0a852fce2f685e717e52f2600e8bc885cf0b9c11b4c87890a1122642ce710d0e39d2641c751077519063a8864098f7038424a816898f3121409a4c75a3ca0ca2638d4070f620c6c5ec4c578cde0b34a7d4c558e8a0eea629c3e512b5310615b8a32987311dc9f84c2d86820842615c1d3039e24c2614c1c906822fcc10842a18542072233ad2430cea150a15cc95905724c7c4b1446388c6111a611c44d088d305e34390b498272ddc6c081431bc1304695e930c981745146aa81431ac5301e73286871cc12ff627583ee97f745146ae4bf59c7e1a147214bf38cee19cc2a146c78d8e12e25f7c4850cf52fae11d854105052f9e2e581c897b314dc45a4bd58e721cec5ab4bc9804204d2172c2e503892f1e37886f503911a6634c869f03912ae655c85370f61191632286cc9653051c5944bc5a3ca4fea5dfd425088d2eae5d58bbf20961a2481e4bbf8d0e1a348204bbb805e252a5dbd4ff092117a62f481188e831d047f14bb3a93e1a925d8c0a7139d2eae7f28fe10d0a3f725d4c6851ec12e9637e87210afe1af25d0cb070e4253ea5cfc093016d2e6e1ab8359204d2e6633d8500972b156463f4b838a6a08425bec57b2a3103b60768e5296f30a742f74b77828e04fc77a4b2b9b8e2ca609f8ecc964b36bca198fdc874707e40da83a3054a14042a14b198cf204cc24a92c6960f1d1437d4b058422495484781c495d306ec0d9819893eb1c8438b86a493a327d44e889ce93eb0c2418389e4831f064c0c781c493bb1214948429da93e0a724e8c30d164526de233838c9297152c90b40ed8d0e395a070c0ed01c2071215cc94b12ce0ae44ac4335866a0c741738757077125de37883b89213007c21a401b803612ca3bcc02d0f1e1de48f6481f903e1202483c85109011c7e395871f0d4d23ee0de801f003a5514aca8168896312c446bc5cb0799230e2579514917f16d484e48bb803612e2454c5b306b2153431891152215126e318849a91431d4435340e381c607121e5c3cb096921067ca80ff1d7d1a2e26284bf13b918e617d888485bb) (ReplayFast.packedGroup 6 0x5c38f831b199a249c2d2431ba13e005c4128bfb0e3e1bcc120914304862c942aa9135053a11ec5778b270a7a169c515823b0ae2215c18a831b0842112426a84bd265e22342ec8b22964f44d4412909f0e3e2fec3798243164a09048a180170b9231f4209826f04d61d441a482550d4e19b49644aef86463bc413784130a7909760dd825e84275564129831506960d241738213281a09740e482a705c9290e4c285d9130128ae5a685d916911bbe1378a4304cd0a760a2829d0e3e1bbc59882c7028e050c15d86f3171a2bb42ec810917222c34191951128da35d2377c71f0de628ac89a829d18fa29642248aef08d20f9c5934469889213542768445076a104c1f3826f04d62fec1a48315069609048a1825704aa06fc08684690dde0712593cbfb1613090c5924613a57a36f47f7861320292bbe329936e95d751fc1ae4adb80da29a60ea91ae94b344d44964a4381ca097a483c8130d0a241a518c26f081a14ea515c29d0aaa16942b7916b104a1c7c0a28a2b17f61bcc163814702860aec1218aed1aea0a241554a2b853a15542d2909f002e209438f8ccd124d24b62758448924f2fec379824304822c948a1823b066b0c5419a48518646559a3b6d51d0b551c7e89a92e4853b0a7435446fb9ade08f46ba46f398264b0a32cd49d2a39184ea2b86331f310a760a29521288a0a74309871f05820aec32c9521288a1c7c16082bb0df6050c0a3853d2b021bca38fcb570a7a560496186538bb22d6a309d52125c21d143358d0b0b4d0a76a229521028a0a74309865305820aec32ccb2f19062baa329d56513fa0dc45c7871f288a112422284d508422e144008b2f0ea21a9c65081598cda056214ec6130539148e32c85230ca5184e970866927aa55fa14ec5810cfa05141b89565053a112c336936b09021a9c4288751102610143b682c116662c9c4e98b2d0bb217dc18684c30c251db61b8909f004a0da488c8db08df72ccc6418aee853b0dc438f9445088a05649e9844c82b3569436a4145853a05640a293ef08fe2994a25873f06e24fc4ab2936b1062266ca988a6a8bbf15548b5429d828a05649f7944b08fe177c0a38143053a535c53b86f38bb236022efc15908fe05149f7944b053a535c53b85d9258505660ac8a6d028a512c2099565279a48ba1a1d2c521ca276a0acc1452896056414ec4eb27fd05665368a6f29ae29c42ec92c30d12051c6f641458d52177c0a28159053a14f4693866d25c2295cac085d91825056623d9521288a1c7c531866d25c2072453a87512732291493286f324ee43c41a18a39161229a413887ff02b228c214ec59f053a4f7c970429d8b0205142ef839d080a104c493847b028e24b43368c45053a228456d429d83ba340c9e588a30f0a421c4c9949d145505163548a510b36167c2c085df028e051453684050826296c493949b0df6290c53883330ea20a7237dca6d14b6421c3c393ca8bbf1aa42c085df0df6349c529866d25c21a9c52b87510eda28fa37dca510bbf16042098405124e1bec23d8a590bbe298a52cc47b124e24b42efc66d0bbe1a9a496ca592aca46b405389948df710142cd859f0b0229b452d85f7017e474452183330ea252544cb90f314e20a76908832329220a742f386fa924f24c449981d908f624b4336956506e24b84353936b121624dc3a8892f061a13142ec921d124d50be0368940a85311fc4a24bf597ea391aa13c4bf25b6467c43581a7284b21548d3541584c2103465a8392a81f54441374e1f881a0e4a376c5d903b21cec2629001061a1bb470f88710d0e1c3c96e53f186e2104c1da8935080a0dd44ed8a5ca45f265c1b88413076a24c42028375014e296c4ed80bf245d4fbe23f8a728b93095c2e453dfa93e4f562f384aa8edb1db4402889f27954f4e3a8951ca6ef189c9bb45df8ea209ba237d0df211611b4237857b0bbd4f3e1f08dbca797176430a4131996a082c860820d0262529a9dac5f9286d4e063a89380a74f36e436e8dbca74315c42d35397945e176451953958a7a154c2f785a70ade2f1a9c0c74d04dd4d9e3a8883aa6bf079c3a88352998b4ed4662535d9ac6371c11e8d9a8ff3189c35447798ef21fe4187441b883a106c137534181ea01e4208826ea4b7150492d53339642163458f4b45968e2d3425f8b44a65f2c7c5af89e110022d4237ec9df169e20045ad40cd819a1bf2991c2f102d14c7e1818e1ea62b1f648f353118bd609ba987c10d0da94c369778e5f02fe37e2977c18102f63b72964c10d25dd46fe0dc91be950b1124964844492ef33342a989770dea17ba087d32f05762a12085c10b021d4c0e15d8af2a5df328436a52ed94222a942c68aa2a5cb0f9422452c9894e10d2887d0870f0e4b125f3c74b221d171e2e38be6a5670eec616461b899e05a223ac61b08e91fa652a899114ae29443f48a28a43f1c3c90f52838e8a2eca778d49f25c12a7e54f8a929cdf39bc0bd8ef0988329444c88a572ac228d256dcc4115b54276941909ca55b0b0450d52ab85762bb229ec53d0a6e169a94bd3ef0da94a0e16082bb14f949b639087170d451de60bd8778a4d705ec3944a419556110c55e41c78a7e071a515ca2b056e2902934c5f92875496e29c85eea3df265c8f7899aa4b3261c50c8a1f114a2832921c99914ea29b44528a38a42f266c5378a7715b2))) (q (q (ReplayFast.packedGroup 6 0x17c1208bfa80bf038489a84ff15e62bc430983230642017c37642a9a0b23bcc83c89c11f89017e070913509fe184c1da8af315e20a241908323062a485c20282bf272e0aac02f82a895e741dc6f0905b2b323cf2578d44712ee3ca454284250f6e20541b58aed9cba090c80e4a859ac6090c6e34a31a4c60daa4bbce71048640f227fcdb7200a3fa49068f1c866f1db4151833719ba086c57684fe8edb5134542876d1b191bb65298a5114aa295c3768990866b184c63e85ab27ea427c2aa801722d6169419a897729ae104c135826f22ae1d2c0d983b92226097a19ac6130b56104c0708613199a209484f80170aaa169419a826f146208ec18a8c1301c22bbe5fd824316550cd671f900719ba090c11d83351fb904c630381308ff32ac498287b68c271fe407083ff0c260a8c3128673866e19cc66e4aed9ce209047c146138c4a184a542c217042a377a3b6c21b042a3cea309c3ff0c4e44d430580e10822184c3b68a318ce60cda3b6c60b226a1db430949bf84c60c54623476da3da098c62381090de704ac15d82c715c519ce8a28b77027e090474c46139b6e3c748028e3f1fd20864a7944ffa0ee086c6f044a588324934204838e88d311a42528f85047a40fa252c24304823daa234ce1d1ce608fc72743379bc2358c1208d9a842729445108a3514ae54e44c8413181a2097a095ca29057e2952070c12b01c20cdc339944b228e04c41318afb01c2106463e8337025619cc8a3813104c6129415191350426189418d8d5127ba0a246938469165a184c94282411751129689a87b1007214d42528211163211240c981ec894b0e8c9264337825619cca2591472672129416382bb066e2bb2252c0e10c4a084c0958673228e0ffca25913501c213fc2528cc50712106420483a326d64e4c5fe868b111a19de4b180a713bd129689a84ff0712098c6238315094919ce20880e087130e24321cd570436085470844ff86360e2449382890482184a252cb090de50ffe89a8b24874713b422442a384a604b41338109046e456c11a429d840e0e8a13dcc472a26099a109c62701c105165aa8fec82571fe4070c12b028a0a3489a827b01c24ce494b40e187fe04ac89a8449051a051410980e118fa0a7462283e52996051c0a186f31ade08fc6ba429da26a0a8c152827b04fa1aa48a38a85053a0ed4860857d220a0d440e243ff84261aa4070951d23d90a768a386430d760ffc0e441458256084c070829d028a129489a892d226a1aa422483e509da2bc423f82bb137e2bcc2ec830d19c912960a2829d01c2084c354908b226a0ed419b412fa2ae06bc9ba412d84a64772095c12d226a0a24097933902560aac33986d4825f03841098145053a04bc354833788fe0aec571412f842605140969135076a0a7407086a915e20a24097834906960c8418a832318fa111422483e5066e1294577868d0436085c6c78d8b1ada36442ec9182894b44d41da83ff089a13fc32184a5003244c40fb44ff8392140c33d4337803a007ca388010825f2304137933905560aa48a38677025e387c1da412d84261aa40708c7d226a0a2427f8323062a0c8409690f1228e0ed435d857d06b904b622286a921160ed48a3812d085e0d2c1a483370df700740b4805c8cb351fc8ba90c289ff2304878914714620ed219bc211226630b2109c825066e084c0e380e10cb21bec84f855500321694146856f09fe18ec0f18195050606e415744ff828a038427f83370cb244d410985ab0aaa16942b8856f051a427c00c8017002a4fd437d8ccd0b020a7463e876d22fe08ec17594df05d24d2c0e48351038a04d42368af115df1084224842f097a10145774af188fe0aec5784aef8de617649eb938d0e1e17dca718b6a8edb084c19b86590aaa169484f801927ea44d42d581c7164e2eb464e81c10826567a37dcccd1182537c84f93f5002e08ec3774659842631f432c8323062a0d2c89a909f0aaa00642d2856f0ae20ee489991530c851966109876c866f177c109c825066e084c84f80190aaa31f4a909445051a196437d875126be1a9c1dd826b293e08cc21946fb84260cdca22865901c20a3484f801704de104c29e823b04f22b5232cc6ef0ea24d7c1a9920904d50cde0708213213e005460786fa842744d419b82890cb2038463e82132a5619a6a8e8ad48cb344d4a909445066e0bdc37743378ea21a9c334815885ef0a242aa857322ee169c3378c55055a0cdc32c81b905ed13fe1f4855318fa439427f855315de2cc40708c7d0b3651145bc85c50df7051c0a186fb17f543962a9837116612bbe9728c7d15de25da704c54b0a9e4042693c02b006235ca641c3d50e112e1671b8fd704863fba598c5ab0a7a3bc4ac044ffa7ea1694a6b856f09fe1122597cec31d2209046fa4b2d9f323d241208e22964f4ce436a4b2587ce1122577d44507524e52493cf611b26086478144699c86391c6ae8e371c461a14a2d43899c86357410c8e08863733841c48e4481c331f489a871f0de60c6c592823f0486450c5fd809500721ec455c85370a72095414688b505d209fc36a909101c2071492594c886370c6c38f86f30d5244d414e847f18fa2bbc224844509aa11a42768421124d2bbe38f913506460c7413780f10de62fec1209143145745445fe492793c64dbc5b0884b16a50c6e84f88250aaa) (ReplayFast.packedGroup 6 0x36e478f854b21652a164cb830d14e129a67ff8f1b043236ca526d0131e4a08646df492b9aa238246939107101e42945188a4d114324ac12088a0949b184c120892694630e2472191791c712856309892704820e224bbc9770cd2356412080271ede3c147b3926306dd283e9fb861304860e224e5c039031a501c65f4977a092408c6e695991e5d22867b08f5911423c0a495d0111fde3c8c450cd2729e11fae7f08daf1fae3c5401594f083db07b432c476da20e307c4a546fb861a0c0c4c646f786022c52376c30d0606272a35dd0fd2add1ade2618b868ce7289451e893714be43fc538467188ee0d72334ce491ca6382cacc8d5e8cb31254a644647828a249c7049117102243ec99686139b7a3c8c10c90108bfb1304446457d94aa11f45264579803e1bea15ac2b5289114ae50f82bb150d12be312948088df24a4053899088d3294c2ec8a5686bb02041ae9481275602021a0c34122290d7620a8080825752a409542a9881e16aa115ce931bee090476940e1840a099a058c34b05ce0722040c0810d52017e07080b10102017c11590c705510bde50c9237141d0aa6137841305ed08ae02f822b143a0aa450843358c0e1c0c06894828553104c058805f1436286407080811246524c437886b108e20c489a83b506ea4eec4ed8a15070a284a115c0e10162020402f822b05520bde97690048457020407091350eda1aec1da857d231e5054058805f054608ac19a846905ee0d72234c2c712890cd61638ac084570384040876d226a0ed42be86bb231e017c1b38f5d1fd21ec471f8ebd01060d741b390c1049611bc32390090b5e438c295822a81c30204354805f0162519c85a8081226a0ed42098aad216a0e141ba91c101c20bdc19a806d1b750bde1ba8385058e0bda19ac58d05ef2aac03681d5250102c604086a901610b264728a1911ce261c50f8a0d0bfa0f2a058c0b10c16020402f82c9218e36dc1b382f70eda44d43d882a31fd238fc7ae86250bba401a17bc05f0592286450e82dd141d0b26058841900be098c20894ed1b6e09a4154c2c7154909a6a768a1912464f3450e8a0926a202f48ce40b181021aa402f84112169020638f913501020aa420580b101020aa407b80f10c4e14f42d5805f0b0209a484f855528be005c2d3949f1de215cc45086ef04764abc54982c110b90aa6313826b083e0aa438182c387a21122154c57128a509a650c8a1b02b2284a040c405010105660ec91d28103209489a862702b20e740588bfb0826017c0408a1d1432286c4918a1304d24d42040c2a91b6e32b48038fe91d7a01b42a787bf026e04f44a1893f00fe020404285f707f10aa61638abd15822514aa48aaa84d317dc2ba8870846f101450940e1a8522502058d13500be189c2aa80e10b5614f416185a7293e11242b986a7016212f43a88d9c81c303843138159888a511463e841304de1d44353844d02b1038684f80170aaa2094313805f0b02333455694670b4a19c42b891532382104c20283cd287212f40708abd128250bc5348aa881c350a423f86b7155502c633693390d4e1d4484e405fa26a1c7c02f86a901620a8c02f861301c220942349521288a0bda058c05f0d52017c33e861301c202c44128237051254ac60982690552374c6bd8de3138236a2154caf30a9e0dac40b87eb05520cec33442ab88262b52154c2c9027e3a241488eac84d30aa410a8dd31af6378c1348da885533ccc7448f3f1e2209a62a792fc846f2bbc60940b19b6e401c7f4854f104a38fc121836b1fba204c144889720124bac7c9405f81620f8402f40b181c2184c19a805f01620aa413482a3046e104c06982ab23da184c02f80b105525174130947f276e083a155ce3f1fd23d742bc80830dee400c75e817d1a350aa6058861304d6096c12c826f0546017c19a80e118fa0aac191834906960c8418a8579095e1bb414482a90436374c6bd8de32aba36a2257c6bb231e2bac237867921e2072464a8373095e44c22bccdb7200a3fa462882890cb220348048ebd1f260a3c98a42ab81620a8c13480e1046f24ac7ab412ba6720e2c5ee8579055d02c651880e10c260cd41558977016228c40708613066a0aac3b6945d064219ca058ca3101c2184c19a805f05561db411b90c30ab22d94377945d03ce0d4c209871902561bb415781b9016108de4bb85c504c208dc2098109025528c60708613066a017c13482ab0eda17441378a3106460c8418a92430dda2a1420284ff014e2bc69e6899715db54344c94a318c2609ac125826f01c20cd402f826905561db48618017146254445428aed15e235ec9ae8dc702f605e408491ee95e32bc49068af3827e3b6a578c13f1d112bb66ef813f1de52a166b18e711cba56647074a3180be156430980e104d231fc495d35d17f62ca409f823d1d3113fe499893112560cde9e6950c85571db46db90051e3a3fa4021854b241a092c69c826a84d30fa402fc0e107fe017c151846904d2337202fc05f01a6038419a83ff066e44d41558af301c20cd489a83ff066e017c06982ab09fe09a602f826904c225de20991ec84d3017c070833507fe0cdc309826704d25174339c4130dd913fea238f2912ee2a145188aec855736dc8038fe91e3a010ca23931a80bf038419a83ff066e184c135826f0496017c151867280bf44d407084ff15e6)) (q (ReplayFast.packedGroup 6 0x2b6c0ec873b0a2a1cec163872b123a1d9c4f54aed96ea2e4ca868b909427265c5768998866f286c50c833714252b1e4ff8ac7123d29264df93fa87db2dac0c0817f1be90fae7238fe5047a3d920add3f9090a09bc0f183eb07da066496b815b164e292492d40ed81da38d235bc6b7098a13045c54b2783c606640ad81610869292619989bf14921d2c5934b6b9d6a3f7c0be8e3496ab2974539833714dd0a7612d829c96671c940bc4b3187361c0a596c4850869196638c86588d9302f48d8425d84ba1b2229dd1050a76097a105d08b0e06082a400c42110012caea119296964f308c21a48878a96221a25ac491275a12d258ccec70282370258ac48325212c260ea92308c23197c3084afb895244ca575c48f07692b6e48d89fd15b627a2563c1dd153f27b4a868a02952b24dc4c2892113061cac53e46b78d6e2e4253ec1d30a2929a653b8a6f098a266a526c7390c2d1a4639d869094930ccc5f384d7131128c626f8448944b05ec6014a1594e2292416e8a76941f295c4b48b4315b62d7a4ebcb1f16be0c2c4f0457786ea276a105d0c1041615dc02c840293a313144c240cf994a1cd439f8b928197032c06749cb8d0a3ea24dfc71b2a8d262638c953c92ef154c9d0493b8772443225ad3e7096924aea0593ba924f0ebc0c548a18b1a185242cc1d92a191fae0b084b48ef30f4caa5472b8b1a46ea37dc11128d119de19894d08ce74c8c21a467182f61de2334d01d1e4e405c7ce88fd2035196639087270e5619d2327c2cb268114ae098908b0e0513ce180830d160501de2e682eb00ee10ca25dc63914210c1e1838a9489731a243468e7a860f0c1c599830d13a50c1e1848307140111be0ee922a837f06fc909867687ef11bc50842c98b6a16cc7b4427b84ce187c12f4269947e295c528892925aa284212ac031005635d20f6c23d260d026604c864e821f043c8be414593a22a7a040c6dd0c8d017e20a862700be1d34869862700be4c240a2827b0c4a02041a483150646017ca4e8263028a189c3a694ab09e607b431384190ce2182c208840904aa0b244948a5714a226449548a4a84ab10643058389285a2bec2da8241057253b46c241458c4a05120dfcbb112b1051602f8627028a1d3425586a4828b020413482670496017c313867d0ce210440df8d31149a184c0a283890512153462e8813112e4bac6d18f97241a3c2a0dfc62700be1d340408269083250c42088267049627d4a5586710c160f9c98c83d507ee47cc22381bf04aa2bac6988a4d0c26051436e943f1a4e191a1fbc41913ea272a134c62506920c54191805f293a098c313874d295613cc0f6862700be1d34338860b082210241fb826912560b22134c269071107b63a694ab083253245e48658810318940f6808104f7104456a41ed8c4e017c04081ed0c4e017c20c85e50ce2182c20893f904f644dc3f541ed88321d344fa94ab07ce0f5425c81ed1792532225cd1f329f909fe9d890150dc2403213dd3f7141e2a541b1923700da29f46578a9a8103189402f949d0c4e179445089270a562844313805f08321794a4e94310e9a2284493852b01020d4c0d981af0396098c33884b904f6264452b830d12ed09ee352866b2956089413d8c47013e386413f84bb07221fa420184bd0cd22a14577850f10d643bc91f8989061a2892334c46f0cd112e6313805f08321794a4e874d1142249c29589f506a606bc13180a107ce10241ea84b9280e0bd433986fb18821a2c42c8a288a57017c31389f508322a64a16893b29da14ac36f8deb042e364249dd42d1276090c321493b88320f9ca0394c915f64a1c11f8f430d163792493c6270db2017a450c05f0c4e1d34352866b13ea52ac20c8353035e527413185e50cfa182c36c88a11422249c6238ce1081219cc37d87ea924f098c20c82f51c32501c1c88b851a4e3824883880f214a106430589911252029c51848a18832184c0a293f7149a1b7c29188af102a31741c483e7280e2c6242ec9a5060a2a2a42cc2911e5520ee0ee95408fd3121c61192908d7735546ad89c11ad5191e35d836e894b24c44858937114a24921c7d0bf10b10ca65638d331169055e194838e80bf055c208805f09224ce43794363927648dc4a041578c4a055a15cc02f26f509a63098145124e00bc58a415782ae10441ae84912672189c33884190c1609a46988613071205140178b150812249c1b182f9211e0ae405384a509da0fbc22393ad272512964e789df05ba278a1b1c145071254bc40890fb0c26283c9ac885c84d3055c31384110ce21064305826306c609a450a88a1161109a61b182630822189c20c860b0c8e09a21b1c26302ae18a4208835d09224ce4313860b137e311c04f883b26960a3413887e90c260e240a28a0f23fa29a20abc61f0c5210441ae849108321ec401c8c7d0a6e055c13384a504be0d8c1f38446894b31c4a0388b509da118c14682eb0391055e3d885450a6a0284314841106ba124422586270ce210643058263292a2ae4a6483e7094a025c5848613028a2934a1f911713ae20346dc8ff502ae402a58cc613124e4fdc9d8823f154d217650793f910b92c5620c860b048216d4a76937b1b612c26528892914aa28849e692612251262e4cd82bf13152bee6b3821b042a3c1a579c99d060228f2577c993061a297a575cfeb2016) (q (ReplayFast.packedGroup 6 0x1cfc9e44b9994da1ce45374aed8b6a08b21eec3dd2b01292673286df1c9116de01785b68fb71c6c5d046518a9a1f6c3ee87d921f614cc45385db0b07160c3284a09a12603624dac07906b9165e267842f0b2e147439093c292131b8c2f0484b92ce029c4f145198c4e240a158c2b10672106428c42b1a186005c2ac884b2186005c0bc82870ab231fc9bc81b90d8209841f28253131221a415882d2909705e463f826f09d61c923b3c4f103391d5e28c8625263914665c580cd0c420f742d5958105a24c42286cca1239112c64848f3920d50336312871f09621c7c28c8517019a54b413582cb04b6156489a90c3002a00645be8211192a14fc5768b14819b189438f80cd09632e2c1f083d307ca107ca96826b05a22edc38140cd8e3e145ca968347019a156452440cd8e3e145ca96834705a2033420384b10bda1d9c2ce8cec89631c7c28c952d05a251fc92d85590a86120c5cc42bd94ae294c4948a4b07ee2644150c1cd16f1055e59e80c51595027e145956701e20a2c9fc84170832027c1658757226a102c209828719ae03c414582b303ea039407b81571a4a12440a2903c82af10641598267053e5564a5482a1038a31c425893a507dd027e145840b082e104c159841905a609840788287226a33a49fc9567013e11dca2590b5228e1114224936b084212f41e88ce502ae0af42868c411ace4dbc23f884b16c114366c88c98857b50ac4f1409f99d210645048d59013e358c15e8225188e059c3458c41019e14340e9886b10e243bc44f89b5247e2cfc5a189bb8bb24ed24dacac9159a469456742bd97f6363463d409f9ab233a489a8d8f188e027c0ab81670d1632646c889b513c626ec65282bc9b230c345ad8ad116be2d0c2ff938c99334124810904b1da23cb45d88fa9206640a469982550e52045405286331931055e70c81569413106497689a51b22286450d8a09183e54ea6c8c4191b21366e8a883ee99cb2fec6728bb1048231ec7b74d919542033c53c8a7d10de21c43de889f043e3fec0fd8a829b1f2fec7b78d8d99ca09045d8446788ce1242638c4190922451c0fa903d18e241da6c2cb3d247e2b2a6bdcd7b1bfa39ba6bdcecd1c9e05f481d4b07908649b4ac98b068dfb1bf4345888c9a7b18cc07f8085193316cc69e48bb993251fc45d410d8892111408684d9031e424421a4a8995122a6a6b4c17b1cc524262b1856b1e750e4e48483928e1b1c3434745039972097a1c8c50307211c26384899a9acf2d4c2c68b509ac726444f1858d13c13566234899114a6292c52881d32a19182630494029aaf090ca164d3996b622145914d339a0e151c2a690669a631af44344d1b93be22144e74beb8b6655c204dc09b02160ba45f54d11958e4342150c25b054133f66838cfd20ce15348324cfd8a8e15248344c79a19231e24e2c54d0bc243f4871485d83a64ed2279c85d09e6279418189c49927324c146485d90ba2a9a620cc4114a13386aad8b06895712ac4214cdda3e2097c09892b698f7381c6ca44ad8aa24e6a0facc7b1a610276088809d095a07d2662d00b1d8205f47214caf8dea496a656cc7d0389327617985aa98f7310491b933298f30bc42a14c719f0641e45aa8fc498ab05f426644ff935613fa620cb570b1a2d62611c60d275d307e50f84c5143127464e8897c8def13640ce46ed8dda1bdc5034c138e6a145250bca17143212fc50f4c1183aa19da607cd691cc52fee67e8bfb047a34425fdcf871e1208646cf4bb19762394a238c02f1aa910c655d8ac115064d9439d93bc80430084218847097df152c88b4be78c6627aa5eecc7d19292e2e3128b8b17930b441374bb19abe08647054bad8b7a08ba5ccc33305962e625d4c0a7140d2e9635a931e971754b431283470d6d2e1e1aa8357209d2e1627a84f909f62d8a56bc2c115ad2de63999202825f0c640974b77891e55925aac23f26792c9e18b923c819f141406749278c4e249a576c33317cd2b6e39b91b2958f0c649a544b1813a12c22bac5f70ae91fde01887f681df03bc63d48fb89d623ea410c4f710412a561ab93169427136caca49fb88fa435a4f5c357233125561598c108e5717cc2fa88788e1329ac2608a6e8d6f03341f293fe89ff2afc55984c313590cde9c5835c853b2adc0ee942684bb1c2435f928702f1056e35b89ff140e12fc4fd40cd89160fa41d7839b07620f94202855904de0ccc0ad84770ba22924861826b002a005c00c8337019a1cac6be829d04ba1d2c4c48be70e4a1d9c219816904b20a341a689ea84bb11dc0ad826f0ab210141f2839b075e0fa42e883b1066e03343958d7d053a430c00a826b14920ccc5ca947b28fe496c108825f03760bd412e834f17de325214ec26b149217441658109051a0a7412ec72b04ba329403682c716d60c3454a897e84bb1cac8b181cd00da2bb44528954819b174423b815b080a0f941d883e9066e430c00c8017002a09ac2ac8a49075e0e6c137833316aa13fc9e680cd051a0b2c1a6825d13122f9c392876702d209644f5cc79038903368618019002a15645248a1304ba1d2c066425d8ab217445ca947f0bde27ac108825c9427174408489eb053b1d2c14e876693d7284c0539243194a27ac52d920314e127ae0538d030ec2297a19bc3370e5635f40e6806d12862504a86893e8ecf1d2c5d2472b958e) (ReplayFast.packedGroup 6 0x267c74b817b1f021ca41438f4e933f3d6c09f8e96930f44d47ba91951efe153c01c909f1efa3e0462886df1026225c32b85230c661a1c7a782871eb5243607a8d9890930acc1ae4775873652a22e7c64f22b914860229312892b0e6c2e74107909206b4083845c87e7441c33a881081c70ebc1ae4097812e36b407185211f35025e04b8c5b1fa5025e1f9890d1faa00d404b8e3301c63e6c89a81f71f7614d43ba880d101e42c485284951e2647ec151824b189a3d5224ac21722363f241d88a1087e724347ea80e3012e38cc7cd8241226a3d547dd82a30eea3c4c40790a52236482c7e4409781e2025c1f980e304de0c84146409787e6038c4868fd5007244d43d8853904de02dc04b8fbf280e3d542208c9f051a432c1a4849507ce3eec0188fcf06de203485c8c432a3e124c7e1843508ca11221f9c0e31d660a340718f9b130e327c20883f2930f04fc6d6407380ae01ca486c0e31f364e2c6d68521827e3aca071c0e305163eb48ca8e330a4208f48618f5511c3005c189452185163eb475980e30a423f4c8ca8e3302f6327c470841907ba1d9c09248e18eae038a468c0d30ead14861458fad01c6327c2c091951c6644d47dd854b2186005c1898f55047a020c29080d3019914867dd8e3327161efc6d643138562493a071c0e3226a3eea071ceb305163eb40718e3302f63f54121854f1d66409c2db40e3a26a3eec4128fd301c636b4759802905163eb47ea8313047e3d5455c82a3049648347894313904a3f4c89a8fbb062631442da880d1eaa426455c82a304961094789431391aa1b8c1f38fce81c73f5464f803505163eb4071823f048607dc7aa8e330a6e025445a80e92992057c0ed81930a5d076ea81934081c73f5489a8fbb18b63f4c1458fad00c60acc07180a101d21dd440b88110ff643ec86c83e72992453c7e7816b0dc6251c18981db0a411dd68a08eb281c73acc01a828b1f5a38cc0bd91351f76316c7e98c9f03ee049429b91bf0eea1f1411d8cb901c643623e2c63b26811dd62a38f55010616da33ac0830f8a1dd487d934f015a0c145e643f38066063403a80e707e50e4633a839091131ad418291f888e3441c1b58470840b00c40178e0483b747840ed4023840a0a0a010d3ed0042008a3c3c1d7068912be20a84ae863f1b0418f46c399ba1c0a274c8e30e0112be36184e9095e1c02361c41711c512be3618325095d1b0e27486c28ee7101c9c94667a8d6441a2d0c9f50df1140e18a816888db17dc2fc8ad288ab17e44638a4d172110fe0dd815f0a051036018855108a90fee07a803528f90b06031835c824b269463889ad024a261c1fd89a3058248dc446847708f612f44d589a9085e0dc421f43fb930e269433389b1081a243403683fb080a269a1fdcc71135a16844d7812513661cd40ec80bf0bee3504843919f08ee11ec3be89ab135220c4217866d07f60dd4236440d84c2267c4c38667136210342c0877311c224323b9c9a50b4226bc63889ad03b201b46a489a1091e34da206c5a1135e267c2fc898718e226b40ec840d121a01b4ac487870ee510362d089af18e226b40ec899f0bf2199c4d88987134a5104ac4847708f622644d490ef180210344d09463134d199e4c385a1135e31c44d681d908fe1634333899f10bf17e4a204667930e31c44d6866713424f4463d4667824a26cc2d089af130e163463889ad03b211fc16389a50e6a199c03188d11352237c24281330cf242a44d34667824a26cc2d089af130e163463889ad08fe0b1c4d287350cce21bc45b949913521214165835c8ccf16844d78c71135a524c63d45a1882226922c7c12305e61cd423f81d90a2a21bc42393bb116e047c938885f210a163c035854922f2040444442f388fe01b416393e0824b04944d241b590e206a48ea4125824a26c44c382c718e226b439d81b503b2145443788b705e626bc2c68ca70e225102179cc71135a04944d8873b036a076428a88710f06261c1638419121a01b4944920e824b06d44c38c71135a04943a2955b091e0eec63e89a102420aec33385a105e626bc1ae873f00c6483a333c1250e8a06d463e81c90cda26a41dd89a1194a12f464c886f108e199c2108cb5a26a1112652c6a9051621a264cc1b518e226b40ec850e836b261c63889ad024a11fc23d89b1135226943a2955b0cda0eec0e489a1067206d40fd899e8bd318cc07f85e883574ac40a781a9034a06ac9514c9583ae11f432f82c5266d31ee130890c98e3103c4d24c01859e32d23b9d08d133d049609289a48c0707ac8db4125881e26b430187730249238620989a4824b26bc4d885f1134a104c247890d024a26a41b895550b0251149b59385171630023b9c603136250144d24603935a2694209890d0ee6180a46fc73f238a4692092c47b0249180e0ea89a70c0e267c30189af0e724d4491489868ee707743b98c71210d1dce3c1887126a104960ec873f0be2238446f9493286e21ac438887721de20c43c1889f0c32151c63d8125133e181c4d38d41252a276c92b806b010a4d1c3b980ac824b151c0ec84f5066202f42b4912b254e037402185650b6a009c0418593110642643ac808b253e04943d44c7b90e21e0c0369229210e267c30389a698e301b44c34c018e461c6c25e86f913552fee600948e976f104ca254ba1943a464c50c4b999732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44d40018d8300c2051c0868ec480c3022c77b80031b0603347808e05028e3b140308243062501860018d8301163bdc0a390cd011644d40668f0100c216cc1618eec80c3081474680031b06022c77b8239226a3b8c0668f010a9e38148838817028e3b1440890fb0ef6010c03089091df604ec036935707a23bb209dd4171422034c09d826f081e0b445d0420585463a84001808b226a0d7408680cd1e0244d4771854f1c0a0904102831385163b5211cd1351dc600ac286408b811608e41518e8c8473000c6c18477019a3c0489a8ee306263bfc2aa844d226a3b8c0668f0108ee000c6c183131dfe010c2a7931b01a608e403088250a3209bc702949d07ed022e11c80031b0611dc89a8ee3019a3c04750808b1d1a0c4c77f8555104a1134702824114210c4e021802b0a9e314410c8565101a53c498d8c252132183c0ea930b18d5022e11c80031b0644d4771806106f23bfc628880d216e42e4189837f1dce01142b1935501164bd2189c0031b0644d4771806104720de477f8c51101a42e40fc83131dce0dfe3dc877486f315542844313a26a3b8c0668f010a9e0dac40890fb101a42dc85885b506aa086c2b1935525ea3b1424c810d0cc6381464f8241189a453430787d7179908e60018d83226a3b8c0668f010a9e0d541d7839b06d63bfc773880d1022158c02290b1216e43ec1c0837f0116086c10c8ec51d1a043470282a31d42177424c8c4d0c1e198c78c82410d5e2f32045c0cd1e0244d4771854f06d6204487d88170ede20340158355187e30ec4a58c2500de183c306865f017e075409191ab056656647468239062616cc7f983f30932022c35791008627033478091351dc60d5461d8eed07f21eac75085b5011508e60668f01226a3b8c2a783550baa0a8c75082410932381431583790471033606691951c090a460f683230dea1bc4193831d04de31d427e893a83db1a5439640cd800603341ae91351dc6000c6c180cd05223bfc62888170ef600ac15990c3051643343ab80170626034c0f642919dee000c6008d82819b000c6c18559019a113477f821b05222344762444d80c20ebc28489271d1a08547624291a26a3b8c0018d830056314410d8219102e4334746877b054607b60f68ea0819b11dc0018d830ba244d477180cd01a6104c2058417089a152c62886ad052111360308a5314964bc452840cd80c230f40668eff075e249c2d1940f07ed03361e98eed07ca3bec89a8ee30006360c0158061187a16042a58c51101a205c63890b90ef63a34151826b1d42033412d84510b7a547c1bc8ed51dde32bc2264291a26a3b8c98d852100860a44773488b81c614223dcc3f107fa48d4776450d8006360a1edc03b21850a463ba8e8c80c31434750829100c23812148c6251e02000c6c191351dc6182c2ee40618c4a3c042868ea10b6a44d4771854f0006360c01582910c1620943d88eff0a6a252ca78932b0ac63a3411f8ee707b63b54030908b05660a24878880a8a1b44d477180031b06189c77f802b0522182c15194f11d190fce1518ea085230a440018d830436086474683db9d8a189478080031b06182c89a82a31dc63a842ee810d1c090a463138efe8007316c77f8c3d006a430c780800301ea44d4135826f1dc6092c8da83b1073e0a4477b8ee71c0a3174406880f216242dc8528c4d1d420a8c12b8e8d0eb6446c2258ec5219a0b441a7824317a214345564205840a0fca148d1350762043404683db1d1908e61ea8eec80072f0429b80031d42106486c823904c64d02001c03521863c0462d8eff0a8e182c652800305223b148668287047e025c99682d7111642c45764291994a000401a90c31e02316c77f85470c1644d47718c9f08320acc1488ed5047e4cb444590b10f72092c1338753292a4372148c03521863c0462d8eff0a8e182c8658ca7011a3a3410b829126d1329e62d8eff194e3262652c03521863c0462d8eff0a8e182c64c91351dc6327c2da932b047e43346528ca78ac60e7c7734ca5a26a3b8c62d8eff0c16252c10b808d1d19327e2da8e05040a09049954c99883201e2459c3d10e050f6e0198ee31dee3b1484f8eff0aca085c346888686f33b141aa806300563144acc835d101a205c74690b721720a8c75081f11886023c91a849307e21dd47738563008a0e041bc801308960f6c777410d81e20f547768825232a3c046998ee305163b54086860b193222cc6c14c9981e231ee2088078916716cc4128eff005622cc995824b047e2ae4750410d85163b5407883d51dda209477f91951e023b8c135824b116603c4137834d0f6214e401c8c3d1b064374905850721b206ec08648b3aa46203463890b11d1a0a8c750823f116531c6406909900561594021821929e2182ca5e81fe98030f8423b806306ba188423b8c3d125a0f72569c4190ead28ce0ce812480b747c4098805b19b926ce86e835c936314d410749af935e28cc15f8a76935f0b1c981427b84f609ba13fc27f1fca3f7c36e8fe2935b05fc8c545a38aa651fc34a85a293572d845ae85d9154926a645a8cb90329269e1d595528d2b1a6c34a8caa85cb06e40de82e4934b0d1c1ae49a38e96079a4d0c5510cad0ed624283b483cf079c1a9499f9ad23b82075c32501d5261e89a805e921b243474b89871ed20a2c09f8f5a930f261c70d91351eea) (ReplayFast.packedGroup 6 0x43643d8818f273d064e02c82a300061b7c12181931aaa37bc2b281db043b03d486c41db86aa153432b88a7115e0eb440a800506dd064e02c82a318fa000c36f854d0f62025429b823b031e35b42b281930b660f546bc419383e60d54236418f81d2501c0af81db0326141a0c4c02b06fe252a02cc28b043e0284001854d050e0acc89a88250f62087429a845503e208fc2da8c1d18323b1c7528c1b06aa18cc2c18d7504aa56347678c51101a204c43c85650ac63a1476485e300b2422c0c782cb112e157c319854d0cae4bac36b86d10cfe161c43e879b0ffe062419f898e8b073b1c1aa80030b9e3a142b28499114e23142abc3e71d9d1156145821f0f6214d4412821d226a000c2a682871d263a3c74a86df03e618cc1aa84551ade173c73f856507aa3a5c2d9846d8a66225c4d0445580060a1c7478633051644d474a821f005656341f38e9a86ff0d542a685d518a220344098879112e160a14bc04304324c6a10fc5d1045608fc1218df0843b3b4411f8e9c842736046d58ded0e5237620fdc2c7257d05667c3823d1cf1055e20980c4827743bc3f18762818b03d40ab82d106ba12340fd815705a24d7c18a80f52b22527420582610832084c2e8813b28fe0f84337820d043a0d7423b841906fe155c0ac80c50a9615247f882171e6d087620c85d101ea0d7423b8acd15962164564421383f6055c168935f062a03d41ae84772b22527420582610832084c320913519fa08740628acd15962b2414b8ad0818b087c06289e116be1fcc57f40c5818a2b7c572829783b209962ec950c843f2cf459f8b4303b226ea0acc1591592087c56e415984ca2b340ac8aca84cb17fc10f8adf15c20764a20421f85763c8210ec1fb02ae084c1308641226a33f42058419153a2a8c53c8a7f018b0aec062421382ae0b449af83152b2252741308213142107ee0ab82d126be0c5420c853d06ee5644199840b04c2182407a835d09fa1b3414880f1226a135425483ee818b048406281fb04ca33041ac87d10faa1ef43f28835043e087414d829725a648142c287070c6e07cc97a87cf103616cc43d4157882e102c13084550b4616540ab8acf16822d6423680c50e7e076430b87cf276a228c34c8ae28b2b292ca25885914a1055e20c8bd50b461154130859502ae102c450889d114622643f288b7106a43bc32c858d167a2b2c6c282c729321d8c9028227168e2b7c1ba8afd274a1c9232cc4550b46198c45045a384c21654205841914a62cfc5ab8acd0d2a2d7222ac2610b2a539c20580f101ea106422a8a53167e2d5c5668b5d26a221ac87786ae8b2b42d42d144558ba2055c20594e701e203d413084550b2a2b3c5a08a550cb249041db913517f919660ec8acf03f21b94356923f0faa21cc41a86732771165627a86591496288419880c503b24d4443590ef106232c491f9205044a089c2ca8a350ed20c640a891548cb3163432c8ac90bf2076423f94408cb3198c8d24455a9ce102c07880f504c2106459e8c4114a22d6456591a5058e2f5444e88990fca22dc8778763293236146588adf168e08fc12081f90cb24ce20abc41902ae1154550865316ad115620c81571356539c20580f101ea09849a8847f10d621c42d190ef113e11a422a8b3f159a1abe658923f03f21ab611f8241071219661a38bb088ab17648d28b4282af102c07882610832055c5ae8acf16b22d84552846d22de076458091bd097a131459389e282af102c130841917aa1964a2590b508fe2cf45ab8acb02ae11543e788a315be1a6641a8673a22230e232cc40b0832196452b8b4316be4f1c5ad465984c2155c20584190cb219cc5298b3f159a1a569a8886b21de32c491f81fb044e2b840848afe8ce71714331c8a310e64d4232cc2610aae10645ea8a5116ae2b2c0ab916f0f9e2bf40848ade8b8b22844638a208b4710645508aa314f24bb40ec885e8aaf10645508aa324d229e21ebc23d1b3d006e2ab83d70872006a2cfc7050e19165e14791e685cb06ec172457f8a9e442a286c54b22f1142606886c280ef1c5c03b42e98e920ba2235c0f5134d016602c846a8a070c6489643fb8906165a1d2c3a507f513761ac8b868503106414044d98a0a5062268c7e9089111d6088867288b7151c3b640b1866602c20e1c1c308e9113639a882084bb136c12e40778e4601da1fcc4190502058e864916d0bdd032e0b084d9242a13741e3840708122d7c39187eb02c62d5c39a840b084210bc06589651692100c0ee837508b5032e0d98d2d01950fce20c8b1f0d962c6c96d8871113e4f2c54943ed893a21149664339891a1d3a095c12b18890ba635f84d0836b06d495842b180da4a24958428181ea0ac414082c391c2430a140c28106b90ac62e28cbd056248849ed937917290ac614085c5134a4c0412b835d0ab231fc5e38bf3293e0b4a140c28102f2005c861428185862e54140831d05610a06161833904ae094c5ca86c107da240c07b80c70b8a156418e828d07ca104c20582e9050226244db857e87db171427e86990ab24a0a1c9c46107250dfe5288a53144221744c842c385862e52189c3ed16d639040bd8ebe858713ac910872504cd08e632c949f0921081611383010f4104ee3a886a4821b0c8428140cd88ee1aa2045c59f0db10186030873b0e7a2c72030cb590e862c82001c08b1dee)) (q (ReplayFast.packedGroup 6 0x156402790c3002a006401d82d104ce31f416687570c4a03945b2825f042251fc1f28b070e8a284c3f4404ba26a000c02582871d6218cc00282d12682360433e94571dc106062a48192800b06042ad8181007207dc29a81db0096013c00283d51dd63b8411780a100063bf41438eb11b020a2c769802b0a92441c406880f2162426414a90a5051e083474582190e5e53c4212868316110836151820d1d3e092c16b808f175908be0ed804b186a013c002809f0302000c77e85491b020a2c76982871d621ec42ad83d50a6a3b84775802b05b2086474582a31d3e0b5c04785bd220e20348588295045e0a3c125820c85b33b842a4893512521a1477a839b269a3b920c0d1350096076c7018003009e3bf42a480051b023b8416c818105463a2c2b2821908e22eec406860b21320b6e937826a8303076c002804f00963b846c0802700063bf41438eb105163b4c0c0828f052a236a0c0c0031dc2009c62482d31da63ac474f82d7101a08f4858913f1dd6205c3fd833b061e06041e88ef885b3076c002804f009630d404f42958fb242646358d451d160a8c74f41db81aa0a2c8ca81db04e70f940ce41db850e0a2c02780050ab2430c01d804b03b61d5a12ac58d12c9076e001841907f2055c1698af5051e3a946ba8ec71da2105c3198c510a96358c03094191882203419f87d9098a1e8c13941938dc20cfa002d1352416013c025800305160a1c9c58ef51d623b4c77e8ee119fa18cc34292eb218a229c002802f0fb209dc70190a305aa3a7c02ccbd90f61013e02780590c4616ac06ac4131715016602786230aaa0a2c16882cd058601648bb8b8b16ca1bba02cc6230c3a0de4377404f8096000c1438eb10c66013c89a8ee100b219f4a2b91b51b010166a73804f8822000c02582871d6218cc027867d05a24d046c0945700b1013e025804f18b63602027c04b0aaa45ac74585a50ae23b94027855d00060a1c7588633124e3bd41d48ee126da515c40690b708fa0e0202cc3a91dc1012e001804b0dbe064c02c80d5031f153432b918118b9035602c8193031e0354001854d07a237fc4629345115d016602c80d5226a37e202cd13504aa3b7c1438ea703b6064c0c780d50006012c36f80590a9a1744145920b1aee0a5476b83570ac60b6474a915107a2059c0ce87011dba1dcc27f42d983e616d43e48d4c852b0f441fe839b2952067438092ef1d0e08644ce4255924e076e89a844907a2063a0c9c0d50006012c36f80590a9a0a1c29486330c6237cc75585e11122223c40a88970a46317433e8ea708723ab43428eaf0752539a0c7c0d50006012c36f80590a9a0a1c89a818f0a5218cc2f08df31d4e224401781da831f035489a800300961b7c02c854d0cae22bc455881521f617842d98dfb18ba3b62082c2d7117d03561f383d50006012c36f80590a9a174414582870e02041404a88f9031e149429485b31d523ba42ad8ed90cae563406a88a6831f000c02586df00b2153414385e1112220540c786330326156c75341938006153488b418f80b2000c2a6804b0dbe178487b888e820b0f54001804b0dbe01642a6855b020a18cc5aa86571d2e3a54a9288aa820b000c02586df00b215341438ea71d1e51cc5e640d5800a0eb2025c0d50096000c14582871d4a18cc89a8ec704aa56342ab40d5809600e4001828b050e3a9431981f300b2153432780d5020a3b2c1ac909f22f63b4474285650ebe1b742ab410587aa012a06ac04b0516306c2d785b5031e3a4a025c00305160a1c752863303e615346fb804b006a44d4763802f2b1a3b3c08290eb00ae01547648e8518ba203406a85b307a23b2a082c28b1bee44d4763802f0096000c1438ea50c660ecc1d88ed119e23b3206fc057073243aa025c28b0096040a06ac3570859012e1458df7020a3a4c6ba802700060a1c752863300b2563406f82db05b2020c2a68c19183a1efc06b80d5010615341aa85b5004e18cc0f9836b11aa16dc9bd880d0dae061439590b10f363134877876910fa489c2b4804b052904161458df71aea009c00182871d4a18cc02c854d044a041489a8ec72b1a037c8a88ecb0b6602143df80d711aa16fc2db41898aba169a082c28b05aa037c081d1351d8d037e1458df71aea009c00182871d4a18cc60c8c1d00b2563462e880d102e1f643bd8277001e040c06f81052466035406b927a80b3000c2a6828b050e064c75281f30c6644d4763835500b23b4462d85551aea189c9b69457101a204c33e88970b4a195c2ae85d710f10166145819300060a1c752863303e6306c02c81891aea2f0429b8455031f063c45a445583260a2c89a8ec71bee31740c9828b000601641438ea503e618cc1518e850aca44d476383550a9a20344098879112e175c4d0418985463a142b291351d8e00ac10c81890bb253c20c9c0590006153414382430dbe44d463e82a303263a1c6fc8ea7157220943d8863304963b7c29b88b5031e35dc21290f70f69064e02c82a318fa090c0018287032618cc6f98e81157220943d8824b1d5e14dc45a818f241a35c20c9c059054631f400186df0486153414381931be63a0455c88250f6207bc1258eaf0a6e22d40c78d7106fe42ca19fc657230231420c9c003032600ac36f854d2431076e40a836e8327090c02c819303b6316c4128d5483b731f46bf8e0101d2) (ReplayFast.packedGroup 6 0x419c8348ddb20ae1b8c0828f7b0546070c79b40e5809641a437180511bb61e243c5909921f6433c07282a31e6e49bc55c420d84962e7207dd13501120f540bb80390516012c25e8701018e33f4028800505661b84004820d0062441ca46840d101a205c4098493216e42e43c8889710ca53bc08c86570a46133400780f901f614a4317862d08fe141439d9351023e4ac4437886b0fca22dc418885517c21a4c25092f5078227945a28ae5240a02bc69289cd15a10836002804b00a2031c89a8cfd01120f540bb86e100120a1c0258fb900a2369c7db86e1051612f43808aa7047e3d341518f0f0387086452b400983e6522c2f48633001200a432b8dd91ba2375c44b8b550b66365c29985650546362a0bbc04b018e33f4002828b050e05dc0e190230e523eaa0bbc09722724092044c28b009612f4380913500a20014143816b02e205fc0be817703820f540448097204a373c826903703e603fc1aa803106de203407890b9299201f43ac94b300d2130c52b40898096031c67e8051000a0a2c14382b3038637348119049206a33447d58cd500520d548c6808903e603fc3199443101a04dc060833f0d0619fc84c87d90f4a1b4c63391e70fca109414d41c38516012c25e8701018e014400282870dba070c6d28f9d1f423ea401485b3010227148c1860b0b1a11a20e1c6dd0516012c25e8701018e33f400281f30c66231445388af1156205487d90e3204240641ac85b3219e21e42ed860b0b0a11a20e0c17d02fe04d47248e571caa34547124193a08641fc36f907c818f189c06341699c5605046ad41678c66447a09ac02d0221031e06385710aaa42b2063c5550f6244d40634111805200c46b040c78c4e064c35082cd05a205a408885550b020a2c14382b3038255dca0c81f722ee31f41338015002e0064063841301ee14f4a2f8c9d038a097c09a823b10ae059c8ac84210dfa2c741f98b2283832f240c9c1930aaa16942b785ab22d64fd40e38ccd1206104c0fb8017003208ec135825f038211cc36a41bda9c222f49d941938b56104c0c982cb04dd064e02585ab05160a1c0b3811105de06f40b48051000a0acc0c982d2837b0fbc2029392832718ec19d915905aa16ac2aa85a50aba240c20983d103ee00940c981c3012e03fc0de905d144a39d20dec1bd041a05ec1218c0320d108360a08d6a838713740e180ff244a1f7c3c7881502320da40bd899f1cba153414a41c389ba070ca948fc71c56076c33841c3837a05046ad82431b5506f609291c102de0504106419389ba09cc0c981bd03860a540a08da4852b55c446981410bae174c21842739b9e050482041c3a04640ac72a8cd11f56335402441bd8a9a15448114193aa52064a0b4d48105a20aa2088d4eb0c4e06f40dd81b9035e05a43508697022211cc2a0930e82d306f40dd81b9035e15540e385a5120616ac1c3930e822306e42aa804b05160a1ca4f86a10d3a070c0888169037606e40e181bd035e4c3a0b4c1bd194104460dc85550e4615b4a2f8543080a192404e811107de129c1d185c902d211d4a538c78845f05fc0bd8e7684471b7c2a68af682a3063c29489c48277154407f86332685015e01a80570f8103967bd823f20d101c67d9905d203a416c319883e80a3014490583fe80a3039409d841126820d3419982870516012c01a864f22f644d4072813b01ea01c40298051038a0d3c02b803d17a243641688c5b00c60014159826b04961014905840f08624fe40a88cfd024a344410681cd044605f4139822f20964104798902d0b1a2ab422593c4845f08bc4e58fa484e729044a2422f82fa08bc7939021202e4074334901f11fa1a142538945156e2af4a138ac4845f18cc07f81f3005a0d548c690c5101a1f643ac91e7014649fa111ce491ca6395c7128e4f231a4604631420d824a05fc0bd8449088a1354210820d127249fc4a2420d81b216ec3be8ab3284a2afa09dc0790c9e29fc508806305661064551934105a209849768aa514f2088c09d87ba81cb03940b1c41918f503968da80f5006a07dc29c85370a6a012c62d913519fa193c8bd800505160a1c63e954f04d60b441a6834f00e24364297803d00ae03942e4823b05da10140e482d502ce1f1456393930cf60fbc26e920b081e112c25e81630962064c0ed8e7320b641ec9358fc683b7090c7358e2b17d639d20c9d03f1f4a41045f5902e82c733f40b181931ca64124796904b1f5240a4819802d1a79064e26e819303b6392c72b8e251c9a158c5f541db80c600b40ed8685012e409481b81f301fe0f64a9741db841a029c521419383b63354826902319a23eac024902a82c733f403181630326076c0bd820d0d0a025c89c9068841b452448f89ed0886280a0edce311cc639f431986aa8327090c0c98e151cca39a42b2803126920da20c9c6850dbe2e4c5c885bb1309058e67e8163048638bc73d86df11a5058e73c9065210649ac7e840e581ea00d4038805317a207dc29c91350c9e45ec06487272416170436a404b8eae012c14580b304e5012e56987570826012a027c4ad1891012e1459195226a0a1c161855902c61d5c5b290c30032005c00a8157082e102c1f283d3089e03dc0728c7d0dde2df4a548af51a3635ec223804b02d2071414f941c809722ec25a869f118500eea528914800b0a2c002804b0586))) (q (q (ReplayFast.packedGroup 6 0x12c063823519fa0014072918d101a426413983e70822104c050816f050e025c07f828b02e20b6c7a04171a31a203484c89ad2316336c79881710432010c21281371822504a072c3d507ce012c063823519fa00140b78029050e025c07f828b204a419c831905702fe039408c427387aa0f9c02580c7046a33f41438097051609cc812906920c6415c371810505463dea139c0890822104c02580c7046a33f40028287012e03fc8c5816b0f6209bc926853526b508d61b8808882df0a1c04b8089018e014402580050516373c6f6816f06e2376a0b7cdeb0a8e03fc8c688170ef626b46f383e707a235ac0b78ddd048602149194187805217a20b4c6df0bd1059e89a9020822308fc16b808f15d901be62888170ede203484c85650432010c2128c6b110e1b2403740ad843253c204ac1f326520c043af4089818e0144025800505160a1c89a8cfd011205a408880ad02ce02540bd901f1f3a408c812902107a207cc07f863320320d6404285b324f23c9c009882f0f5e4d4c2b183f1030d004e07f81f30fc2004c8f38045051e422c80b4095800a014489a808902d20444056816b0096031c67e828b050e09cc380901f20be418c7da90611cbe1b7c0f9863307aa414c1ac85b3020a19447bb9225012a501c16a830105fa2a6c130823484e700140289135011205a408880ad0096031c67e828b050e0f9c1e88e651cc639247308e271cb629240f9863306b216cc32891e7244a0a3c180875f0aca158c70682731cb1059e6ea8dc107ce05ec6b04111805a00a408883e71ba902b6143828b000a012c0289135011205a40ba80ad20c237647dc83e707a207cc07f8e6320aa0d6404292cf02ce010c022828f1e6a4144139c20b295102b6143828b000a012c02880c7226a02240b4817519fa02b480f905f1f6a1b7c0f98633041a0f5482983590b6604143288f77244a0b5402c420da03e397c0ce8176815b0a1c1458005009601440639135011205a40ba8cfd07ce0f4405690191b823e748108e4906b202142d981f301fe18cc032882f0f5e4d4c2b2856307e23c9c0c3d4a9202d02b61e883e7050e0a2c002804b00a2031c89a808902d205d467e86df015a090c7308d611c4e303c72d82a303e618cc1ac85b31c1a194410c80430aca48943d782d50ed6083462340ad87a20f9c143828b000a012c0289135011205a40ba81871c4e3ebc04285b3112602b20c3c287051600140258051018e44d4044816902ea33f41e886df001105d604b902520c641a46ed81f301fe0f9c1e880291cca415c12187c706b202147bd80ad05461dc49ce8f3682d300140258051018e02240b48287012e03fc145913502ea33f48c540658ef6004c03280a882eb05d4826908102f60f9c73e417582d6025c07f81f300620d5467e8187045e0f440b78e571b9e40dc8c68085101a205c00990b9008601149a98f31205a0fc4a54416f806205ec0b781751cda39ec6b58c0918a2203440b8811216242643b790fb24a238841518e150432010c5ce8c6b052619dc037422f845e411a0c3c03907ce1c0482380f109e62e7ca0382ee82d30d54044804b018e44d467e80050516438c406881710261f643c8889702d202841f383d5030e07cc319875d23ce489409d92eb1342332c8219031208a198434181cd0b6653941548878830f0a2c0258701000a438c40988970062031c1438fcb1f9a3e9c7de86df0b66148c323858d14ad05a600290e3102e1e440188089009644d4028828b050e070c0c3875d21c209cc0b484371c5109ce00290e3102e1e440188119001e43843ae877b00a20a2c143923304e6090c6d28fa3028210dc7d2427380a2012c00282871b563f040a084371f8d061e00290e31026225c40b8791101a1f6401883550112012c063913519fa01441458287030e076c0f980ff0c66489409d92eb134222246e68cd32092395433e868504e6027ca04896283b73eac0bd8e30830f0a1c14580050096014406391350112070c1e890e3102243ec409889706aa33f41598187052e389471786df04464c9c32b8523060238a42938685086e076a14bc00521c6205c3bd80310096031c89a8cfd00a20a2c143817b1b4a3ea47d08085015600c41aa811504e601b447440ab81560a5c12082959e1a0a8c7a54187a1c6204c44b88170f2220343ec803106aa07cc07f863323ce489409d92eb13420cbc33081cd02421b5c14a85d710f2061c052824103fa49cc911418782a6061c5f68e5305531e6c14fc55f25cd0a5636b81cd02a60a540c38bed1ca639343cd8c2326f90a560e686b502a61dec1aa8295014609cc0098bb91b86372c05d91010c1a4df214ac15301564c1c9ab807f2446330c9f142738146019400941c3a1c6204487d8813112e205c3bd8791101a1f64018835507de070c07f875d244a04ec6be82d51ca241148a88f6d04824c1c0328ba283873f347d38e2d01f7090c11140898096031c89a8cfd00a200141458287097a1c0404480fb026a06741f783b70386441c8c5881301fe040407e889710ca025c13986dd118a523429184cd0c5e128492f935084e73eac37089e4838704d467e81c304e6408c7dc86e10bd109ce09a86dd0bd23e740bb8e2683874094732906902ef090c09240fb81120a2c02584bd0e02031c89a8cfd00a2001414383d502ee03ec04b80ff2316) (ReplayFast.packedGroup 6 0x4f40a0880d0e621f6401f91e7244a054c0de404b8a9a18cc014804f21c6510c36b86d1101a0164407404980620d5431980ff031e31748c586d70da2203440981cd02da1f6444b91e7244a4bac09092230cc21fc43fa87ef0fca06b444a829b00fe16c40fe4041883216ac04f40138062013a004c62728a5001600280090062010400980710dbe0224063804b1a0e46344098897134214a43239183050e0acc14580510092204487d82230486021c05586850c1608fc9938365082603040e180951ea103061f38e29086e38aa055ce2f07ce3f2a043c6df230600c48c68813112e2684317881121f6088c11f88170f2253bc43287fb02fe133416e935105c20c42038c2b30516001402880c701120104004804b1a0e004c0248031050e322c7d48c8900e214a4317862d0c62021c25e86dd01021c048c187390c1a1634342887d0826103c4358937292629c2043cda51f52322c8c688170ef61e4440690b9216200c47d383e707a238947d080c3010a4d4c05594b301ae1274037885b1e1a1f4c1518cb1189a3d2a038c28b050e0acc0028051018e022402080090096341c00980491f5246344098897101a00c4ac693711f4e3e941aa83d107363e847cf85b30ac627ac24c81ef052901268c68813112e205c3c8880d21721f6440780310c6604ecac68049199652e41e88cc2809318cc4d086d125d61cc43ec91e70cc2048439481cd244a054c09d835500b2372c6318049029a0b7c3c9829f0931016639481cd0fb248940a991e70c6603fc0f9803106aa050402482df0b6a21e401f81bd0abe4d8a01fc03f010e1d62024c661065e048407f81f300620d543f887f50fde1f9445b81ad112a34049d980c10abe18342d8824d0c01004e063804b0012341c002918d1026225c40687d9008200c41b2835500a20a2c143801319aa3eac6688dcd01fe1ca4319922525d6073409b89a105aa1cc403281c1009201647b84049850e0a2c002804b00a200241b2804100263eac39483550062031c683918d101a33546688dcd01fe1f6491281cd026e204c44b863313424bac39880650382205c41c91e72092318c02487f72172310c1ea903480cb054c94688cf2a0223345d1803f0359012639492f7267e130c94c81a11192012433240138112031c02580091a0e00148c68813112e205c3c8880d0fb20104028828b050e04ec7e88dab002605fc0ed83e71f99004e8c68813112e205c3c8880d0fb204ec018814121c23f1c7e08013086e3f32009cc0301f21b840c0948d0c56124c59640098082031c028804b000a0a2c1438013001208d467e90231bb23ee4370817f030d002604483710082004c36e854d000a0224063805100960a2c1438009038204d42f48fb702223e72004c00500260a1c145804b00a2031c044804100ca05fc36e854d07aa00246d3802919223ec40828891111e1e3c43388970232132c46280f90282124c3158435090a01c2082c28707aa00140258051018e0104009854d05160224032817f0dba00247d785b30822104c25e9121047e3d3404ac26f280e1ec40f18ae92a0a14dc1cb89a880cb1b742a690211b823e7401481f30c6617a4462814102d6229c80e841307aa0e6ca03901709ba0b2460640138516004c032855b07ce407a032c0130ab6010403285490026012c002828702ce3ed483086df07aa414c04a810505aa01647bb416787ce004a04ac5b306b207cc31986512449019600980c70ab60f9c82f4013818e0a2c032801302ce0014063817b226a3982009c065002644d402081690dbe00140bd8549050e4c3471381f301fe18cc1e88e5b06b216cc04a86510aca158c8f38e0d1cb20a3c845401380ca05a40288005051608d409a901f1c920104143828b1f3a18cc00280ff03e601446e0854901120f4480c83590b66021493c8f27002622c43d78c630ac640741cd901682d3012c1458169226a408a0b4c04b226a267a032c08906e2010404480c700a2012c002828b050e33f409a81691b823e748119021203e392458c81f301fe18cc80e83d1073640645cd90170b6602142b180650f5d05a60028051026a012c0638cfd00820a1c0b78e2702d2398a0b7c00500a204d40208089018e012c143816f20ca084c8308fb903e603fc1e8905506b2021403288b118c6416c1cd9051008a4b3a0b8c7d9244905be002804101ca012c0638cfd00a21b7c1458287041a0f440048fae81cb090c2d980852242491461840418112031c028804b000a0a2c143823501ca0104812906720d239940bd8175022312f4371870107de067422484130822103c20283b708ee24845028a0113de183430792948083039402580c7046a33f40028287012e03fc028828b008207048c5404181ca0014025828b008239dc0ce9081045e05dc82340418516001402580c7050e025c0f980ff02de08d467e80e5231a205c40690b921620d54014811119b2413466d8e5707a240dc04293530eb252cc03280c10082010c022815502e61ea47988837054648146268f7282230a2c002804b018e0a1c04b81f301fe05bc11a8cfd01ca02248c6881702e2203484c90b1082610441e88a251cfa39b40888e2105460b6c70a417186aa00a48258e7b135a05ec83f8065010a0f4483a40e58096031c11a8cfd000a0a1c04b80ff05160f9c0728171209626b483f41718112)) (q (ReplayFast.packedGroup 6 0x13dc27a83e5296e531c677425382fa5312117c551249101562a88c49218a203c29390a6804f241c624400180aa2f5c01380011aa60fa41f083d3181233ec69194b7104e42e440d880d046a31446878d4f0ae21884a29405580024e2c6a94027880a00046a9919518120f4c312840f09f613d455484f716d215641f28413117625b40b080a713d1000600080271a460f3c1fe80550736103ca6081ffa6d62e1202ac001004e348c1fe85d109f613dc27a8b3b167a0ba420a8b43167e176454e4027804e33ec2a794b9105220448c68002804f13dc27a83e307be3024a5c8d4710562194264817d00050006687802717ae316c02a8c6d1a9e000410b8005197500060138bd704a642dc441805518da15ac6a785470002208c3b581ff0b22092c30580c280ab009c5eb8253216e203402a846b19f608bc62e8c088003009c5eb8253216e2034000803d08d60dbc67d4253806a13ec27c837d189600f46a783b321d508be0138bd709f613e4001822f101a42dc1be8c4b007a14c46a7422f80620dba013c4fb09f201141be881d1052009c1178c08804f13ec27c804506fa42dc406881d1052009c9a98d2306de0f3c67d422fa97208ba11ac4fb09f201141be422f87aa348a10ac0f502ae0854155422b9ef20904832421f81060214486421581e20acc1ae8413082e13b49fc8baf226a0ab423182891935083630793f322e618cc3cd88790ac2308a0f9c15f062e06620f6d41b04dd07a6210942083b701740ba41c98bb246f20e2c415082e03e413741c381324a72020cc7d0081070663e87e8837b31f40f641ad98fa0a4204ccc7d0131068663e8390813731f404d418f98fa134203bcc7d00ed062e63e8578821731f4085418998fa171a0c3cc7d2565061663e8bc6830331f42e540ef98fa03ba0bbcc7d191d05d663e8c2c80bb31f402e416f98fa2c12008cc7d002105b663e852e82d331f4280416798fa13f20a8cc7d086504f663e83b8827731f41b0413598fa09d2093cc7d0391044663e8c28820f0f1c3814105a54210bc25b40f39882033c52b8a5314aa041c088892903ba049c0f18105146a0c5c09a912310de21c450887e5113e11a45a592c50b8a1c443878a4b01e60424068868714520e5c08d829904e2010a09ac317097a12fc09a8c83149d04160938c41022224a40ee810714ae0414050813b2896304a09dca53188221b445692ed27d20c8409ac4bd097e494c5274127822224a45298a571882358c6818a10822331040ec944b020e29545298a57019e4bb4234851510e2227c13085c4820f28fc52a82dd1881041652a8a571882041451f82ff2649041652b8a53020a28848b78a10820b09846208a57020a358c0f18929083e31f40688c4103ba295c0828d630d6a294c97684690606461c8d18a4f097a0f1c0b087eb1a5a1c0c0e28011085e0d7c40584670afa02bca3f8e72820b13140e9929b21da539207cc32301f1037e06f8aa2820722d46cd40f989ca1c040f5875506a6105c3ab40df814e278206bc2fb024a2a4454440d5890e19b4950408983d2138201bc03701bd014636f815080870014146400b8206010c6ba800b22c2010c6ba8c5b1d0a3b442b280431aea01440018eb50d0e085c443404381aa3b4c2a780891bee0dac40890fb102e1dec40690b9216e010c0158c19183a03e476585b3010a4d4c9ab857f1fe60f0c2db80bf0bee035c39984c302aa1acc0c2879b0f3e20c442a876910fa227c4ed91a708ae4bd430c40f981aa3b4c2a780891bee0dac40890fb102e1dec40690b72162010c01583b701f23a141518e93189a20649838bcd049602f42fc92410e6643041288ec921de4d5457c40f9820a03e47688043000a3ad459483af142103e606a8ed30a9e03e41b5408981aa3b4ca91804301aa3b4c2a7880f214a022207cd26301f102264128ed100c600140018eb506ba022410d8ec907362842021c0d51da6153c02182a31d26087c0f88825000a3b440018eb50d0e086c083880f214a147c2c985d90a4e0dfa083c0d52a463b4a021ce85008604447688005020e085475a4111805602b2083ce850086018c1b2800500be0d741d78a528087010c06a8ed30a9e002c305836b101a42640028eb52b3208540a38ed11d9a1554135824b03fe0ebc0c4400b81f244d476380f51aea03c46fb815701aa3b4c2a780d300161efc11582a31d0a010c10a94168017106406980d51da6002c04194171d260854aac8e84820b085407cc0051d69035606a938b1ae9035606a83e91bed035606a8ed1226a3b1c2a58355004e018c2e88c19183a18941e98ecb010a441c4068817101e42dc84c90b90ede4294061800504963ad41ae842504363a141298e9303e248d41f887751d920114286852125ea4d1c1fa87590cbe049c07c40d58c46316c6ba855307c23b1c061824b01aa3ad4445835d1d0a0ebc10a89771d92000c2a887f881f3075439c880d216e4bd49aa928f08fa4b1408388a281ab31f406a862307ba062c49640c798fa094c173826706920d2c17283408187099c0ab826a80b301647c5823d1cf903069768d63014e0fdc12a884a8157167c373409f8d0e000a04ac6db22350226343821b268d021e1b8841e80ff0d6c08092ce80e30d54022918880b308fc1218e20809f0864397403f86aa18cc01480ff03e61ca48719443009e) (q (ReplayFast.packedGroup 6 0xb4c5c5835d07564b92169c2c301a600144da42c381a60b0c03c858d00da0b1c0028dba85871634069806d058e2e2c1d88dba855722cc20f42a9941244a20c7c411083201e41f1800500be189c30f862907c60f9c1ea841913ea061c00a801d003e02dc8f9818e854b1a944fa866f212906961538cac829f077439d806d08fe0b1ca2092b1029e1c4c0d481a525450a7e19a826a818b10740624151854a15ec108801f02a10a6e8499492841b0c7c19440018002083201fc001007d01be000806e80970004025406580020192024c00100910a660008c22852f00042d64295800242f2149c00125cd0a1e00092a484eb00043b4427380021ea212ac0010e29094e0008880846b15dc2ba422f80ba08420ffc9f510d1061e4fa818683cb12444da41bf92ba06fc95d8b2312b24a6c237886d034e499a082c145083204145ad896313be2c7455080a70e6e47fc05f817f88122cf2082c145083204142628aa712d22c8c053874323fe02fc2048b42820b136420c89e5024a24544e78adb100e1e14082803b01b9041620c8915017e00ce20489d880572d6c4b189df163a2a8439b8bc5034e452a013c3fb0e321c5c082401189a605840f28196800307fc013817f180a0044000802b17f210ec5ff8861079e2fda015c1ff004e2f6c00084f721b620f441481ff02fe009c6028011079e52e45fb402787c600461178033004e00ac13a827302fe000427b84f504a609540a08235217220e421383d50022438c6908d4310260f144328c81099205aca0342558066009c01588db0001094e0bf8001185e095461b4033800207fc5f8817f19ee08bc0194027845e07fc0bf8001004e2fc467b803399de21841ea8ce2804f0a4c1178027185e05fc1178d430062094c1ea8d18804f0a4c0bf8001050e00c412a8bd302fe0004018825504e6009c62d8d4a804f00cc000803104aa05fc01394bf1a7601cc686428782fe30dc0008551050d0a4e0008551045e07fc0bf8c0517fe0a1e26388651026445a139c28701e207fc1394287845e07fc143829284ab154412a428780560a1a149c0f117e108d611a910321c500460008551220e204c4328253098e34a468c8d051a6a0e6c008428781e209d6000855103fe05fc6028bff04ab199c2634253a1d252e2117c1ff02fe00041f383d1180a2fc45fb94b9217220348718bda83ff0004117854d04a600bca5d91072492204c43284c703fe344c1e88d2883ff094c000822f0a9a49240ff825507a2309a12ac02f0a9a441c4098865098e30ba0ffc001045e094c017854d220e204c43284c7101a42dc92481ff050e346413a8254850f07fc129836509aa0a5c28b8a3084ab34d412a8d3f050e05045e54287874a03d4a588d05050e317a13ac01107a2341411a8287179621fc62f4253845e0004129827505260f3c1ef8d190dba131c43388af052a10e468b82991a3a316c0a08bc285331a14291429584a609d41e78c26852709d4129822f00020a4c6898427107a218c26383df1a310a4e1e7827584a600041178ce30526094c671822f03fe05fc00084fb09f20a5467786dd098e2194447932118ee09d43b982e9078e10bc5b34275852e0f1c13a429789ee13d45a7429584a60f44671429399ce2e5c1e88cee84a7000411784fb26a620ac43284c7052633bc1db80a102fe13dc27a8bfd09da135426f8b8913f22da4204840b04a62aca149c4fb26a620ac43284c72156109c149843d087234a2149c3df09f64d4c4158865098e225c2a68d35185e03946658289000a325c659868925d50a1e27d84f90705094e2ec80a712f508be0bf822f19ee0f3c690808502fe08bc67b800109f613dc1df882b215621942138d2f186e094c21d8d42845f07fc0bf80010aa200bc1178d3b004e49246a58d210526343414394cd1a5d0a4e0bf80011892203485b8235236a2f4a143c4fb09ee15c41fe838b085e2cea008c46107fa0e345c2809d0a360042117c02f000215440bf822f235234ba117c17f298605fc00084f709ea533c4098865099205f461b41ff82fe000427c828703fe0e9c1d7839b0762337c67e8cf3177a305c0028ca283ff0a1c0bf81ff226a33da0ffc28709f613e40ff822f05260ea41d58d09179e01141be881d10524d4c1e78d1c852733cc1d98291800a0d72117c395073a33ca0ffc22f072a07fa117c001050e0a4434284fb09f213d41178cdf0902213485c9353079e33fa117c2910d0a13e427a822e852344d4675428785220a1c000802f02fe0a4ca5f8d0c85271544924802f06de203440990b710ca312c67f83d1098e3412148c287005e05fc14883af076234246a58bcf06de440c11a429186ca07fe27d84f709ea103c20281ff16d10a1e0008551249200bc0bf839d0736312414388131a96347443284c707a234fa143c0010aa24924017817f1892009c4098d3b1a2e219426383d11a6909d62178b84845f207c625417f87c208bc0bf8c20845f08bc0008551249205fc1f48bda84e703d45d3425589f213d43428481109e2fba117c17f07a6309a0bfc3e107a60fa400084f709ea08bc0bf402789f213d4013425389ee13d4a5a417f89f613dc27a8bf117ee0f948718bff101a204c3ec90b910ca0f141df83bd09922f8c03e85af02fe08ec5f682d505c648945f2422f845e338c1f290e31a32094c409422f845e) (ReplayFast.packedGroup 6 0x3f618681d3098a17640e4870f23f1039e33690d48153067c021409984de02a43a58325131226fca828ae90132097a054c26f0e960c9492387db033a2ba4106825e812b152c04a40a5890e562a04bc6270a79023e3a29593024d01c687787ed044d01be31181bc80cb44bc0b4404b857a284201fc01d002a039c074818d0275004e00983e1007e0194116800100ca0fac2a8803f005e004c9c5806f0c4a012c1e985d121c60c4c0ce88170ef6023c017835d04de11dc897918b001e02a40368991080a0b5a037cd93047a36ba032c01307c2012c01f83d327160004016806502fa02947f58f5f1b723ff480781f10b7a438c40690b9246a0fc4144855106aa00044208f9500e207f47fa8f1f0eea0482032c0130c4a0f841e9803f00de0004016828906460194137808f81a6087c054406f807e004c2ac8001005a18941f0804b07a64e2c92d947f0bde16bc0fb835d037a0a2400a801900ca023ca7a918b00de441c08080ff042220347a48f8f1f2243c485c84350926310a047c02d1b623fb47f88fe71eb23e342a48359010a07c431980ff223e49e414782111e2d01be000802d29ea462c00780fd01fe21046d18f0b1f2e457c0374065800200b43bb877b0f1a205c08c80ff012e533c7c6404b87ca004a01fc01307ca004c1f0844900260f841e980012416357471b8e411c76385c72390e3101a42e4a8f8e3d011e16f41e083f10786124c85b80310aa207c43128559007e496ca3f93fb28f60e4c09a8e391c86158c03894e925e500fe6ae8e371c8238ec70b8e4721c6203485c951f011e16f41e184931026225c40b8be90d9e00fc14487f71c4500fe71e90e31026219444b88170f22203485b8e410aa20c4c3ae84cd1c46195c29193890a4e047c23092f31c71004e009803f226a38da01fc0131c8a385c2da81f1063600fc0258d5d00ae0a249ee8e391c462f9c000404b965e4f740098e4506360be402580651c4500fe0098e170636390c62d8289000235749ee803f1c45004e9ee8013226a3542009c31b0512004a032c2890635004e0098b2f0aa20bba009c1711f3232dc6de831b05f22cbc319802f06aa22e407f801321c61ca4949880d02e61cc409b87d900ca48920b8c31b18b6015c144913519fa354400082ef1ec63e647fb81f10c66404437589eb101a08a40b842ef848231cc0248f4885db098406142e980da2944abc8a5685cb12f40be8a32858338d40a1800a84af112c36a41ad8ae206b20bcc55302f213ac35b859b1a6105e68ab81b3225e18744bb877882d317b40b481570e96179c5d986b682d3055c9c8409982d245fc04c817904ae3324656425389b225744e9422d9fae08f47ac41c1858236dc1b38bc0820f041c20f41ad87424dca0a5c59d0835009e267802682831d149c74121827e050480140fb819e1452064c0bf050d02b65bf950f17210156220807b0191013e1918266800f03c45cf4001800e00041ef8eb68003001c00083e51d85000600382e501f63b0401780a10a9e17441b28355000e12f460a805518a2203440b8811000642c484c877b21f6013c1518e91165e07c42da80830bba08b497d9307179a073c000404f80c6013a02ac0fb014217446b980f500aa2cbc15182ef00f1015600380ad1ae6015417c8007097a0ca4042802f0a9e0dbc2db880d102e42e43bd94b326a64d5c0aa83f50a5903ee3138c5b06ba01542a78355075e240c001855528be514c0fb81670aba030c1448017253a092c75188d91d2102b61e88eba80ab3ad4121802f06de204c408889721f60ba2027ce8300be0b9c2124007809e3b0c0038df5226a3adc017836f102243ec40988971d7e000c46280fb0c660bb2027d1350c4a013c760909f00320b641d78519037a06b4a2f869b10d21afc0e0404f8006001c6fa83d31d76021489a8eb71d7e4e2c6b98c51102e1dec8af880f214a203484c85d100aa013c7414055800e37d49c58d73226a3adc75f8c51102e1dec40690b90a960f4c75d802f06aa0a8c1ae8e9103e216f491a845107e23ad43ba82891d723a8c2b19238809f00bc056920d18d6013c2fc81210d0a29343cc814a800f0c7c1f48ebf07c63adc17d8d731d86001c1b78813112e203485b88251d820f5475d85b306220c3c22d860d0c1e153c60a835d00060e6cac6945500aa3ae4293865d0c5e4bcca9f825285f7209404682fc800f2094760800705f6349a18fc3e9063d0ca602b8eb8863f3b0c75f80030dba0f8c4128ec107aa3aec2d983111d6e153c88b8813112e26843198ea305121c0452b431187c63adc75f854f00061b74a39956f0b1a4732187c6dd00050bfe857935485fb3b0c177c3ab1d6e0ec475e82ef1bea3a0c0f78ec105f70e7c75c856307563adc2a5835507623af41ea8ebb0b66000c3429117101a204c43c88970c66148c75186df05123ad2177cec10a9631744098811112e43ec001868501f64bac176ceb505123a8a174c22300050b9e12580c283e7078c0f942e587ce37d2171c6b7158d0b8613a916885bf2b5c516424f8bca188c66340e1802a00740709206844f054c113824e85b716640b340ab8e660b6c45b80ab0d1e232c38892dc85b71ccc44e88c929a50b6662d835c85af2bc44cc42d3865a054c14342038ad6080a161c67d0c16034c161910d29ae16ac2b7856d030a1ada161c0d30586))))) (q (q (q (ReplayFast.packedGroup 6 0x482c01a8095213e420a04ac4291e8e41ec89a9069000600c404a80052029052e05786a900e104a68b387210e32105c68585e7047103562758988811306f456180d51576052c39d8089155e197c23d81d911e6067c54b81af097a13b426a9477024a2ad4437886b0d6605541f68795108e1f9445b88552776127c0948a8302122a3431f88a50526159c454412982aa1acc39d865f08f6076419782bf025253dc96092f9089a114c10c824d071d06f627581af8296035455d8089155e2a8c08f842125ad067e06a8abb05ba052e0cf8ac31582052c0d3d59106460b44275956702f207fa0cfcac1033e04940a58089155e035455d847b03b21cd41e584c510d621b43f6879d115a069c18286b518d218fc45294e52446289c3198655267620620d3c089155e11ec1e5886f0f2a1d440918a8d05a20c5408481e71506250c50d82bb00da4ae20cfd49d0297022455780d5157611ec54b92ad246d038627681f2811303844a180891582035455d81d926a221c43c18a1b058e0ac2070c0e102ae2a5a070c0d50112069c5604089954602242448182811319b424486a30cda12244218ac301aa2aec04487170ea22f7c54b8ab5097e223415986d881ab103c5514089824a022456180e1152e035454182b72aa22aec0cf8c65100e1ff42619421111a108455d8483196903560448ac3024a038454b8c65100e1ff409981af1582121c06a814a835f0224561812501c22a5c632880710e640041628abb0906009c86f88011569067e0138ab48297437c0f48ab481c3038424193aa81c30224561812515761cd40528ac12382400443787950fca22dc07082cb029503860448ac3157604940528ac1200221ac3f6886f116e1f943ca91c10e6a03840a5ca8325821984a7b94db143503860cf90f0814b19b43a882d12ae90226092814b0e8a022454b82d1014902263a2833b01122aec07080a5156a0acc2fe4089811209ba0a5c1af1576052c55141af958204940d78a8326a221ac43b88551012523c54b810901662a3455a81530d72130424e842128222a8a0d7c1af090a2a8a0d7c2bf08fe00140e041a785ba2aea0cfc27104f231a45464099813239420c9c55917b906460c886871bd204fc77e4191800604fc6f6416d82ae07ac3aa851d225e10541ae803508b22f4486c83150c3605b209cd1b506b9039e0f181610331038624380e680432ab401090b481af1c0c06140afa57a25540e0408d8582393a03dcd611ad6356c6aa8687252501d668f8e66807f063c01f80750bd613c4a56403f807e01d40578415000a54dc01c9135232a01ec23b83e70822118c04688c104fe2c8c5ad90e71429023607092c680f7001420c8411136900fe03a8191007210640c680af000a54dc3d882670a6a01ec0468987007e0ec4875408d84b201740b7407b832204e41ae4075800a00e420c924d016e01ec13187b1226a26c402f841100e901ee31380d7000a00e420c8b9f00f6067c65f89f5051202dc048924d0f6209ec29a8415042202340c9419f81ae0a2401c8419016e024403d924d000a189c3a384150f62099c13d85350c0a0844046818703271044878849106b9035e06b85eb07ce1c0206bc005051a106492687b10a6a00e405b809100f609ec108827901ae465431383e7082a1044046835d08ee041425d8d3903263f7c10d8dc883370284172414f8b1a053a0a8c71902a103a607490dc8307001416c409b8376026a013c483004d05de58a844882e7189c4454171847e19d20b4c60f053104ee3a285a0827303a40bb409b835e026a04cc3471c81012e20a8407009501c652a8071081e29ba043d21f239501c650e80990a0a01c45348a771336021c5398419126a02d6237929b034e560c436408780e229dc04c899b01fa2872038ca1d010e14140388b9914e602644cd81d3016a12f4384885323d62974532950d0a2a174443b8503101231bc5234135814e475c8dc9256816b021c0388a730132266c05a893523b64aec17c8a4705c6295205ac07114e602644cd80b510ee47a205ac80918de055c52340878132266c51d8a1d060202d45238087126a104c52a40b59476055c49a817300e229cc04c899b143a029c3a5850509d602d438486bf0ec2174437c40b58132266c50e830100e229cc8ed82ed1269021e2828071013233d444291df097a1c2423b8807100a1afc41a8087078e101409d84b2810f29cc069850514ba021c11a841e81671afc26b945880e3106449a80991336287405381d30a0a102452e80bf24ae1dfc3c1879d10e201c4535870927b20554287870b050e04e40c14071883224d404c899b143a029c2048a5d24ae1e0c402877d017e17ac3a386bf09b61bfc17c91df148e140c51d80710269026605980990c1602d4137413b885e11e205ac099148e287428281b714ee0c245db888481330264059c13b14e502660b48a77064a02640598766813305a453b832509e21d2c30581e303321d9c13584f1131202d492a809904b6082409386bd0bda453a0b4c1691446098449a81dd143a05c40508b7902e505c60b48a2304c224d40ee8a1d02e207242fb817394ba101452a417183c612f425f93eb14d505a650e85d922de231c51d88a302be0c5c4398169126a066c25e81d9224505a62fc954d2a2e028425e8b268277104452a413584c6288a090c13b0f81) (ReplayFast.packedGroup 6 0x3d40ab8b5f078e4d84217938682af03d40c28b5703ba1d0c844880710e64a6c06589e081eb4e0c0c240c593c207340f5816b16a2009c5a480c50246259406f815701b61e0442380f505a62bfa09bc9e1039a130c0aa873706163194020880712ca1e1405f8c4f210e04dc0e8425783ae1cdc367833b13ae422440389e110e64a6c2038b5684032a8c184873702ae47fa05bc625080e1de2040cb5713c246145af407394a20b1c5ac400d816e002c09f8dcb001a412a018c51707dd003605b800b226a4084871880d213215440188073208602049c5817d2092462cac686dd001a149c8c18429058e0afc1008f2c80e7002c0399039028610dc81e4073800a3f8413082571b9644d481090e31026225c4069099006a18c4020913d02861eb481e82bf08523cb495a8073205109862a8854d20420f6c8244257827e02de0028fe081030104729800b006200e466790e3101a205c40990b90f22225c8ca83d5209240cc2d9800f078252cc1f390430dba0204ac684970a4617dc31687390529003e007807d221202da12acfd104823d4a11ece9d1c02090477e42158d8e47cc92641f58c4a154c11e85a482d705ac0c2c04112c905ae04484c302aa05ac0e794a301be1e7c3c180db02af02fc094c407167d03d601384cf16920ce497193fd16b903c6020895881df102458b40d58142144a043d14709220702020c1570082021c8f280f5000a104c275818502520d72020c41302ae03bc07880f50082021c06a8a5881e3021c191841701ea0d7406a849101e2230433c8133055903c620b808701ea0d7406a8419120611dc19181f509d6402a077d135010e12f407a8157042a0d7406a8417177e124420c890308ee459c18e832305f203c422393ad08ca03bc12a81f5198a346a12ac08701ea0d7406a8323055a230210ac087097a44d407a804101aa11220abc00502ad076e343807082af021ca2e841701ea0d7423b80d50826055c140919523da03da0abd567010f104c20c8157010e105c5ab4157810e03c42098157082e08540ed42279432176453841db8816105c183941903b6472c2fb8b3c83b7105c58e408782ae104c11380f104ae021c07e84c52576106458f40878832021c12a89d4810f105ca0c84190826102c0ed85d9010d089e0788157044e098420989e4844f10641138b3684c303c40ab84172832095c1308419287a145443b880918de104c591426182ae095c0789135082e104c23b8b2309464aec9b5868a84af4b640788125253621dc4048c6502ae104c54941df91124a6c436879d098a473c1208ad8810f095c04381250612077c4ec4257828a077c5a14087898a0c2c04342558826273c54980fd1645089e20c80890826076c5af42158ca62a820edc309242613144f040f181e2055c07a800506ba11dc10a841703b6104c14080f683b703c40ab80f5000a0d7423b8215082e076c0098413223907866de8db1044e35720edc1e101e24abc89a9151275103de009911c81ab0014ac8874501ee095462b94fb13ea0354193831d04ae05d447d81da84af03c48f291350832095a12ad1e502ce1b040789591226a106412a82578dde0a045154255891e10641bc424d868e01da11ec56f0ada0614a3f420f81061d94626413da3ae20cc8cb40e398b6001403b80e30b5501de3a8800506a606c40d9823d041e098c1bc945328be010caa1825f00ee04f2107c751000a0d4c0d8824d2a8615cc215820e849b001489a935f047a46d485d805f04d508f60028239891e0b6211ac5f9071d08b6036804a84531afc90d42278d8a364a106c17d000106be0a9832d058e01b439881cf0cbe048c23e91f727464f044fd82e10f26161c2c5864b017602fc3f68293152a16e491140458f2a211c45b81af23ee0114106421f8cc20afc3484219816a542a106c737065652649dd8c950cbe15248bc85630c96220c85290b710f21ac443a85fb04a9082653c8aa1127a2a9c05e81d9233a304a0fec607018507c60e681d9181507a60f4944f0c3a19ac0c2817904dd07a63a295930d49057609d940f03d204ec137834d059e09ac47184af09e2107c1f483d30bce057429541e989de13a409dc62509de1c04313828b027507260a28105005636740df888d139d01660e480591cad079e5478ac511122af20e4c0592595069e1ea84028097012c53681c91266069c53a81e7016a02220f3c1e7000a07a20f6c4bf107507a60e4893303da012c53681a714ea294c0f4807108fe0704242858f14c507b60e48999064207b404481e900e2069c53a804b14da24cc23f82bf145e042451c8303001604fc15441ed933202849fc41e9834e02240e48933009629b453a80b5133207a45bb841e83d3101452940b5898a02d20d3c1c904de069c52984eb009629b403881c912662fec52283230d6e1c02025c1c9009607b4529404b89c6266402581e7839209ba025c16b039203e4207804a8393104c52941af83ae24ac99a419f829e295a04ac095241603d41358bc10a7244d462d8005006a10a402b8bd10f8200f4029819f1e8a419c839856b0daa41cc225847307021c6485b9495101a26cc62e8e7a833f092c35481af033e01c43468f3f20ba41bc55887b7102a2fba0d7cf25035e3fe20dece4704863f920d7cff10a72000c8a0880d216e095c3ad419f842e3cfc0a18002812b)) (q (ReplayFast.packedGroup 6 0x81602088dc8403010449141ff8082242a0f6c041128d075e020894083ab01044a241d18082254a0e4c04112ad06d602089248357010448741a3808225420cdc04112e1063e020893e831301044b54185808225ba0c1c04112d905fe020897c82ef01044b44173808224a20b5c0411279055e020895e829b01044b14147808225ca09dc04112e904de020897a8257010449841298082259a080c041126d03e6020898481eb010448e40ef80822442076c041123d03ae020891a81cf01044a640df80822602069c0411305032e02089188167010448b40b180822482054c04112fd02660208978810f01044974081858e2dd2039c00d0436011a026c189080e0f32023c047226a3702023c00500c2357c026800b033637246d78047001a152c6e7868707ca373462e8813112e1eb46e2843706b901360308d5f00e636541208dcd07a6370c0408dc5001601846af8047001a4504080880d009a0f946e4408180c2357c0398d95048237341e98dc31b5e020440688132172225c621849300160d940308047001a373c34389c12336460c6d2862b0d9e044c9c493f907ca372464381770d1502060308d5f005e011c211800c80e736bc02382a31b122a64023800d0aca01846af802f23861a1c6e7406180e6011c00680051b5e002c1f383e31b9237046e7868700c101ce8ca8dcc80c31b748c140478082189c0c1851900ee09ba01dc55502e500ce20a80470566018402089b508ee00cc51f8959163a02640db806d16461cd46a080ee8067011c15995370c1601040398033127a049455088f111de08640848a8a806701cc0208047056626d423b808113be245401d87351a8200ca040c073008202044b181df0212253a040c07300f202d4893877d0212098c3f68afd25a22b2a03cc0411252264452880b5142101ce023804100f2295c1fb8a1113220acc3128109064628d43808627060201cc1f380ec80f3042402382c700f22c0c0408b0080f3011c1638079154e020455240798082011c1638753056601cc5b0866f016501ce3a982b30c4a0c8ca428263049e2d4c567807313c6212c1024047808e01840208079147e256458e81d500da021c590813b16461cd42048b171a8211dc16689b480f3011c3a99562808f011c04c8041015224f403c812481530b3c0c780130cde1d4c05440798132011c167866f031e1d4c020807929da004c054c2630c3e0eec05889c305d6068a03cc099008e0b3c02089b508ee01e4337818f1aba098c31380a729f60822023c04700820264528896300da277c03c8aa1014e0b2c01f8d5c808f011c4f18041122a077401d8087836a4d42023c0990ea6189405480410196259c1658109010e253c22581df060225a4023938f12c102a604c8041015211dc16589b48153032c05381d301321d4c31280a900da01c49a888710f0648b41318a20815302d405381d3055203645b0878310e202a428740cb808224f485a8aa529da1cec0d540a9a71e4bfa04cc04100c2094c4ac8a3f00da026484380ee813301844e78b1d0f0621c494d935116462c84040c62718ad0186020833b0102026415980cb12261054528896300da02a43c18805068a0b3403040cb81320acc040833b00821054528896300da102459e80bf25be54cc030813b16b50266040833b013219f439e91ed082a0104528896303ae1e1c0369497100606a43ca814d08ee26d2054d08702fd026604080a901321d3405940a9882a2d6204cc33b0cde47b433c8415010d0206054923708ee020404c86272ad902660549237111a12f40408505067618948a38409013102a6040833b056647b4313866f29f5020602087430102141419d80a923da223491b84bf08ee451c20492771676258417492de81531d3433780a9056602ce31386a4815348dc23b866f059a4dda040c08112d1026623b867919ae311409590f9050a1c02040ca5708122d0c05f9496808b106420a81c8804f001455180810152278406280b3008a2d5c0138b510132268c4b280df0e021c940bc8aff03fe0c041b68b5c8133026455180a913c22d7c186804516ae1cd40138b5123b2037c0c24099818a01145ab936f08f602945a4408185f2009c5a880a913c20554062804516ae0264050836d16ba0c8c0529387010102668da804112ca0be40138b51015227840aa804528f203140598b5701be18d404c81471ac902a606280a901d62d7a054c041154601145ab802716a203140f180b312ca5274190928b26de2bfc0f6830310d61fb405440c5808209ba059c041008a2d5c4b281dd004e2d442758b5f097a4b6c276886d13c21e740aa94a3011101160c2804516ba02cc58f81d723da4cd44038785045a421c09440b381661d5400294948167009c5a889e102d603e45af404589be123462c802716a2256c58f81c516be04dc12b8b3e804f02cc0c28407167e02fc01380cb16be011458f89d70189032e0e280b2818b1cdc06f91fe808b03140594027830a02cc0138b49099e12bc0b08c5916be032c17c950316ba1cc40ea88ff12022c7c8f694510f2e200c404806d0089032e2578b5f18c2039c0508201163d02ce0c280d3083e13540598b5f030a2d5c47f8901019647ac4f0821915fd02ce07a80b3163d03d607a815716be0c24044415781ea0be45ab84d70d7e21a416e8b5c81eb2d5c4429213097a) (q (ReplayFast.packedGroup 6 0x44d40158163082a00fc002912513ea017c337808b018e2b54009402b808a0be40154045813e189c06e82a3236a011423b80cd082a00fc00280f7028a01ca015c045082a013c23b8d1b212e041401540dda36a00144c340458c4e1aa4159862509560112066c0050c4e10540668269009e1aa205dc60504cd022ea9b808b218e0eec84e408b86ba11dc00782f700da09ea042cf890482420a041c0bb01b901268f680128043003c89a8021236a0ec45924021801e44d4024821d236a1014208840f076200740e083b31fda00d45e080c50a6e022c7f883a30d0a01040108aad03aa2af455587190e424dac05f940102b6467a020ce3700823fba024ce37043a46d4208801d1fde2f0406280890a6e01066a8824304760c547eb400f801e36c49e7800f1b62020c6df80491b66000401685d1001e36c42a680e5008e02146da843b1b724e9c0be85e9008102160248db30b6600040078db101e236e421e8085038103c6850849a810b108423b8cb481070f8c6ae4049801e0f3c6d8400f801e36f402484df003501266dc8dbf001e36f402483e91aba0f4c6d980850aa20b04009820d0b6d01266df8db9001e36f400d85050d9e01246ae94cf1026219462a80008093003c1f48dbc801f0d94007804906ca03c2024c2a30105003e6df80011b622ed4007804701e235740418225009201061448da2801f00046d88041001e3572078c0f1001f209400740f1807200046d88dbf21c6203440988110fb2225c87d80f1008e063401f81f7018a14d41a48289045e165c6d140f1844608fc1518d92801f361c6dd856500be07bc6d8854f06aa00e43d880c507aa0004693835d0a7236cc6df85b306de203440b90b910f21e443198631001e368c6da94b307820a24089849307e244bc21b89dd0411020e6df80f11b2636c46ae894901060904017854f0ba2317487a81e124ea20344088153216205c462680bd0a5903c66ae8d930b6a09046d890e30572203430590b105ce313206ac13d076e0354a1c40a3898a465c43688ad0f3a21ac3f688770e6a0cb4a838c6902a6539435a8ad901461ba4319811d04e609d405d820e80cb08241e78702809f123c0aa8065009e027a032c1510c0a0b6c62b809f063a0c8c0ae847700360be40a08065163a0b7c19e88070f0a18e468d9127029901964428d1b163603c4053806482ab123c04f832308ee0be484b4151813e0c8c062409f813e559c002862503d10486312819281af1c9c0a8409f803a3382047c62528fd0146629801a8093153402440418486014200ec40f0037189400e82090082006c38f83e107ca53fa00ec01d0e3d01d60e981cf03ad00ae0df802a803b121400dc01b003a1894002938b172a016e061835d0736016a00dc01d0c4a496c9c5801b000a01d41ae9135218600641f289dc80eb086400e86250ab217bc2e180d680df0a6c9534025843a0434090401d804a101438f806f0de2009400e84910802023a00ec0250c4a07f403786f10dea17b42f384eb0c4a0a640d0801d01860314599805a80df009403a806f0e3d01d60d985ed0bce00142758625250634c44df85710b360a62037c491080a0092032c155098218d2012c625000a0194062401b8c4a001406180c500360094032c32302f20192012c3c7080a0974284401b8c4a51fc06280c309aa00142e8801b062a0c84037840506e24e2c5ca855921860a243d8871d06ba4fec01281f50a7601d404f8089024a079c2c682c71989027e31280c500360c54190806f0186101426a837127162e5414485590f621c748618025000a0d740fa947f27f614ec03a847705f21744009807b058e079413c824703e22a7a03dc07b057a380203dc21b00f501d6002835d08ee18942e8804b173201c492c828b0552004c0538c07013e01d41b486bb057a162494741e585820fa431280050ba2004c163827903e22a7c053828e80df1894061806f0582016a037c625020e030a00dc62500362e549bf401b8c4a51fc002806f018a513c00d81e480df001419b8625000a01bc36c828c8037135400286a90c82006c6494247839a18942e88247157a09e45c88b8d02fe1ccc4678b79161a49f45b74247839a18942e880cf0a224594436879d0f960b14123808923c62b12123c6250ba2029c8ed91cf048e2cd45888225062a4dfa162c62501be03e407e81d4858318945ca40418082030a0abc5f702ad0af67308e2f1c86270473d409f813e380210cc625041106ce3128005036603448ab8218856f5284a4942b197ea12e464241f58c4a123c0fa828c80f301e452b429385262a92020c60701a20102156c347008d027e04f800084e70cc405e8272816f295c0368176806f10bcac280370889010602080b6801f01040074215808208520f8c04103e107a602081e882bb01040ae4055808201520bcc04102f10aae02082aa820f0104083429f80820a7a154c04105ad0a660208778837f01040df402b808200aa0f2c04103c90a5602093808183010406042938082212a147c04113a10a3602086b68517010425242878082283a142c04108810a0602083f684d30104134427b80820d8a13cc041229109c6020924c84df01045e8426d808230aa135c04129910986020940684af0104a76425380824f320c6c0410319093e0208c32845b01042854219808209b2104c041083d) (ReplayFast.packedGroup 6 0x1214036809880b71c0413f809d00e6008e16386ec800f00fc12c804501221ec429c853500720f9c02d8093031a001c8c88043004605ba02dc04507ce00d4002835d08ee00fc12c825b01221ec429c85370a8a14d48ca8825226a0a8c0508cad2a0608bc08d8133054e09ac320837300b6010c06882f906960c8c09386cd02ca108405680a500ca009c12487cd0f96211c44d8b4b0e2217dc22e8b38815b0d7423b840f010200f4056809900da036e0388a71023e299a056c001005202b4025815d0bb240447fb8fef251e4502056c06d03e202b40c18185023e0622056c0ad01b6050c07b40db823e237c08240ad81be09940bf40818102027405681f1058e037c0bf8265030902b605680db016a2d8c5b7950f0259036e16389ec815b02b406d81d92a1203ea06dc2c713fd02b60e680b516f2039408e80f1035e037204ec04b00e217640c8408180ba073404c80810096297ca938a70810302340404099815203e408f8098811b02fc06d878310e203ec05680ba80bb4f5c4ce401187aa02340228323011a01141a4834b07a2004401f825904b644d41908315021601740df818b0231017601a9135008a00fc12d825907a202340a0834b06920d741908315021610142238119090a027402e410b840e04e4223408d800a011407183d107a600fc12c9135006a1eac1ae8013033a02341a882950e96010c02c810b02224dfc178810913ba1bca046c04506a6072c1e8819d006a1eac009801107a605240aa8073021a35f43808059011a4f5a0aac035033a0d7423b801300e2012c380805900f204d43438405150a2bbc67c950c829300d41ae8495226a1eac1e983d1033a004c008809f029204345758078821b01cc10d810c82930f4c01a848f037e1a2c0528de4822304d43768687021b33e40ac404d84fa010a00bc22b0579004602283d50022001489781f70032005c00a8755007e096412d9135080e01341e484a9022101360f5875511ae013408681a502e9004629b804503d6052400884e7032e101ca7c41498a6a01143aa81eb038a00fc12c825b226a001489783150272137c22341438bb207ea09cc6fb030232b4153822e826b003403981da8233084457d8174822f0164343800d19f20642048c7b1007214d418a810901c209c4130826b000e084417a80910e46045612f803e81ff03a44c840d18c0e03440d340e98096292c52b82a102e5039e002804881ab26e4500863d018d02be0448ac5143e053c55f40a382c2540a04ac6030089023636f91f480d701ac08a917081070cc4a498d2b10de21ac0b488b72135019e03387e680d7465c436879d03ba028c08b917280cf1984197919710da22b443788b70fca1e54435873f08fe0afc5f094f727ca087c9d9863301fe01ac2c484250f6e1ed43c788970fba046432b827702d2541a02bc0670105014e05f873f01a9012601a835c807b00840074037826200fa01ac021236900be2fc9572804b0aec0734021800a0ec40108c5b008a05b400e8095006a07dc29c80af2aca214401280e917560ac412186df01122afc50f814f03d9008689a83b107460ec40028c5b0d5200fc022801d012a05b489a803503ee14e402b8063049610a43e0803d01d20084017840510a2009404686df158a2dd407c8a071722012409a85bb076e507a012c0350f82014c1379135069200dc012402f803a018c202885100661b740178089016f031405380de805f176452081d480431aa403880b7027200848088c8d1fee00bca9790c5101a18cc85b8f990702112c5954139857604e410b9071105a080c998952e82733cf40a18e8a816f391473c82171c25029603285d9004d019605282b314ae04e41638b6100ca12345ad40a5808a02940328b5b05a2101c0aa40a5816e46d40074065816e05dc01381dd00ca11dc9dc88710f06036415b81a910de1e540a481c7033e52744f28aa702fa06ca032c0270e7e05dc05282b70352483c0bb80bd15a20acc0ee8027277221bc42381a9033e071c3a885052b162d34353865b08be11741ba842100ca1112052c1c7033e0294ad441c7800a071c23b8138838f2c8c8738a5683830fbc0dfc3c7027900de01b86d4833f05dc013819f16c106ce0bb80a7004e02dc2dd415582aa2d820d0c5f7046900ae0158a9e80b700ac02d406580560192013c02b004d038e01580e2809700ac025409580560252044c02b011103ee01580fa832700ac15541078056041a0bcc02b053d05c601582a881e700ac07941638056177a060c02b018105760158b9882b700ac6b1415580560a1a067c02b019d05460158376829b00ac0e341458056093a0a0c02b045904f60158208827700ac0e8413780562722096c02b16d904760158b7a822700ac4fe4105805604ea07bc02b026d03d601580f481bf00ac06f40d38056034a078c02b16150396015890481bb00ac5c640cd805627ca063c02b140903160158a02818700ac5c040bb80562e3a045c02b16e5017e0158b12809300ac5c940458056031201fc02b018500ce5628ba901f100ae208913500563264022402b800a46d402f80330056098c674402b800a0d7423b803300be04b40158415007e0ad407b4045800a00cc02f8ce904c60a8c015803f009100ae01582d10c4e00ac13191b50e9a44d4152805e805700ac022803f27f10116313874d0176)))) (q (q (ReplayFast.packedGroup 6 0x22008c24d0471003603691c724b9002e05781ec8013054c39984c500d50006022848f002e000400c801501220ec40718009001604244c5400b80222b1c08489af061a002a004c01d00e500061d38013002e0244247801900222b1c00f84850a0a0ec400280010046038c67e80910022038c0078029000600fc1258231046600240209107101a204c84c8897004a00342128f14804b000c36f8243264e0e2406d40238022008a00fc011000a0c6a00cc315002f005c0098485002a123c0128019003e02d40ef813a803f031407a80cd02460bcc0254019804a004c00a81d9091e141424284770bb2543400c8d03080a279c4f6950f02e10066009801503b211dc01285d92a1a123c0678485004e006407e80ef01da032c0d586b5003d009e0d188a501650096009848f019e00540ec848508ee009c01280f9080a066c46f8100804b004c2478477002a12140678027004a029c03780bf080a2dd40a78a5e804f031c06980c300be0cb40a984052276022a012c505002a11dc0588a07004a077400c899d11be27ba012c0d50161007e32f85f906620a5a009c48b003e004c24780dc802700940e683b10056009c2ec8005075e004a013c01f004a122c00183b1004e00cc0538031012200140718388806705fc04f80a8806301b40238301161a013c5874027803e0094245803f090a00c418a8019004d00c6247817e804f029c1918b7f161e2dc409180268057007c012848b007e1214038812b14c209b401580a714e2027c0918319003228dc52d8027865a054c064401f804a122c2428015076211dc0f8801f004e00c400b8a70806307c4008803110a202a2018c2c70b1a1ce4036950f007a4efc1658ae6804f004442880ba803f0c3401380f7009601b4163801e804f1cc418685d900561634163801f015601b4034864d0c9608140138146805704ac0538b79080a296a013c37b0c2217dc2f985f515290096245801501d6044c24289f1132e01b4a8789ff004a0b4401e40258ea200544cb800305660aec4de952b2a8606c41448352803f0ab401e401d8022000c6ab8642802b0c8400a81e3003a007c0ca4023837a405200fc005292a1c64190800303720abc04d8042803b007400294950e36000c08a401d864200540f181bb0329005600a803e8033001c001813122a22cc2005c00b006a04fc02340158072000c00a80550e460f541f38215000e0a1407383e303ee14e44ee4015800a00e400180450642078c0fb94950a6e1c6c21f83e703310026003803d049600440018fef1e4640442a59201220d001e00380190149001e022801d0566001c1918014800f002433e94e7000d00760228019002a002433e94e7004e00441a38321202203040ad858d01d2101c0794015801219f4a7380148033011400bc01110a1005600280112ace001a004c035001201143018005038a0294a73801300e1002600a804500120c8c04f4009808a000c00280070012038c2b8831502f204f200ad4e7002a0014003401589d62d6400a804502520774013873f232e48ec56791350e9600440018503027a04c419181030b9a1bfa00ac1b7226a12f400892ff045209ac0e04007806a029400980a5006a009c0018045007e0d7423b8173000e294403c949303ba21b4438950d0f96227c5258615026203cc112936705f20912003c0070089004e0088003285a184a008c5d10036071400e8011004e01143aa805108ee004c09084070cb60b1c161815728c9004e00280450036071400e80078eaa525420380068023006c04a801b000a00440228321225d004600e801b038a023c2d4800500064e2c038919505260e22003c28101fd000e001800705460114008800500a244bc190848b002600540038011000a0a8c00181c5226a0114897801300a20a2424584070642180c0b1803500f603fa00ac0450c060a0416382928023000c0228011000a44ba008d1350022000c003814100620122001c0070022006c1518015008a0d1c1918321006a44d41448049007e004c00c80030046006c0388017003e086c0128d6a802f006c00b821b004a356c6b0955d1aa9009600d8279016e00cc07e85d90425005e11e8017057a27048c180b70bb23f42001c28900061a1c11e8017057a270412a4003806a000c012802b027e35aa015c2410321009609f8da0803f021473d4019806a005402283470075005600c853f0a7207dc00a804d0421006600d800700220a8c89a83ef097a01140718035000a0d7418d8477004a0064015801f0c824fe402e801b008a038c01a805900e6043418189c7026e03bc2dd85d907ad01660258253132e26342ec8ba4803f00d400f830d00b1007e01a801f06020166023813f0015007e00d804501c600d451e810d003d00ae00d8bfc803f2c3c02f81c9014e16ea00cc02500320a0c02140198032007c5c181f6804b0a8c003801b006a00141ae8477063601140718011226a0fbc01f81090c7604bc845820b0326016408b86d9026a01c401289af25560c3436f81dd0055008e0a28487091e1422003c3e7007e096c022800706a202441a4804301ae049c0f1826b00fa20941388005030e07ac0e5803506ba11dc3d88537232a0a8c05080110e0219140b284210f4e4eb4068805b00460184006874105921214040809901b63f6c7ec808d05fd008e5798023007a) (ReplayFast.packedGroup 4 0x296c1c283348057009c00a8a19003a00040258023044e00a44cb80170e66006c02284bd03e628dc654832d060600ac0388013080a296c2fb92c5052e226c34089f68057009c00a8045005252744cb40158096005c3998029004e094c00e8045005e00ac09283710bb210140b8899308f651bc8878343132a004403180148057012c00b802b004e006c00e804500465274038847f26a221bc43888b7113e00cc00180010bb246840188f3d0e220684370906d0d220e7c4244033897a028c50b403188fe004a017c017005612fc25e8029008a07fc05180868057005c014802704a60114025802b03fe08042ec949d00e211fc5d280e1036900ae00b8029004e006c00e804b005604942768053046d00ae025919710e2227c00085d927961604002814a802f008c00b4029804600a400bc017143d00a60138029004e007402280230096005c50c8c1f11ca239c004802b141a00bc038831505a201dc36c402f8096019c0848a0a80574a6c438889f0f0621ac87784c50e6617e401795872a3602f489592e904a2151c2b2934f0f861ecc8528c6b0b260afc330847f010500a6025812b01fa0802013c40f0039009611c86d88047071400fc01b10a2011200ec007142100662078006802f001c01a8001052100561ba83b480270c8481f4009860a)) (q (ReplayFast.packedGroup 3 0xb405c88f511ee043c0508109151e0024092807f06421bdc14e40238006095c55282c7001d007600e802502d5007601a801b008a11dca4e812500ea0114044949310e21e0c4378795293a0494001806d001a003c06c817b057601cc18a864111d623b4543800914f5006e022803503ae2864036800f05760b1c54086411579005e02280890b025274092807528810056083803e8027053411c81508007009c00a80450052265ca4e802b002a009c0228029132e078c0018a3702be0c5c04881948007009c00a8a19007e007400080030096008c1138029132e005c399801b008a0b5418193e90026232c532889f258a) (q (ReplayFast.packedGroup 2 0x4403b949d009e025c12b8349062a0494005873f002e29f42f8886f02ce1ef4366822103f204f400a8037035a070a005c04500222a82004c049003e006c23b801d001208040b5808903aa076446f8405031d002601a800b008a07740448477292621c43c1800300ae21bc3ca806d001a49740a7800f01b2) (ReplayFast.packedGroup 1 0xa000400c8001081e01149d580450c06482c01140018006001c000802106b9000e00482d9001214640228009000611dc00985810112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32115 : (runProg 6 (evenMask 217) (s32115,get4 s32115 0) p32115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h36 h74 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7673,(R u1 Z3 1)⟩,⟨Z941,Z5189,Z941,Z941⟩,⟨(R u104 Z2013 104),Z6088,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2829,(R Z6898 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z199 1),Z3774,(R Z7851 u122 122),(R u1 Z199 1)⟩,⟨(R u90 Z1268 90),(R Z5348 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6343,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3074,(R Z7055 u74 74),Z3074,Z3074⟩⟩,⟨⟨(R u1 Z415 1),(R Z4579 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1508,(R Z5670 u36 36),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6580,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u122 122),(R (R Z7172 u74 74) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z691,Z4901,Z691,Z691⟩,⟨(R Z1789 u36 36),Z5861,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,(R Z6746 u74 74),Z2647,Z2647⟩,⟨Z3394,(R Z7467 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7694,(R u65 Z28 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z5212 u36 36) u84 84),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2083,(R Z6131 u74 74),Z2083,Z2083⟩,⟨(R u104 Z2897 104),(R Z6945 u122 122),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1376,(R (R Z5378 u36 36) u86 86),Z1376,Z1376⟩,⟨Z2321,(R Z6448 u122 122),Z2321,Z2321⟩,⟨Z3117,(R (R Z7081 u74 74) u122 122),Z3117,Z3117⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4767,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u90 Z1538 90),(R Z5715 u36 36),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2510 49),Z6623,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z7340,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5075 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1852,Z5934,Z1852,Z1852⟩,⟨Z2690,(R Z6792 u122 122),Z2690,Z2690⟩,⟨Z3456,Z7580,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,(R Z7726 u122 122),(R u1 Z90 1)⟩,⟨Z1086,(R Z5260 u84 84),Z1086,Z1086⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z6168 u74 74) u122 122),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u113 Z2953 113),Z6978,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u12 Z1411 12),(R Z5415 u86 86),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2352,Z6500,Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R Z7115 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4795 u86 86),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1629,(R Z5766 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6692,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7394 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),Z5126,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),Z5996,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2731 113),Z6829,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,Z7621,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,Z7764,(R u65 Z130 65)⟩,⟨(R u88 Z1216 88),(R Z5299 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2217,Z6280,Z2217,Z2217⟩,⟨(R u63 Z3025 63),Z6998,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4127 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1473,(R Z5614 u36 36),Z1473,Z1473⟩,⟨(R u106 Z2386 106),Z6536,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3196,(R Z7135 u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R Z4863 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5788 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),Z6721,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3323,Z7431,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z786 79),(R Z5154 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6040,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2778 u38 38),Z6876,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3561,Z7640,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R Z7681 u122 122),(R u1 Z7 1)⟩,⟨Z962,(R (R Z5193 u84 84) u86 86),Z962,Z962⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6099 u122 122),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2855,Z6920,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z207 1),Z3800,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5352 u86 86),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2276,Z6405,Z2276,Z2276⟩,⟨Z3087,(R Z7063 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),Z4732,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1515,Z5699,Z1515,Z1515⟩,⟨Z2467,Z6591,Z2467,Z2467⟩,⟨(R u63 Z3234 63),Z7305,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z696,(R Z5058 u84 84),Z696,Z696⟩,⟨Z1800,Z5865,Z1800,Z1800⟩,⟨Z2658,Z6768,Z2658,Z2658⟩,⟨Z3412,(R Z7487 u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,Z7702,(R u1 Z37 1)⟩,⟨Z1032,(R (R Z5237 u36 36) u84 84),Z1032,Z1032⟩,⟨(R Z2105 u42 42),(R Z6140 u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6965,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z269 u38 38),Z3843,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1388,(R Z5393 u86 86),Z1388,Z1388⟩,⟨Z2329,Z6464,Z2329,Z2329⟩,⟨(R Z3121 u122 122),(R Z7099 u74 74),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4774 u36 36) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1550 u86 86),Z5739,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2518 49),Z6659,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),Z7348,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5082 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1856 104),Z5956,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2697 u84 84),Z6813,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3463,Z7585,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,Z7730,(R u1 Z101 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5267 u84 84),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6244,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R Z2961 u122 122),Z6982,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1416 u26 26),(R Z5465 u36 36),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6516,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),(R Z7119 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u12 Z587 12),Z4807,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u88 Z1646 88),(R Z5776 u36 36),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2543 49),(R Z6700 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),Z7411,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5135,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),Z6012,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2739 113),Z6835,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3525,(R Z7626 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3756,(R Z7768 u122 122),(R u12 Z149 12)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5304 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2230,Z6288,Z2230,Z2230⟩,⟨(R u127 Z3045 127),(R Z7008 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4213 u36 36) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1490,Z5641,Z1490,Z1490⟩,⟨Z2390,Z6548,Z2390,Z2390⟩,⟨Z3200,(R Z7148 u74 74),Z3200,Z3200⟩⟩,⟨⟨Z669,(R Z4867 u36 36),Z669,Z669⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5828,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2609 49),Z6729,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3327,Z7436,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z793 79),Z5168,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6053,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2790,Z6881,Z2790,Z2790⟩,⟨Z3579,Z7647,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7685,(R u1 Z15 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6112 u74 74),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2880 u40 40),Z6929,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R Z5362 u86 86),Z1343,Z1343⟩,⟨(R Z2293 u76 76),Z6416,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3094,(R Z7070 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),Z4756,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1523 u26 26),Z5705,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨Z2477,(R Z6600 u122 122),Z2477,Z2477⟩,⟨(R u63 Z3241 63),Z7327,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z711,(R (R Z5063 u36 36) u84 84),Z711,Z711⟩,⟨Z1815,Z5871,Z1815,Z1815⟩,⟨(R Z2670 u36 36),(R Z6778 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3420,Z7572,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7708,(R u1 Z44 1)⟩,⟨Z1063,(R Z5245 u84 84),Z1063,Z1063⟩,⟨(R u106 Z2113 106),(R Z6156 u74 74),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2920 49),Z6969,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z284,Z3849,Z284,Z284⟩,⟨Z1393,(R Z5406 u86 86),Z1393,Z1393⟩,⟨Z2341,Z6476,Z2341,Z2341⟩,⟨(R u63 Z3126 63),(R Z7105 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4780 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5748,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2522 49),Z6668,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3265 63),(R Z7352 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5086 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1862 104),Z5972,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2701 49),Z6819,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3498,Z7591,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,Z7739,(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R (R Z5273 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2198,Z6252,Z2198,Z2198⟩,⟨(R Z2987 u26 26),Z6988,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1433 90),(R Z5472 u36 36),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2377,Z6525,Z2377,Z2377⟩,⟨Z3182,(R Z7125 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z618,Z4841,Z618,Z618⟩,⟨(R u88 Z1652 88),(R Z5780 u36 36),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2549 49),(R Z6708 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),Z7419,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),Z5142,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6020,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2753,Z6840,Z2753,Z2753⟩,⟨Z3539,Z7630,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3761,Z7794,(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R Z5309 u84 84),Z1235,Z1235⟩,⟨Z2238,Z6300,Z2238,Z2238⟩,⟨(R u127 Z3056 127),Z7028,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4275 u36 36) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1495,Z5650,Z1495,Z1495⟩,⟨(R u102 Z2394 102),Z6556,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3212,(R Z7163 u74 74),Z3212,Z3212⟩⟩,⟨⟨Z678,Z4882,Z678,Z678⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5834,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2623 113),(R Z6735 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,Z7442,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5179,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z6063,Z1977,Z1977⟩,⟨Z2806,(R Z6886 u74 74),Z2806,Z2806⟩,⟨Z3593,(R Z7651 u122 122),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7689,(R u65 Z21 65)⟩,⟨Z980,(R (R Z5204 u84 84) u86 86),Z980,Z980⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6125 u74 74),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6936,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R Z5371 u86 86),Z1364,Z1364⟩,⟨Z2304,Z6436,Z2304,Z2304⟩,⟨Z3107,(R Z7077 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4762,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1530,(R Z5711 u36 36),Z1530,Z1530⟩,⟨(R u104 Z2497 104),Z6615,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3249 127),Z7334,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z720 u74 74),(R Z5070 u84 84),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1848,Z5906,Z1848,Z1848⟩,⟨Z2678,Z6785,Z2678,Z2678⟩,⟨Z3439,Z7576,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3697,Z7720,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5255 u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u106 Z2164 106),(R Z6164 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u49 Z2929 49),Z6973,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3861,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1401,(R Z5411 u86 86),Z1401,Z1401⟩,⟨Z2345,Z6488,Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z7109 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4786 u86 86),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5762 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6680,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7365,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5101,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,Z5987,Z1885,Z1885⟩,⟨(R u49 Z2713 49),Z6825,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3506,Z7595,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7760,(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R Z5286 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2210,Z6264,Z2210,Z2210⟩,⟨(R (R Z2991 u26 26) u42 42),Z6992,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3885,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1464,Z5606,Z1464,Z1464⟩,⟨(R u106 Z2381 106),(R Z6529 u122 122),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3191,(R Z7129 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z634 15),(R Z4849 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5784 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6716,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3317,Z7424,Z3317,Z3317⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z5149 u36 36),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u102 Z1957 102),(R Z6028 u122 122),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2768,Z6846,Z2768,Z2768⟩,⟨Z3553,Z7634,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3765,(R Z7847 u122 122),(R (R Z192 u76 76) u84 84)⟩,⟨(R u90 Z1262 90),(R (R Z5317 u36 36) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2248,Z6312,Z2248,Z2248⟩,⟨(R u127 Z3063 127),Z7034,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R Z4311 u86 86),Z406,Z406⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6564,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3224 u122 122),(R Z7168 u74 74),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z686,Z4893,Z686,Z686⟩,⟨Z1783,Z5855,Z1783,Z1783⟩,⟨(R u113 Z2634 113),(R Z6740 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,Z7450,Z3378,Z3378⟩⟩,⟨⟨Z917,Z5183,Z917,Z917⟩,⟨(R Z2001 u40 40),Z6079,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),(R Z6891 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3603,(R Z7659 u122 122),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7678,(R u1 Z4 1)⟩,⟨Z943,Z5190,Z943,Z943⟩,⟨Z2029,Z6092,Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R Z6899 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R Z7852 u122 122),(R u1 Z200 1)⟩,⟨(R Z1287 u81 81),(R Z5349 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2269 106),Z6344,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3082,(R Z7056 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z420 1),(R Z4585 u36 36),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1509,(R Z5671 u36 36),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6584,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u122 122),Z7295,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z693,Z4902,Z693,Z693⟩,⟨Z1791,Z5862,Z1791,Z1791⟩,⟨Z2652,(R (R Z6747 u74 74) u122 122),Z2652,Z2652⟩,⟨Z3395,Z7480,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3651,Z7695,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5220 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2096,(R Z6132 u74 74),Z2096,Z2096⟩,⟨(R u88 Z2898 88),Z6959,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z249,Z3831,Z249,Z249⟩,⟨Z1381,(R (R Z5379 u36 36) u86 86),Z1381,Z1381⟩,⟨Z2326,Z6455,Z2326,Z2326⟩,⟨(R Z3118 u122 122),(R Z7095 u74 74),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4768 u84 84) u86 86),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u90 Z1539 90),(R Z5716 u36 36),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2511 49),(R Z6627 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),Z7341,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5077 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1853,Z5938,Z1853,Z1853⟩,⟨Z2694,Z6806,Z2694,Z2694⟩,⟨Z3458,Z7582,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7727,(R u1 Z91 1)⟩,⟨Z1096,(R Z5264 u84 84),Z1096,Z1096⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6234,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u113 Z2955 113),Z6979,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3873,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1412,(R Z5416 u86 86),Z1412,Z1412⟩,⟨Z2358,Z6503,Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z7116 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4796 u86 86),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1630 u24 24),(R Z5767 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6695,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3274 63),Z7395,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5127,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u38 38),Z5999,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2732 113),Z6831,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3519,(R Z7622 u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3745,(R Z7765 u122 122),Z141⟩,⟨(R u88 Z1217 88),(R Z5300 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2218,Z6282,Z2218,Z2218⟩,⟨(R u63 Z3030 63),Z6999,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4149 u36 36),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1478,(R Z5615 u36 36),Z1478,Z1478⟩,⟨(R u106 Z2387 106),Z6539,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3197,(R (R Z7136 u74 74) u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),(R Z4864 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5824,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6726,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z7432,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z787 79),(R Z5155 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6043,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2779 u38 38),(R Z6877 u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3572,Z7641,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7682,(R u1 Z8 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5195 u84 84) u86 86),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6100 u122 122),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2859,Z6921,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z211 1),Z3810,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z5353 u36 36) u86 86),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u106 Z2279 106),Z6407,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3088,(R Z7066 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z446 65),(R Z4751 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,Z5702,Z1516,Z1516⟩,⟨Z2470,Z6592,Z2470,Z2470⟩,⟨(R u63 Z3236 63),Z7320,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z697,(R Z5060 u84 84),Z697,Z697⟩,⟨Z1812,Z5868,Z1812,Z1812⟩,⟨Z2662,Z6769,Z2662,Z2662⟩,⟨Z3415,(R Z7488 u122 122),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,Z7703,(R u1 Z39 1)⟩,⟨Z1046,(R Z5239 u84 84),Z1046,Z1046⟩,⟨(R Z2107 u42 42),(R Z6148 u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2912,Z6966,Z2912,Z2912⟩⟩,⟨⟨(R Z270 u38 38),Z3845,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1389,(R Z5395 u86 86),Z1389,Z1389⟩,⟨Z2338,Z6472,Z2338,Z2338⟩,⟨Z3122,(R Z7101 u74 74),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z550 79),(R Z4776 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5741,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2519 49),Z6660,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3259 127),Z7349,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z5083 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u104 Z1857 104),(R Z5960 u74 74),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2698 u84 84),Z6816,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3464,Z7586,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R Z7731 u122 122),(R u1 Z102 1)⟩,⟨Z1129,(R (R Z5269 u36 36) u84 84),Z1129,Z1129⟩,⟨Z2189,Z6246,Z2189,Z2189⟩,⟨Z2966,Z6983,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),Z3877,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1421 90),(R Z5469 u36 36),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6519,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),(R Z7120 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 Z588 12),(R Z4828 u36 36),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u88 Z1647 88),(R Z5777 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2544 49),Z6703,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),Z7412,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z758,Z5136,Z758,Z758⟩,⟨(R u102 Z1906 102),Z6015,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2743 113),Z6836,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3528,Z7627,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3758,Z7788,(R u12 Z152 12)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5305 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2235,(R Z6290 u122 122),Z2235,Z2235⟩,⟨(R u127 Z3049 127),Z7011,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4261 u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1491,Z5647,Z1491,Z1491⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6551,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3201,(R Z7150 u74 74),Z3201,Z3201⟩⟩,⟨⟨Z671,Z4877,Z671,Z671⟩,⟨(R (R Z1735 u36 36) u38 38),Z5831,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R Z6730 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,Z7439,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z794 79),Z5169,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1969 102),Z6056,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),(R Z6882 u122 122),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3587,Z7648,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7686 u122 122),(R u1 Z18 1)⟩,⟨(R Z969 u81 81),(R (R Z5200 u84 84) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6120 u74 74),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2881 u24 24),Z6930,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z3817,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1355,(R (R Z5363 u36 36) u86 86),Z1355,Z1355⟩,⟨Z2295,Z6420,Z2295,Z2295⟩,⟨Z3096,(R Z7071 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),Z4757,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1526 u26 26),Z5706,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R Z2478 u40 40),Z6607,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3245 63),(R Z7331 u122 122),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z712,(R Z5065 u84 84),Z712,Z712⟩,⟨Z1817,Z5872,Z1817,Z1817⟩,⟨(R Z2671 u36 36),Z6781,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3432,Z7573,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,Z7709,(R u65 Z62 65)⟩,⟨Z1064,(R Z5246 u84 84),Z1064,Z1064⟩,⟨(R u106 Z2116 106),(R Z6160 u74 74),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2921 49),(R Z6970 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3854,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1394,(R Z5408 u86 86),Z1394,Z1394⟩,⟨Z2342,Z6479,Z2342,Z2342⟩,⟨(R u63 Z3127 63),(R (R Z7106 u74 74) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4781 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5749,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6672 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z7357,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5087 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1863 104),Z5980,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2706 49),Z6821,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,Z7592,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3730,Z7744,(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R (R Z5274 u36 36) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2203,Z6254,Z2203,Z2203⟩,⟨(R (R Z2988 u26 26) u42 42),Z6989,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨(R (R Z1445 u76 76) u84 84),Z5486,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2378,Z6526,Z2378,Z2378⟩,⟨Z3183,(R Z7126 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z621 15),Z4846,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1655,(R Z5781 u36 36),Z1655,Z1655⟩,⟨(R u113 Z2568 113),(R Z6711 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3299 127),Z7420,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5144,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6023,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2755,Z6843,Z2755,Z2755⟩,⟨Z3540,(R Z7631 u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3762,(R Z7795 u122 122),(R Z189 u76 76)⟩,⟨(R Z1257 u26 26),(R Z5310 u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2240,Z6301,Z2240,Z2240⟩,⟨(R u127 Z3057 127),Z7029,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4301 u86 86),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1496,Z5652,Z1496,Z1496⟩,⟨Z2401,Z6559,Z2401,Z2401⟩,⟨Z3217,(R Z7164 u74 74),Z3217,Z3217⟩⟩,⟨⟨Z682,Z4890,Z682,Z682⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5836,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2624 113),(R Z6736 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3373,(R Z7443 u122 122),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5180,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z6064,Z1989,Z1989⟩,⟨(R u63 Z2808 63),(R Z6888 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3594,Z7655,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7691,(R u65 Z23 65)⟩,⟨Z990,(R (R Z5205 u84 84) u86 86),Z990,Z990⟩,⟨(R u104 Z2073 104),(R Z6126 u74 74),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6938,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,(R Z5372 u86 86),Z1366,Z1366⟩,⟨Z2313,Z6440,Z2313,Z2313⟩,⟨Z3114,(R Z7078 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z512,Z4764,Z512,Z512⟩,⟨(R u90 Z1532 90),(R Z5712 u36 36),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u104 Z2498 104),Z6616,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3250 127),Z7335,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,(R Z5071 u84 84),Z721,Z721⟩,⟨(R u104 Z1849 104),Z5910,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2681,Z6788,Z2681,Z2681⟩,⟨Z3451,(R Z7577 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3699,Z7723,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5256 u84 84),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u106 Z2167 106),(R (R Z6165 u74 74) u122 122),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2930 49),Z6974,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3863,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u12 Z1402 12),(R Z5412 u86 86),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2347,(R Z6491 u122 122),Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R Z7110 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4788 u86 86),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1606,(R Z5763 u36 36),Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z6683,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z7389,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5117 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1887,Z5988,Z1887,Z1887⟩,⟨(R u49 Z2717 49),Z6826,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3508,(R Z7596 u122 122),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,Z7761,(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R Z5288 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2211,Z6272,Z2211,Z2211⟩,⟨Z3018,Z6993,Z3018,Z3018⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3886,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1465,Z5607,Z1465,Z1465⟩,⟨(R u102 Z2382 102),(R Z6531 u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3192,(R Z7132 u74 74),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z645 79),Z4853,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5785 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6718,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3318,Z7426,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z766 15),(R Z5151 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1958 102),(R Z6031 u74 74),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2774 u38 38),(R Z6847 u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3557,Z7635,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3767,(R Z7848 u122 122),(R (R Z193 u76 76) u84 84)⟩,⟨(R u90 Z1264 90),(R Z5340 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u12 Z2249 12),Z6328,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3068,(R Z7035 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z408 1),(R Z4569 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1502,Z5662,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6567 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3225 u122 122),(R (R Z7169 u74 74) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z688,Z4898,Z688,Z688⟩,⟨(R Z1786 u36 36),Z5857,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6743 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,(R Z7452 u122 122),Z3380,Z3380⟩⟩,⟨⟨Z922,Z5185,Z922,Z922⟩,⟨(R Z2002 u40 40),Z6080,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),(R Z6893 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3604,Z7662,Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,Z7679,(R u1 Z5 1)⟩,⟨Z960,Z5191,Z960,Z960⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6095,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z6900 u74 74) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1315 90),(R Z5350 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u106 Z2270 106),(R Z6348 u122 122),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3085,(R Z7057 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z423 1),Z4709,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1510,Z5694,Z1510,Z1510⟩,⟨Z2454,Z6587,Z2454,Z2454⟩,⟨(R u63 Z3232 63),Z7296,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,Z4903,Z694,Z694⟩,⟨Z1796,Z5863,Z1796,Z1796⟩,⟨Z2654,Z6764,Z2654,Z2654⟩,⟨Z3397,Z7481,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R Z7696 u122 122),Z35⟩,⟨Z1023,(R Z5221 u84 84),Z1023,Z1023⟩,⟨Z2102,(R Z6136 u74 74),Z2102,Z2102⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6960,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z255,Z3832,Z255,Z255⟩,⟨Z1382,(R (R Z5380 u36 36) u86 86),Z1382,Z1382⟩,⟨Z2327,Z6456,Z2327,Z2327⟩,⟨(R Z3119 u122 122),(R Z7096 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4772 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1542,Z5726,Z1542,Z1542⟩,⟨(R u49 Z2514 49),(R Z6628 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z7342 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5078 u36 36) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1854,Z5942,Z1854,Z1854⟩,⟨(R Z2695 u84 84),Z6807,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3460,Z7583,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,Z7728,(R u1 Z92 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5265 u84 84),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6236,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u113 Z2956 113),Z6980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u12 Z1413 12),(R Z5417 u86 86),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2364,Z6504,Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R (R Z7117 u74 74) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u12 Z584 12),(R Z4797 u86 86),(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R Z1631 u24 24),(R Z5774 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,Z6696,Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z7396 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5128 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,Z6000,Z1897,Z1897⟩,⟨(R u113 Z2733 113),Z6833,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,Z7624,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3746,Z7766,(R u12 Z146 12)⟩,⟨(R u88 Z1218 88),(R Z5301 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2219,Z6284,Z2219,Z2219⟩,⟨(R u63 Z3036 63),(R Z7000 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4189 u84 84) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1481,(R Z5616 u36 36),Z1481,Z1481⟩,⟨(R u102 Z2388 102),Z6540,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3198,(R Z7143 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),(R Z4865 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,Z5826,Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6727,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R Z7433 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z788 79),(R Z5156 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6051,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2781,Z6879,Z2781,Z2781⟩,⟨Z3575,(R Z7642 u122 122),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7683,(R u1 Z9 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5196 u84 84) u86 86),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2063 104),(R Z6106 u74 74),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2860,Z6922,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z212 1),Z3813,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R Z5360 u86 86),(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨(R u106 Z2280 106),Z6408,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3091,(R (R Z7067 u74 74) u122 122),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z447 65),(R Z4752 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1520,Z5703,Z1520,Z1520⟩,⟨(R Z2475 u40 40),Z6595,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3237 63),Z7321,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z705,(R Z5061 u84 84),Z705,Z705⟩,⟨Z1813,Z5869,Z1813,Z1813⟩,⟨Z2665,Z6774,Z2665,Z2665⟩,⟨Z3417,Z7568,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R Z7704 u122 122),(R u1 Z40 1)⟩,⟨Z1048,(R Z5243 u84 84),Z1048,Z1048⟩,⟨(R Z2108 u42 42),(R Z6152 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2914 49),Z6967,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3847,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1390,(R Z5404 u86 86),Z1390,Z1390⟩,⟨Z2339,Z6473,Z2339,Z2339⟩,⟨(R Z3123 u122 122),(R Z7102 u74 74),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4778 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5743,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2520 49),Z6664,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3260 127),Z7350,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5084 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1859,Z5966,Z1859,Z1859⟩,⟨(R Z2699 u84 84),(R Z6817 u122 122),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3465,(R Z7587 u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3725,(R Z7732 u122 122),(R u1 Z103 1)⟩,⟨Z1148,(R (R Z5271 u36 36) u84 84),Z1148,Z1148⟩,⟨Z2191,Z6248,Z2191,Z2191⟩,⟨Z2976,Z6984,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z343 79),Z3878,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1424 90),(R Z5470 u36 36),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6520,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3175,(R Z7123 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u12 Z590 12),Z4836,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u88 Z1649 88),(R Z5778 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2546 49),Z6704,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),Z7413,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5137,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1923,Z6016,Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z6837,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3530,Z7628,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3759,Z7789,(R u12 Z158 12)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5307 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2236,(R Z6291 u122 122),Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R Z7015 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4263 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1493,Z5648,Z1493,Z1493⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6552,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3203,(R (R Z7151 u74 74) u122 122),Z3203,Z3203⟩⟩,⟨⟨Z676,Z4879,Z676,Z676⟩,⟨(R (R Z1736 u36 36) u42 42),Z5832,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2621 113),(R Z6732 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,Z7440,Z3352,Z3352⟩⟩,⟨⟨(R Z810 u76 76),Z5170,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1970 102),Z6059,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2796 102),(R Z6883 u122 122),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3589,Z7649,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7687 u122 122),(R u65 Z19 65)⟩,⟨Z978,(R (R Z5202 u84 84) u86 86),Z978,Z978⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6121 u74 74),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6931 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R Z5369 u86 86),Z1356,Z1356⟩,⟨Z2300,Z6432,Z2300,Z2300⟩,⟨Z3105,(R Z7072 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z460 12),(R Z4758 u36 36),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u90 Z1527 90),Z5707,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2479 u40 40),Z6608,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3247 63),Z7332,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u74 74),(R Z5067 u84 84),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u104 Z1845 104),(R Z5882 u74 74),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2672 u36 36),Z6782,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3434,Z7574,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3686,Z7710,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5248 u36 36) u84 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2135,(R Z6162 u74 74),Z2135,Z2135⟩,⟨(R u49 Z2926 49),Z6971,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3858,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1399,(R Z5409 u86 86),Z1399,Z1399⟩,⟨Z2343,Z6480,Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z7107 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4782 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5750,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6675,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z7360,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5092 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1868,Z5981,Z1868,Z1868⟩,⟨(R u49 Z2707 49),Z6823,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3503,Z7593,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7746,(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R (R Z5275 u36 36) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2204,Z6256,Z2204,Z2204⟩,⟨(R (R Z2989 u26 26) u42 42),Z6990,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z354,Z3882,Z354,Z354⟩,⟨Z1447,(R Z5598 u36 36),Z1447,Z1447⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6527,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3184,(R (R Z7127 u74 74) u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),Z4847,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5782 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6713 u74 74),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3300 127),(R Z7422 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5145,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6024,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2757,Z6844,Z2757,Z2757⟩,⟨Z3542,(R Z7632 u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3763,(R Z7816 u122 122),(R Z190 u84 84)⟩,⟨(R Z1259 u26 26),(R Z5311 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,Z6308,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z7030 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4305 u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1497,(R Z5653 u36 36),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6560,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,(R Z7165 u74 74),Z3218,Z3218⟩⟩,⟨⟨Z683,Z4891,Z683,Z683⟩,⟨Z1765,Z5837,Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z6737 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z7445,Z3375,Z3375⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5181,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1990,Z6068,Z1990,Z1990⟩,⟨(R u63 Z2811 63),(R Z6889 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,Z7656,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z7692,(R u65 Z24 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5206 u84 84) u86 86),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 Z2074 104),(R Z6127 u74 74),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2886,Z6941,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z238 65),Z3828,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R (R Z5374 u36 36) u86 86),Z1369,Z1369⟩,⟨Z2318,Z6444,Z2318,Z2318⟩,⟨Z3115,(R Z7079 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4765,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u90 Z1533 90),(R Z5713 u36 36),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2503,Z6619,Z2503,Z2503⟩,⟨(R u127 Z3251 127),Z7338,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z722 u74 74),(R Z5072 u84 84),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u104 Z1850 104),Z5918,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2684,Z6790,Z2684,Z2684⟩,⟨Z3452,Z7578,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z7724,Z88⟩,⟨Z1084,(R Z5257 u84 84),Z1084,Z1084⟩,⟨(R u106 Z2173 106),(R (R Z6166 u74 74) u122 122),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u49 Z2932 49),Z6976,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1403,(R Z5413 u86 86),Z1403,Z1403⟩,⟨Z2348,(R Z6492 u122 122),Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R Z7113 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z4789 u36 36) u86 86),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R Z1627 u24 24),(R Z5764 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),(R Z6688 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z7390,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5123,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),Z5991,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6827,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,Z7608,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R Z7762 u122 122),(R u65 Z128 65)⟩,⟨Z1167,(R Z5290 u84 84),Z1167,Z1167⟩,⟨Z2212,Z6276,Z2212,Z2212⟩,⟨(R u63 Z3019 63),Z6996,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4033,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1470,(R Z5609 u36 36),Z1470,Z1470⟩,⟨(R u102 Z2383 102),(R Z6532 u122 122),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3194,(R Z7133 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4855,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5786 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6719,Z2594,Z2594⟩,⟨Z3320,Z7429,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z767 15),(R Z5152 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1959 102),(R Z6032 u74 74),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2776 u38 38),(R Z6862 u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3559,Z7638,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z194,Z3771,Z7849,Z194⟩,⟨(R u90 Z1265 90),(R Z5341 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u12 Z2252 12),Z6336,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3071,(R Z7036 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z411 1),(R Z4573 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1503,(R Z5668 u36 36),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6568 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u122 122),(R Z7170 u74 74),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z689,Z4899,Z689,Z689⟩,⟨(R Z1787 u36 36),Z5858,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6744 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,Z7465,Z3392,Z3392⟩⟩,⟨⟨Z937,Z5187,Z937,Z937⟩,⟨(R u104 Z2004 104),Z6084,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2824 63),(R Z6896 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3613,Z7663,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,Z7680,(R u1 Z6 1)⟩,⟨Z961,Z5192,Z961,Z961⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6096,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2852 127),Z6917,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5351 u86 86),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u106 Z2271 106),Z6404,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3086,(R Z7058 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),Z4713,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1514,Z5696,Z1514,Z1514⟩,⟨Z2466,Z6588,Z2466,Z2466⟩,⟨(R u63 Z3233 63),Z7304,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,(R (R Z5057 u84 84) u86 86),Z695,Z695⟩,⟨Z1799,Z5864,Z1799,Z1799⟩,⟨Z2656,Z6767,Z2656,Z2656⟩,⟨Z3399,Z7486,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,Z7697,(R u1 Z36 1)⟩,⟨Z1025,(R Z5236 u84 84),Z1025,Z1025⟩,⟨(R Z2104 u42 42),(R Z6139 u74 74),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6961,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z261,Z3842,Z261,Z261⟩,⟨Z1387,(R (R Z5381 u36 36) u86 86),Z1387,Z1387⟩,⟨Z2328,Z6460,Z2328,Z2328⟩,⟨(R Z3120 u122 122),(R Z7097 u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4773 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1545 90),Z5728,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2515 49),Z6656,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z7343,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5080 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1855 104),Z5955,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2696 u84 84),Z6808,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3462,Z7584,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R Z7729 u122 122),(R u1 Z100 1)⟩,⟨(R Z1100 u24 24),(R Z5266 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6242,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u113 Z2958 113),(R Z6981 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u12 Z1414 12),Z5462,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6512,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),(R Z7118 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4798 u86 86),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u88 Z1643 88),(R Z5775 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2542 49),(R Z6699 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7397 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5134,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),Z6008,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2738 113),Z6834,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,Z7625,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z147,Z3747,(R Z7767 u122 122),Z147⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5302 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2224,Z6286,Z2224,Z2224⟩,⟨(R u63 Z3037 63),Z7006,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,(R (R Z4191 u84 84) u86 86),Z390,Z390⟩,⟨Z1482,Z5639,Z1482,Z1482⟩,⟨(R u102 Z2389 102),Z6547,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3199,(R (R Z7144 u74 74) u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),(R Z4866 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5827,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2606 49),Z6728,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3326,Z7434,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z792 79),Z5166,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6052,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2787 102),(R Z6880 u122 122),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3578,Z7644,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7684 u122 122),(R u1 Z12 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5197 u84 84) u86 86),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6108 u74 74),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2870,Z6927,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),Z3814,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z5361 u86 86),Z1341,Z1341⟩,⟨(R u106 Z2282 106),Z6412,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3093,(R Z7069 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),Z4753,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1521 u26 26),Z5704,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2476 u40 40),(R Z6599 u122 122),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3238 63),Z7322,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z706,(R Z5062 u84 84),Z706,Z706⟩,⟨Z1814,Z5870,Z1814,Z1814⟩,⟨(R Z2668 u36 36),Z6777,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3418,Z7570,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7707,(R u1 Z42 1)⟩,⟨Z1049,(R Z5244 u84 84),Z1049,Z1049⟩,⟨(R u106 Z2110 106),(R Z6155 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2917 49),Z6968,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3848,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1392,(R Z5405 u86 86),Z1392,Z1392⟩,⟨Z2340,Z6474,Z2340,Z2340⟩,⟨(R u63 Z3125 63),(R Z7104 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4779 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5747,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2521 49),Z6667,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3263 127),Z7351,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5085 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1861 104),Z5968,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2700,Z6818,Z2700,Z2700⟩,⟨Z3467,Z7589,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,Z7733,(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R Z5272 u36 36) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2197,Z6250,Z2197,Z2197⟩,⟨(R Z2986 u42 42),Z6987,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3879,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1427,(R Z5471 u36 36),Z1427,Z1427⟩,⟨(R u106 Z2375 106),Z6521,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3177,(R Z7124 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u12 Z591 12),(R Z4839 u36 36),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u88 Z1650 88),(R Z5779 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2547 49),(R Z6707 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z7415,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5138 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6019,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2745 113),(R Z6838 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,(R Z7629 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3760,(R Z7790 u122 122),(R Z164 u36 36)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5308 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2237,(R Z6292 u122 122),Z2237,Z2237⟩,⟨(R u127 Z3051 127),Z7027,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4273 u36 36) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1494,Z5649,Z1494,Z1494⟩,⟨(R u106 Z2393 106),Z6555,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3211,(R (R Z7162 u74 74) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z677,Z4881,Z677,Z677⟩,⟨(R (R Z1737 u38 38) u42 42),Z5833,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2622 113),(R Z6733 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z7441,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5171,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1975 102),Z6060,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2801 u86 86),(R Z6885 u74 74),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3591,Z7650,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7688,(R u65 Z20 65)⟩,⟨Z979,(R (R Z5203 u84 84) u86 86),Z979,Z979⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6124 u74 74),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6934,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1362,(R Z5370 u86 86),Z1362,Z1362⟩,⟨Z2303,Z6435,Z2303,Z2303⟩,⟨Z3106,(R Z7074 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z470 12),Z4760,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1529,(R Z5709 u36 36),Z1529,Z1529⟩,⟨(R u104 Z2491 104),Z6611,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3248 127),Z7333,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z719 u74 74),(R Z5069 u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1846,Z5890,Z1846,Z1846⟩,⟨(R Z2673 u36 36),Z6783,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3437,Z7575,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z7711 u122 122),(R u65 Z65 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5254 u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u106 Z2163 106),(R Z6163 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u49 Z2927 49),Z6972,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3860,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u12 Z1400 12),(R Z5410 u86 86),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2344,Z6485,Z2344,Z2344⟩,⟨(R u63 Z3136 63),(R Z7108 u74 74),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4783 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5751,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6676,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z7361 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5096,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,⟨(R u49 Z2712 49),Z6824,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3505,Z7594,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7747 u122 122),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R (R Z5276 u36 36) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2205,Z6260,Z2205,Z2205⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6991 u122 122),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z364,Z3883,Z364,Z364⟩,⟨Z1452,Z5604,Z1452,Z1452⟩,⟨(R u106 Z2380 106),Z6528,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3188,(R Z7128 u74 74),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z630 15),Z4848,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5783 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6715,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3316,Z7423,Z3316,Z3316⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5147,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u102 Z1956 102),(R Z6027 u122 122),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2762,Z6845,Z2762,Z2762⟩,⟨Z3543,Z7633,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3764,Z7846,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1260 u26 26),(R Z5312 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,Z6311,Z2242,Z2242⟩,⟨(R u127 Z3062 127),(R Z7033 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4307 u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1499,Z5659,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6563,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3223,(R (R Z7166 u74 74) u122 122),Z3223,Z3223⟩⟩,⟨⟨Z684,Z4892,Z684,Z684⟩,⟨Z1782,Z5853,Z1782,Z1782⟩,⟨(R u113 Z2633 113),(R Z6738 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3376,Z7449,Z3376,Z3376⟩⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5182,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1993,Z6071,Z1993,Z1993⟩,⟨(R u63 Z2814 63),(R Z6890 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,Z7658,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z7693,(R u65 Z25 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5207 u84 84) u86 86),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 Z2081 104),(R Z6128 u74 74),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6943,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1375,(R (R Z5376 u36 36) u86 86),Z1375,Z1375⟩,⟨Z2319,(R Z6446 u122 122),Z2319,Z2319⟩,⟨Z3116,(R Z7080 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4766,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1536,(R Z5714 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6620,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z7339,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z723 u74 74),(R Z5073 u86 86),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u104 Z1851 104),Z5922,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2687,Z6791,Z2687,Z2687⟩,⟨Z3455,Z7579,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,Z7725,(R u1 Z89 1)⟩,⟨Z1085,(R (R Z5258 u36 36) u84 84),Z1085,Z1085⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z6167 u74 74) u122 122),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u113 Z2952 113),Z6977,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u12 Z1404 12),(R Z5414 u86 86),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2351,Z6496,Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R Z7114 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4791 u86 86),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1628 u24 24),(R Z5765 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),Z6691,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z7391 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5125,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),Z5992,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2727 113),(R Z6828 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3515,(R Z7611 u122 122),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,Z7763,(R u65 Z129 65)⟩,⟨Z1181,(R Z5291 u84 84),Z1181,Z1181⟩,⟨Z2214,Z6279,Z2214,Z2214⟩,⟨(R u63 Z3024 63),Z6997,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4125 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1471,(R Z5613 u36 36),Z1471,Z1471⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6535,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3195,(R Z7134 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),(R Z4860 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5787 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),Z6720,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3322,Z7430,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z768 15),(R Z5153 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6038,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2777 u38 38),Z6875,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3560,Z7639,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3773,(R Z7850 u122 122),(R u1 Z195 1)⟩,⟨(R u90 Z1267 90),(R (R Z5342 u36 36) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u12 Z2261 12),Z6340,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3073,(R Z7053 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z414 1),(R Z4577 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1504,(R Z5669 u36 36),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6571,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3227,(R (R Z7171 u74 74) u122 122),Z3227,Z3227⟩⟩,⟨⟨Z690,Z4900,Z690,Z690⟩,⟨(R Z1788 u36 36),Z5859,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,(R Z6745 u74 74),Z2645,Z2645⟩,⟨Z3393,Z7466,Z3393,Z3393⟩⟩,⟨⟨Z940,Z5188,Z940,Z940⟩,⟨(R u104 Z2009 104),Z6087,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2826 63),(R Z6897 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,Z7664,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32115 ok32115)
