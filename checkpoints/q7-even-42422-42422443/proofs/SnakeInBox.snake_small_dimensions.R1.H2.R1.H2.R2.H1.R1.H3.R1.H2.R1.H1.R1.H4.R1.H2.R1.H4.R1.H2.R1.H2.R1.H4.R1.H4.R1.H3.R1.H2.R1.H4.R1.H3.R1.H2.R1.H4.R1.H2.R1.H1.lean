import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s35057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 8707664934791293583398) (lf 57349)) (node (lf 16040452239) (lf 100059182333980) (lf 16040452239) (lf 16040452239)) (node (lf 63228026216531) (lf 1135030265225117774) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 127558315753546) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 138549404860444) (lf 1044938479588835378) (lf 1155085)) (node (lf 1515577) (lf 119852807651368) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 1004411577950584844) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 6567806576947399835656) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107127827) (lf 123158390063162) (lf 891816086218522684) (lf 6107127827)) (node (lf 11806492703664705601592) (lf 9298086850338686091310) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 882810541465698342) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 6789149493632830849036) (lf 3178765) (lf 3178765))) (node (node (lf 10773348927598900822020) (lf 981863889643995152) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012041) (lf 1008911882130030650) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 1062954527768805432) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 7231952429390097743908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 9002893904764476096550) (lf 2483101701)) (node (lf 63225878437907) (lf 102258474123292) (lf 63225878437907) (lf 63225878437907)) (node (lf 2007251) (lf 15571083327) (lf 2007251) (lf 2007251)) (node (lf 141303956283625) (lf 15571083352) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956875) (lf 15033983016) (lf 127555294920754) (lf 9731956875)) (node (lf 1531963) (lf 981890277923356712) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 1062926485121916940) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909407) (lf 7453313342881852227592) (lf 909407) (lf 909407))) (node (node (lf 270359) (lf 1080971125838446656) (lf 1062977068025610300) (lf 270359)) (node (lf 1614019) (lf 900822184887795764) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 1098969576328912934) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473695) (lf 828739303156154380) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981061849222) (lf 8043564121643404345360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663173) (lf 7600959383852160712768) (lf 1663173) (lf 1663173)) (node (lf 17248952553) (lf 1062952873400983612) (lf 17248952553) (lf 17248952553)) (node (lf 3260747) (lf 8707709969688055742500) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 7231952432688632627242) (lf 13355835527)) (node (lf 33538930286629) (lf 1135009369000722460) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116164807) (lf 1004411577682149384) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 129757943160940) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956873) (lf 1135002774548742190) (lf 7305793459875714990136) (lf 9731956873)) (node (lf 9224227824150619963546) (lf 123159664312360) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 882810541331480612) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 1044942874816839688) (lf 1827007) (lf 1827007))) (node (node (lf 1826971) (lf 1135017070347386952) (lf 1062977068562481220) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 123159127375924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234301610) (lf 1098971775352168490) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260715) (lf 6789149506826970382372) (lf 3260715) (lf 3260715))) (node (node (lf 12550791339) (lf 1008908580776525840) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 1080987068757049408) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 1004423676336767044) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 909817290588504100) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960827576454) (lf 13086654492) (lf 9002956957358282653738) (lf 109960827576454)) (node (lf 93696104730989123407855654) (lf 123159932780572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 738667311078342668) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 7231862342004387381256) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1761431) (lf 878307492667850806) (lf 8707809059874974351416) (lf 1761431)) (node (lf 16980091067) (lf 1116988373152989230) (lf 16980091067) (lf 16980091067)) (node (lf 15638241477) (lf 1004423674189283364) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 1062977064535949320) (lf 17248952545) (lf 17248952545))) (node (node (lf 1335331) (lf 1117012567442522202) (lf 1098993765584666706) (lf 1335331)) (node (lf 1646665) (lf 9150449851752004452406) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 127558315556914) (lf 1941733) (lf 1941733)) (node (lf 3506487) (lf 7748398213060121411620) (lf 3506487) (lf 3506487))) (node (node (lf 1941669) (lf 1008919575892967440) (lf 1941669) (lf 1941669)) (node (lf 1695889) (lf 8855419050058031251528) (lf 1695889) (lf 1695889)) (node (lf 139104933028069) (lf 1004423676470984774) (lf 139104933028069) (lf 139104933028069)) (node (lf 3178861) (lf 6789167522324991524902) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 90119) (lf 3408249) (lf 828753596807315494) (lf 90119)) (node (lf 1433745) (lf 113254932480028) (lf 1433745) (lf 1433745)) (node (lf 12470404365078690807826) (lf 1080987070233444438) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 1099000918181838922) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1206980094371930122) (lf 10939170856) (lf 882803389405626418) (lf 1206980094371930122)) (node (lf 35737953558569) (lf 138546787024936) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843421) (lf 945832893937762316) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345000124) (lf 765686709349597192) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373275) (lf 900827140743299136) (lf 9002902924058358759484) (lf 14698373275)) (node (lf 12953559225) (lf 1135030263077634094) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 909818390569893926) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 8117315066942334484492) (lf 3375377) (lf 3375377))) (node (node (lf 25841275035655) (lf 1134986279256293392) (lf 25841275035655) (lf 25841275035655)) (node (lf 50033081278475) (lf 1008916280176607290) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723052) (lf 1099000916973879352) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293509) (lf 828752497295687716) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 1062940778773020710) (lf 4630814725)) (node (lf 92487031319405306755432466) (lf 15032811548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007237) (lf 860277697908342792) (lf 2007237) (lf 2007237)) (node (lf 1153058410315284712) (lf 134153237332056) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11745222791) (lf 107214061076526) (lf 1062977067354521650) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 1135012667535654952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 747687704472633380) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 1044936277746974728) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1135014321366990912) (lf 1044943978355015748) (lf 221207)) (node (lf 1613893) (lf 1135009369000722484) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 882810541734133802) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 1044938477038698508) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174537) (lf 864770297587728400) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611403) (lf 8855337980866691924032) (lf 15906611403) (lf 15906611403)) (node (lf 7986913395) (lf 1099000917242314812) (lf 7986913395) (lf 7986913395)) (node (lf 3408207) (lf 7748515306650433257508) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 963877532305375248) (lf 828755795830571050) (lf 7305658333200028598407)) (node (lf 11363464596172608782372) (lf 1116998268757737500) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1108007568553853078) (lf 74773166751752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 1099008059235991647) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187981) (lf 105564055535668) (lf 8707746009480191049784) (lf 1187981)) (node (lf 35738222026781) (lf 123159932780584) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 1004411579561197604) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 8117459179931387346952) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 1117005968225271886) (lf 9002920943954426413126) (lf 1564815)) (node (lf 118211393167559) (lf 123159664312372) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639371844329750628) (lf 860290894866645042) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457327) (lf 7453232293481722200100) (lf 3457327) (lf 3457327))) (node (node (lf 15772115115) (lf 7896071233846752313360) (lf 15772115115) (lf 15772115115)) (node (lf 12322920488879339945998) (lf 9298239982621621616704) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 1062957277017636932) (lf 2007157) (lf 2007157)) (node (lf 3539291) (lf 8707809048879858073636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 5033271307) (lf 105564055535644) (lf 6936804531906789441586) (lf 5033271307)) (node (lf 101717107957911) (lf 1117024657037197340) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 1004393985764278284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 8707601867903835865096) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237129) (lf 981884785264377910) (lf 1098979471933505592) (lf 1237129)) (node (lf 532543) (lf 1008906383766503470) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 1062939679261450276) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 6567779557548658819084) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 136354475565176) (lf 129757942218840) (lf 417827)) (node (lf 48933166948361) (lf 9150485880549023481910) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211047) (lf 1004406083345154104) (lf 7584211047) (lf 7584211047)) (node (lf 3440955) (lf 8707628904894762926116) (lf 3440955) (lf 3440955))) (node (node (lf 15906349221) (lf 1008923973939544080) (lf 15906349221) (lf 15906349221)) (node (lf 15101190289) (lf 1135030264822464584) (lf 15101190289) (lf 15101190289)) (node (lf 1135043461982863588) (lf 1062958370959122502) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3342701) (lf 8117333095634495160358) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 7231970444888118886438) (lf 77978150488493595035746308)) (node (lf 1974417) (lf 131948911853596) (lf 1974417) (lf 1974417)) (node (lf 16309215443) (lf 1080987070501879898) (lf 16309215443) (lf 16309215443)) (node (lf 13872528070710259515448) (lf 127557442461778) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731940491) (lf 107215269134376) (lf 7748524321546269409330) (lf 9731940491)) (node (lf 66524816023605) (lf 1116992771199516712) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 122604942458892) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 7231925392399170682888) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 963877535526600768) (lf 1044950574888009788) (lf 51131384569869)) (node (lf 12953526433) (lf 900819985864507444) (lf 12953526433) (lf 12953526433)) (node (lf 136904835915977) (lf 122606687289382) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522833) (lf 6936777489418304241676) (lf 3522833) (lf 3522833))) (node (node (lf 88859811084653856798556166) (lf 927820693310341136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 1008919578711539770) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 202318730371180) (lf 909830485197799484) (lf 202318730371180) (lf 202318730371180)) (node (lf 3227975) (lf 9002839860469435924516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 100066497421366) (lf 9003001991155533185062) (lf 2617319431)) (node (lf 133053122240674) (lf 123157516566556) (lf 133053122240674) (lf 133053122240674)) (node (lf 65426915254355) (lf 1004393985495842824) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410315186360) (lf 127558113550428) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187857) (lf 878307492130979886) (lf 7305757431078695960632) (lf 1187857)) (node (lf 138001394393243) (lf 1080973869248479272) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 1004396186398179364) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 7305757404690416893960) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 123158725681224) (lf 1044946177378304068) (lf 1319067)) (node (lf 11953940559313576148996) (lf 1080969471201902644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 1004418177033715754) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 9002902897670079692812) (lf 3326245) (lf 3326245))) (node (node (lf 1333096278779019272) (lf 123154966413328) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1941701) (lf 1008919579114192960) (lf 1941701) (lf 1941701)) (node (lf 8255332403) (lf 909834883244310596) (lf 8255332403) (lf 8255332403)) (node (lf 3195219) (lf 9002893903664964468772) (lf 3195219) (lf 3195219)))) (node (node (node (lf 40134926016521) (lf 123154966536208) (lf 7453331375972059414570) (lf 40134926016521)) (node (lf 11363716799950966136868) (lf 1080973869248479260) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1549304248486510664) (lf 127552476405768) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2072701) (lf 6789032397843495747592) (lf 2072701) (lf 2072701))) (node (node (lf 3422773267) (lf 119859854393396) (lf 1044943977549709368) (lf 3422773267)) (node (lf 68723570860061) (lf 136354475212840) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 945860936114782244) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 909801897425715208) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 123159664943190) (lf 1062958370959065158) (lf 2214830097)) (node (lf 118211393151111) (lf 136354475212852) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 1004410480989077554) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227955) (lf 1044926384021225508) (lf 3227955) (lf 3227955))) (node (node (lf 1548459) (lf 9150449830861283524624) (lf 1548459) (lf 1548459)) (node (lf 13893197967) (lf 8855365006862502707272) (lf 13893197967) (lf 13893197967)) (node (lf 66528306044981) (lf 1098986069003329604) (lf 66528306044981) (lf 66528306044981)) (node (lf 3342685) (lf 1062939679261392932) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11476770955) (lf 117660831105052) (lf 828760193877082162) (lf 11476770955)) (node (lf 135802102669463) (lf 927837185984806952) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 828739303625916428) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 6789149491433807593480) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1515681) (lf 1080963977066709046) (lf 1062977067757174840) (lf 1515681)) (node (lf 1581247) (lf 1008908582789791790) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 1099000915631702052) (lf 7449927751) (lf 7449927751)) (node (lf 3260675) (lf 7305649320498383061004) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 1117024659922944112) (lf 1099008067020685420) (lf 1466531)) (node (lf 128106595147973) (lf 8855401025763917086774) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960495) (lf 1004411580903374904) (lf 7449960495) (lf 7449960495)) (node (lf 3350935) (lf 7305712384087305895972) (lf 3350935) (lf 3350935))) (node (node (lf 61026049810471) (lf 9150566924451595370512) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974497) (lf 8043744299713359953998) (lf 1974497) (lf 1974497)) (node (lf 7986896983) (lf 945866978798223434) (lf 7986896983) (lf 7986896983)) (node (lf 3441009) (lf 6789203551122010554406) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 7305793449980110340134) (lf 1335435)) (node (lf 32439284441139) (lf 123156979630108) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 1135039062526099568) (lf 16443482323) (lf 16443482323)) (node (lf 13872528070710125068344) (lf 1099000918718709842) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1140973575) (lf 119857706909736) (lf 1044946176170344498) (lf 1140973575)) (node (lf 136902151184567) (lf 1135009369000722472) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 127556167761932) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 9002812823478508863496) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 123158188548160) (lf 1062952873400926268) (lf 85837127663781805736280076)) (node (lf 565315) (lf 1080963973643681844) (lf 565315) (lf 565315)) (node (lf 136905372803273) (lf 1062954526560845862) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473693) (lf 6936804511016068513804) (lf 3473693) (lf 3473693))) (node (node (lf 127005875298439) (lf 1080943082922639376) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893197963) (lf 1117015865373425722) (lf 13893197963) (lf 13893197963)) (node (lf 1974511) (lf 990895278490615868) (lf 1974511) (lf 1974511)) (node (lf 3539273) (lf 7748479277853414228004) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10134560903) (lf 89619861667856) (lf 6789203553321033809962) (lf 10134560903)) (node (lf 64325255864371) (lf 981886979388424220) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 1004406080123928584) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 1098999263142862940) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224988445433233416) (lf 123156980588590) (lf 8117414170323392626744) (lf 1224988445433233416)) (node (lf 138001260044443) (lf 981897974504865832) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 1004403882979688484) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 1044938476770263048) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 1080973874818842696) (lf 127556502880324) (lf 1826977)) (node (lf 1630279) (lf 123158724673588) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1004423674591936554) (lf 16040943787) (lf 16040943787)) (node (lf 3457321) (lf 1044956069225005068) (lf 3457321) (lf 3457321))) (node (node (lf 10994520702000933650442) (lf 8043600150440423374864) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1941645) (lf 8855401031261475225664) (lf 1941645) (lf 1941645)) (node (lf 16443662547) (lf 1004418178778546244) (lf 16443662547) (lf 16443662547)) (node (lf 3178841) (lf 1044943976207532068) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205152083120300036) (lf 1134996725959720976) (lf 1044942877098541098) (lf 9740205152083120300036)) (node (lf 65424767508531) (lf 123159127375900) (lf 65424767508531) (lf 65424767508531)) (node (lf 67626072629275) (lf 1098983321566609416) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926889492573) (lf 6125057697579801018376) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838659603) (lf 138549404860468) (lf 1044946176572997688) (lf 5838659603)) (node (lf 68723570810909) (lf 1135043453861691432) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 90166329540644) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 127552476348424) (lf 17249050817) (lf 17249050817))) (node (node (lf 1581217) (lf 1135024766928781398) (lf 9002956974950468698186) (lf 1581217)) (node (lf 7896134315035445444742) (lf 1135043453861691444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980517101) (lf 105015306551346) (lf 16980517101) (lf 16980517101)) (node (lf 3359031) (lf 6936741473815424745508) (lf 3359031) (lf 3359031))) (node (node (lf 11476967565) (lf 9150485859658302554128) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092016033906830) (lf 1008923977697640520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 945864779774967878) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3228003) (lf 1062977066414997540) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11476885643) (lf 15033983004) (lf 9002839868166017318962) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 102258474123304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716380) (lf 882810539720867852) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224653533) (lf 747672310840082440) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269787) (lf 878307492936286266) (lf 882808886963765308) (lf 1269787)) (node (lf 1581121) (lf 9150485876150976970798) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 860288695038050342) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 1044925282898968588) (lf 3326211) (lf 3326211))) (node (node (lf 10773132748219717271556) (lf 79168327090192) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595147913) (lf 1135030263614505014) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194319) (lf 122607895248952) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 1044932981091090468) (lf 3473729) (lf 3473729))) (node (node (lf 11745452175) (lf 9150666003643397701648) (lf 11745452175) (lf 11745452175)) (node (lf 15101141137) (lf 1008926177123582030) (lf 15101141137) (lf 15101141137)) (node (lf 16712130791) (lf 122609103208522) (lf 16712130791) (lf 16712130791)) (node (lf 3539313) (lf 7748434242956652068902) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 9002812839971183280166) (lf 90117)) (node (lf 131403384971431) (lf 102258474024988) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618214931) (lf 9298239990318203011150) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 1062960569982378058) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944059559947) (lf 138546787147804) (lf 9002857882564526833714) (lf 15944059559947)) (node (lf 35737953558581) (lf 15032811560) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810651) (lf 909832137485139980) (lf 1810651) (lf 1810651)) (node (lf 139104127525053) (lf 6789167505832317108232) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 8117459208518689669180) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 1008923975952810030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 882796792805621798) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 7231871351402665394188) (lf 3244301) (lf 3244301))) (node (node (lf 15302172834) (lf 123154966216720) (lf 15302172834) (lf 15302172834)) (node (lf 1044945627757707400) (lf 8855301948771138011194) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040714415) (lf 1062950674377728056) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 7305739405685070168100) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 1044943976341749798) (lf 4630585349)) (node (lf 92484965266054652776169490) (lf 105557411659804) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443482309) (lf 860264503768612872) (lf 16443482309) (lf 16443482309)) (node (lf 141303956283577) (lf 129755190755416) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956871) (lf 131952334995496) (lf 1098976173398622258) (lf 9731956871)) (node (lf 33539064487979) (lf 123158187737128) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1098955282677751820) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 7748461248061741924360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 1116998271643877440) (lf 1099005865044639804) (lf 270351)) (node (lf 1630403) (lf 123157785034804) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465800) (lf 1099000915765919782) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490079) (lf 1044936278015410188) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707295297670) (lf 1008901983706660880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810635) (lf 7896107289032050409536) (lf 1810635) (lf 1810635)) (node (lf 1974505) (lf 1062972120223285308) (lf 1974505) (lf 1974505)) (node (lf 3293515) (lf 9002857874867945439268) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208417415) (lf 864780748316999696) (lf 7305739408983605051434) (lf 11208417415)) (node (lf 64325524332597) (lf 900825483422728220) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951430) (lf 909801897895477256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 134155989409908) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187983) (lf 100066497314868) (lf 7748515317645549535288) (lf 1187983)) (node (lf 9224227823600260169882) (lf 1080981565829988392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 882795693293994020) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 8707745983091911983112) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 123159128072270) (lf 1099005865581510724) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 1080977167783411764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1099000916034355242) (lf 1941613) (lf 1941613)) (node (lf 3309867) (lf 6936723459416915230756) (lf 3309867) (lf 3309867))) (node (node (lf 11745452171) (lf 9297996761853464100880) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556295) (lf 1117015865776078912) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 127556503724100) (lf 16846315699) (lf 16846315699)) (node (lf 3440987) (lf 1044946175230820388) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 100066497314844) (lf 127554758049834) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 131956428636188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 1004392886252634124) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419804) (lf 7305649318299359805448) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 900827140072210486) (lf 990893079266000952) (lf 12282159239)) (node (lf 16980123837) (lf 1135002771930906670) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 127556167958564) (lf 15638241445) (lf 15638241445)) (node (lf 17248952513) (lf 1099005861554978824) (lf 17248952513) (lf 17248952513))) (node (node (lf 303139) (lf 1135026965952036954) (lf 127558113525848) (lf 303139)) (node (lf 48933166964805) (lf 9298023804341949300790) (lf 48933166964805) (lf 48933166964805)) (node (lf 2072813) (lf 1062972119552196658) (lf 2072813) (lf 2072813)) (node (lf 3522871) (lf 765702102512386084) (lf 3522871) (lf 3522871))) (node (node (lf 1548429) (lf 9150512881256066826256) (lf 1548429) (lf 1548429)) (node (lf 15101190345) (lf 9298140907827865796680) (lf 15101190345) (lf 15101190345)) (node (lf 16980582645) (lf 127556637941830) (lf 16980582645) (lf 16980582645)) (node (lf 3244397) (lf 6936741474914936373286) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155655) (lf 3424633) (lf 1044936279760240678) (lf 155655)) (node (lf 1974447) (lf 117653515862044) (lf 1974447) (lf 1974447)) (node (lf 12470512451469747699730) (lf 1117015867252473942) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 115461539430482) (lf 2039929) (lf 2039929))) (node (node (lf 1206980094170578948) (lf 4496719912) (lf 1044942877635412018) (lf 1206980094170578948)) (node (lf 66524816023607) (lf 864791188308672552) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 1004418175020449804) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 1044928581165465608) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119859250946186) (lf 927847087293972544) (lf 909830484728037436) (lf 119859250946186)) (node (lf 141300197728441) (lf 9298276001523035996206) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870068535266164902) (lf 1004413778718703654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 1044926382410612748) (lf 3440913) (lf 3440913))) (node (node (lf 56628003282983) (lf 79168327188496) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175328519692063694914) (lf 8855337977568157040698) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 202317723713644) (lf 882810542942093372) (lf 202317723713644) (lf 202317723713644)) (node (lf 3342661) (lf 8117396144929766834212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1098969576328855590) (lf 1105927)) (node (lf 133603213631667) (lf 131948911951900) (lf 133603213631667) (lf 133603213631667)) (node (lf 134155184259268) (lf 738665112055087112) (lf 134155184259268) (lf 134155184259268)) (node (lf 9445854497302812360888) (lf 134148203995224) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892706439) (lf 819750800632234030) (lf 1099005864373551154) (lf 13892706439)) (node (lf 103916399648939) (lf 927851479636181032) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 1004393987374891044) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 8707691939896383438856) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 963880284506996808) (lf 8707755023276515573828) (lf 188431)) (node (lf 1459221259681833026) (lf 900825483422728244) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315742763) (lf 882798991828877354) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 9002857861673805905932) (lf 3227941) (lf 3227941))) (node (node (lf 31338833158153) (lf 900799095143563280) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832722061) (lf 9150485886046581620800) (lf 14832722061) (lf 14832722061)) (node (lf 7852679251) (lf 891820484734795844) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 882795692824231972) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 981874338628845584) (lf 1044936280028676138) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 1135012667535654940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 122604674023432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 1099008066416705644) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187977) (lf 109964249595956) (lf 9002893914660080746552) (lf 1187977)) (node (lf 68723839311931) (lf 1080983764853276712) (lf 68723839311931) (lf 68723839311931)) (node (lf 1597603) (lf 909832139095752740) (lf 1597603) (lf 1597603)) (node (lf 8658067521) (lf 1044943974328483848) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 1135020366734786638) (lf 945864779305205830) (lf 1826959)) (node (lf 113812943986823) (lf 1117010363385823284) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441600868458) (lf 1004406082942500914) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506479) (lf 7748380198661611896868) (lf 3506479) (lf 3506479))) (node (node (lf 102816082649227) (lf 8043645186436697161744) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339913230) (lf 9298276011418640646208) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306159669) (lf 1062957271447494724) (lf 66528306159669) (lf 66528306159669)) (node (lf 3178845) (lf 9002956954059747770404) (lf 3178845) (lf 3178845)))) (node (node (node (lf 5033517067) (lf 107215269134364) (lf 7231952437086679138354) (lf 5033517067)) (node (lf 135802102669491) (lf 1135039055815114780) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 860280996711710732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 9002749773083725561864) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1515671) (lf 981891933365026870) (lf 1044956072177795128) (lf 1515671)) (node (lf 516155) (lf 9150404811357684154414) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 1062972118612672548) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 6789140486433576091660) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 136354475827320) (lf 134155988795480) (lf 1351843)) (node (lf 1477229061188665352) (lf 9298059833138968330294) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7584211023) (lf 882810542673657912) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 6789203550022498926628) (lf 3506491) (lf 3506491))) (node (node (lf 1062952877562298508) (lf 8855401004873196158992) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1843401) (lf 9150666034429723279432) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 1062972120894373958) (lf 2023543) (lf 2023543)) (node (lf 3285391) (lf 1044928583178731558) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1044938478783528998) (lf 1138823)) (node (lf 16174817425) (lf 136347495235612) (lf 16174817425) (lf 16174817425)) (node (lf 16309248211) (lf 1117015867520909402) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950812216) (lf 127558315819090) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1155211) (lf 109962102112296) (lf 891810588660383794) (lf 1155211)) (node (lf 66524279119913) (lf 864793387331960872) (lf 66524279119913) (lf 66524279119913)) (node (lf 778327) (lf 990896930777956364) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 7305712368694143107080) (lf 1056887) (lf 1056887))) (node (node (lf 10478020867438799962124) (lf 981890282822516800) (lf 9002956967253887303740) (lf 10478020867438799962124)) (node (lf 17248559289) (lf 927841584031383604) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803301) (lf 1004423674323501094) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 7305712370893166362636) (lf 3375389) (lf 3375389))) (node (node (lf 100617059360903) (lf 963849490866176016) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 9298086856935755857978) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107241) (lf 1004418178241675324) (lf 132507192107241) (lf 132507192107241)) (node (lf 3260743) (lf 7231970443788607258660) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 109964249595939) (lf 1062977066549215270) (lf 4764803079)) (node (lf 133053390676130) (lf 1135007169977434140) (lf 133053390676130) (lf 133053390676130)) (node (lf 48934106587159) (lf 860285394489851912) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410180968632) (lf 127558315901020) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9346855575561) (lf 927837191689322542) (lf 7453331383668640809016) (lf 9346855575561)) (node (lf 102816351084699) (lf 1117002666804314152) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 860285396368900132) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 7453331357280361742344) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 1080973869248479267) (lf 945863679793578052) (lf 1319063)) (node (lf 1459221259480481796) (lf 1116998268757737524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 105014769680426) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 9002956940865608237068) (lf 3162407) (lf 3162407))) (node (node (lf 1333096278779002888) (lf 1080943082922737680) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1613965) (lf 8855365002464456196160) (lf 1613965) (lf 1613965)) (node (lf 7718199347) (lf 1004413780731969604) (lf 7718199347) (lf 7718199347)) (node (lf 3227987) (lf 7453376408669798318116) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740205138888510980100) (lf 123158389719056) (lf 1044938479051964458) (lf 9740205138888510980100)) (node (lf 1499191) (lf 1117002666804314140) (lf 1499191) (lf 1499191)) (node (lf 189124053770312) (lf 127558315212808) (lf 189124053770312) (lf 189124053770312)) (node (lf 68727732084845) (lf 6936606350433440595976) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570256915) (lf 15033720884) (lf 9002902921859335503928) (lf 5570256915)) (node (lf 35738221977629) (lf 138553498501160) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693637) (lf 945846088077295652) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 1044946173351772168) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 123159665205334) (lf 1098987168514900038) (lf 4362346525)) (node (lf 127007486173319) (lf 138553498501172) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980484331) (lf 1004411580500721714) (lf 16980484331) (lf 16980484331)) (node (lf 3277107) (lf 8707610890496253411364) (lf 3277107) (lf 3277107))) (node (node (lf 1400973) (lf 9298023783451228373008) (lf 1400973) (lf 1400973)) (node (lf 16040714439) (lf 9150512912042392404040) (lf 16040714439) (lf 16040714439)) (node (lf 68727329300533) (lf 1099000917779185732) (lf 68727329300533) (lf 68727329300533)) (node (lf 3318163) (lf 1098968476817227812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 119857706909724) (lf 8117396152626348228658) (lf 13624254603)) (node (lf 100617327796375) (lf 123156979630120) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1004403881369075724) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 6936723444023752441864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1515657) (lf 1116992774085738550) (lf 1099005864776204344) (lf 1515657)) (node (lf 1564859) (lf 1008911881324724270) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 860280998456541222) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 7453223273088327909388) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 1135039058432458864) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1008926175512969270) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 1004418177973239864) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 7748434241857140441124) (lf 3375425) (lf 3375425))) (node (node (lf 11142328850567594852366) (lf 1080987065535823888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843345) (lf 1008923978100293710) (lf 1843345) (lf 1843345)) (node (lf 7986798679) (lf 1004418179181199434) (lf 7986798679) (lf 7986798679)) (node (lf 3457393) (lf 6936777503711955402790) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 8117450189224807006246) (lf 1597579)) (node (lf 32439150206995) (lf 1116988373152940060) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810643) (lf 1135043460572610680) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 120959097602136) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154255887) (lf 15032713251) (lf 9002920932959310135346) (lf 3154255887)) (node (lf 16711622839) (lf 900825483422728232) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 127552744841228) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 6936804508817045258248) (lf 1007727) (lf 1007727))) (node (node (lf 10478164998020038606860) (lf 123158187761728) (lf 1098981670956761148) (lf 10478164998020038606860)) (node (lf 581699) (lf 1116992771199516724) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 1062940778773078054) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490077) (lf 7231952416195958210572) (lf 3490077) (lf 3490077))) (node (node (lf 819750800901554310) (lf 1116971880478474256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772377291) (lf 1135030263882940474) (lf 15772377291) (lf 15772377291)) (node (lf 16175177961) (lf 1004423675799896124) (lf 16175177961) (lf 16175177961)) (node (lf 3162443) (lf 846766895805202468) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 89619861766160) (lf 1044932981493743658) (lf 11208302727)) (node (lf 33538661834789) (lf 123157785034780) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 882810539452432392) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 1099000919389798492) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 123158389964846) (lf 1044938479991488568) (lf 1224996691971784716)) (node (lf 7010609527555859234970) (lf 123159127375912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 860290893927120932) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 8707709954294892953608) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 1117002671837872200) (lf 1062957271447437380) (lf 1269911)) (node (lf 47834058006599) (lf 1080973869248479284) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 127556168007722) (lf 16846250187) (lf 16846250187)) (node (lf 3506473) (lf 1099005861823414284) (lf 3506473) (lf 3506473))) (node (node (lf 10994736881380318601250) (lf 1008906381753237520) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15906611397) (lf 9298122889031309770816) (lf 15906611397) (lf 15906611397)) (node (lf 16443662515) (lf 107758515585092) (lf 16443662515) (lf 16443662515)) (node (lf 3211609) (lf 8707755005684329529380) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9731907719) (lf 10939072540) (lf 9002893906963499352106) (lf 9731907719)) (node (lf 31339772698647) (lf 1080977167783411740) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961242) (lf 1098953083654496264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 6567779555349635563528) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 8707773031077955321912) (lf 5838921751)) (node (lf 11658900736126696718364) (lf 819750793317351470) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6778560549) (lf 122606553071652) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 1062924286098604040) (lf 17249018097) (lf 17249018097))) (node (node (lf 1843361) (lf 123159933378650) (lf 990902974870650954) (lf 1843361)) (node (lf 8486430125394151096454) (lf 7084387493895012302902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974509) (lf 122607492595762) (lf 1974509) (lf 1974509)) (node (lf 3408183) (lf 7231889378995314442276) (lf 3408183) (lf 3408183))) (node (node (lf 12684976269) (lf 9298059812248247402512) (lf 12684976269) (lf 12684976269)) (node (lf 1695945) (lf 8855401035659521736776) (lf 1695945) (lf 1695945)) (node (lf 139104933028083) (lf 1004418178912763974) (lf 139104933028083) (lf 139104933028083)) (node (lf 3260771) (lf 1099005863434027044) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13624369291) (lf 131952334995484) (lf 7231970451485188653106) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 105557411659816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 191323345494044) (lf 882782499154460684) (lf 191323345494044) (lf 191323345494044)) (node (lf 141304224522429) (lf 1044926382142177288) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1946378259) (lf 900827140340645946) (lf 8117450201319434911804) (lf 1946378259)) (node (lf 35738222010401) (lf 9298059828740921819182) (lf 35738222010401) (lf 35738222010401)) (node (lf 16577798375) (lf 1004403883113906214) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 9002749775282748817420) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927599102173218) (lf 837748699420655632) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15638012101) (lf 9150666024534118629430) (lf 15638012101) (lf 15638012101)) (node (lf 16040943823) (lf 1004423675531460664) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 8707664933691781955620) (lf 3506497) (lf 3506497))) (node (node (lf 16040452267) (lf 9298239956233342550032) (lf 16040452267) (lf 16040452267)) (node (lf 16175079569) (lf 8855419053356566134862) (lf 16175079569) (lf 16175079569)) (node (lf 16712130775) (lf 990902975072010314) (lf 16712130775) (lf 16712130775)) (node (lf 3178869) (lf 801731999043043366) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 6936804525309719674918) (lf 155653)) (node (lf 8781505959233624260750) (lf 105557411561500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026183699) (lf 1008926177660452950) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 1062972121162809418) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559941) (lf 138551552344092) (lf 7305793456577180106802) (lf 15944059559941)) (node (lf 31339772813353) (lf 131948911951912) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 909804096918732812) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 6936741458422261956616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 1116999922454822970) (lf 1044943977818144828) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 1080987067549089838) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 1004410480183771174) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 7453232280287582666764) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 1080943082922541072) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9150449853951027707962) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1062972119954849848) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227973) (lf 7453313358275015016484) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 8707773021182350671910) (lf 2483134469)) (node (lf 92487031319406406334308386) (lf 109955995041820) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1810629) (lf 630578720997998600) (lf 1810629) (lf 1810629)) (node (lf 136905641238713) (lf 129749620613208) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745222795) (lf 138549404860456) (lf 1044956071775141938) (lf 11745222795)) (node (lf 94902964506261946789871642) (lf 1080969471201902632) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 1099000914021089292) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 828737104132898824) (lf 2105595) (lf 2105595))) (node (node (lf 516129) (lf 1116999922857476160) (lf 7748524331441874059332) (lf 516129)) (node (lf 1663171) (lf 1080966172666970164) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449416) (lf 1004400584847409194) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522847) (lf 8707691942095406694412) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174565) (lf 819734300642934800) (lf 31338833174565) (lf 31338833174565)) (node (lf 1941707) (lf 8043681241621995257920) (lf 1941707) (lf 1941707)) (node (lf 2105585) (lf 1098983325056270396) (lf 2105585) (lf 2105585)) (node (lf 3342667) (lf 7305793448880598712356) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355901063) (lf 878307490117713936) (lf 7453313361573549899818) (lf 13355901063)) (node (lf 64325255864357) (lf 123158187737116) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 945830694914506760) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 134155988795487) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731940489) (lf 100060054863924) (lf 882806687940509752) (lf 9731940489)) (node (lf 1548349) (lf 1117010363385823272) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1004410480049553444) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 9002893888271801679880) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 123159128334414) (lf 9003074065242245660740) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 1117005965339246644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930667) (lf 860288695843356722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326251) (lf 7231871364596804927524) (lf 3326251) (lf 3326251))) (node (node (lf 15772016811) (lf 7379562399781945344016) (lf 15772016811) (lf 15772016811)) (node (lf 43435743043599) (lf 1135030264285593664) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 127556502937668) (lf 16309182643) (lf 16309182643)) (node (lf 3473755) (lf 8707773020082839044132) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1812045835) (lf 107214597963804) (lf 1098971775352111146) (lf 1812045835)) (node (lf 93696104730989123407757334) (lf 136354475212828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 860278797688422412) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419772) (lf 738665111585325064) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 963870386754863158) (lf 127555697573944) (lf 14429642887)) (node (lf 138551351550138) (lf 6863008546213539004462) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443613413) (lf 127554355453988) (lf 16443613413) (lf 16443613413)) (node (lf 17248821441) (lf 6125057699778824273932) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 131956429054064) (lf 1062970465587003480) (lf 319523)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1099000916571226162) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 8117333094534983532580) (lf 3359035) (lf 3359035))) (node (node (lf 1941693) (lf 9298086833846011674640) (lf 1941693) (lf 1941693)) (node (lf 13893181585) (lf 1080987069293920328) (lf 13893181585) (lf 13893181585)) (node (lf 16712114405) (lf 127556637155398) (lf 16712114405) (lf 16712114405)) (node (lf 3260781) (lf 7231889380094826070054) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 8707691956389057855526) (lf 155659)) (node (lf 1581201) (lf 119852807553052) (lf 1581201) (lf 1581201)) (node (lf 12470512453668770955282) (lf 1135030265761988694) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 990907373118521426) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1206980094371930116) (lf 102265520603176) (lf 8707746006181656166450) (lf 1206980094371930116)) (node (lf 66524279136297) (lf 900819985864507432) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980386013) (lf 105012756414476) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 6789203534629336137736) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537319477261) (lf 927848738507571264) (lf 1044946176841433148) (lf 33537319477261)) (node (lf 12953559201) (lf 837769590141796404) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803303) (lf 1004418176765280294) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 9002758782482003574796) (lf 3457297) (lf 3457297))) (node (node (lf 30239724199943) (lf 864770297587630096) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175256455500754599946) (lf 9298059835337991585850) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200723052) (lf 882808887433527356) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162439) (lf 1044936279626022948) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1044956070969835558) (lf 1006706695)) (node (lf 102266796662946) (lf 136347495333916) (lf 102266796662946) (lf 102266796662946)) (node (lf 1761367) (lf 1004392885984198664) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 134155384815704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892968591) (lf 837765199141748782) (lf 9003074055346641010738) (lf 13892968591)) (node (lf 103916399648923) (lf 981894675969933352) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 860280998322323492) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 9002839845076273135624) (lf 2105535) (lf 2105535))) (node (node (lf 778255) (lf 981894683016511560) (lf 9002902928456405270596) (lf 778255)) (node (lf 1459205866317692932) (lf 927847081589604404) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8255266859) (lf 1004410480452206634) (lf 8255266859) (lf 8255266859)) (node (lf 3260709) (lf 1044942875085275148) (lf 3260709) (lf 3260709))) (node (node (lf 1333096278779019300) (lf 963849490866274320) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 15906463885) (lf 9298059838636526469184) (lf 15906463885) (lf 15906463885)) (node (lf 7852679219) (lf 1004411581708681284) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 1044942876695887908) (lf 3490127) (lf 3490127)))) (node (node (node (lf 22541129293831) (lf 981891930814890000) (lf 8707691958588081111082) (lf 22541129293831)) (node (lf 11363716799950966136882) (lf 927851479636181020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526426882121) (lf 1004423672310235144) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846119099) (lf 6051162634893771505672) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319057) (lf 113262784528436) (lf 7453376419664914595896) (lf 1319057)) (node (lf 33539064504349) (lf 1135026961187029032) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 909817291058266148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 8707754990291166740488) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 981902377450422358) (lf 990900775847395398) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 123159932780596) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517284) (lf 882810542271004722) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522863) (lf 747687704002871332) (lf 3522863) (lf 3522863))) (node (node (lf 8633913991695749628042) (lf 1008911879311458320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 8043708267617806041160) (lf 13893198023) (lf 13893198023)) (node (lf 68727329415221) (lf 1062972120760156228) (lf 68727329415221) (lf 68727329415221)) (node (lf 3244381) (lf 990882084149723172) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9597722763) (lf 109962102112284) (lf 7305739413381651562546) (lf 9597722763)) (node (lf 101717107859607) (lf 1135043453861691420) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 860285394758287372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 6272640657369000624136) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416376969) (lf 123157517459510) (lf 8707854095871248138296) (lf 12416376969)) (node (lf 516151) (lf 7084387489496965791790) (lf 516151) (lf 516151)) (node (lf 9003074085041038983332) (lf 1098983323445657636) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3219847) (lf 6936714439023520940044) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 138553498820732) (lf 1062977070173093980) (lf 1368227)) (node (lf 1477229061188648968) (lf 1008919578443104310) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7584210991) (lf 882806688410271800) (lf 7584210991) (lf 7584210991)) (node (lf 3522875) (lf 6936777502612443775012) (lf 3522875) (lf 3522875))) (node (node (lf 1433647) (lf 1008926172962832400) (lf 1433647) (lf 1433647)) (node (lf 1974473) (lf 9298239987019668127816) (lf 1974473) (lf 1974473)) (node (lf 8121147479) (lf 1098987168514957382) (lf 8121147479) (lf 8121147479)) (node (lf 3375473) (lf 8707628905994274553894) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 8707709970787567370278) (lf 1335431)) (node (lf 131954281660560) (lf 138546786926620) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 1135030266030424154) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872496543863466033208) (lf 1062964968028889170) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1187981) (lf 109964249595944) (lf 1044943977147056178) (lf 1187981)) (node (lf 66524816023593) (lf 900822184887795752) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 990868890211549196) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 801715506368626696) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875817996) (lf 981891934036115520) (lf 990895278289256508) (lf 10478164982626875817996)) (node (lf 9445602264933595545760) (lf 963870381587218484) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789388489) (lf 127556167974950) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391773) (lf 1044932979480477708) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 981863889644093456) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 1008923976758116410) (lf 14698537163) (lf 14698537163)) (node (lf 16175194345) (lf 105015977639996) (lf 16175194345) (lf 16175194345)) (node (lf 3342663) (lf 7305757420083579682852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 131952334995523) (lf 1099005863568244774) (lf 4765048839)) (node (lf 33538930286643) (lf 864793387331960860) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426915254343) (lf 1004400582565707784) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 1062970465587028060) (lf 2056315) (lf 2056315))) (node (node (lf 18143082815497) (lf 963865988708352046) (lf 7748479288848530505784) (lf 18143082815497)) (node (lf 138001260109995) (lf 1135017065582231592) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1004400584444756004) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 846751502642413576) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 1080973872671359048) (lf 9002956971651933814852) (lf 1319055)) (node (lf 1646789) (lf 1135012667535654964) (lf 1646789) (lf 1646789)) (node (lf 15906726059) (lf 122606955724842) (lf 15906726059) (lf 15906726059)) (node (lf 3375401) (lf 990868890010189836) (lf 3375401) (lf 3375401))) (node (node (lf 1400875) (lf 1116971880478572560) (lf 1400875) (lf 1400875)) (node (lf 1941725) (lf 9150512907644345892928) (lf 1941725) (lf 1941725)) (node (lf 16577896691) (lf 945863686705791044) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 7748524313849688014884) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79791760605864921497911300) (lf 1080953530431176720) (lf 7305793452179133595690) (lf 79791760605864921497911300)) (node (lf 31339772796967) (lf 1135017065582231580) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1062924286098661384) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 7231754255613330292744) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5570453523) (lf 15033983028) (lf 7748542339243313807416) (lf 5570453523)) (node (lf 68723839311925) (lf 1117024657037197352) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693605) (lf 1004418176631062564) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 945830694444744712) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346513) (lf 1117010368419266646) (lf 1044956073117319238) (lf 4362346513)) (node (lf 127008023044231) (lf 1117024657037197364) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484331) (lf 1004413779524010034) (lf 16980484331) (lf 16980484331)) (node (lf 3375413) (lf 9002758795676143108132) (lf 3375413) (lf 3375413))) (node (node (lf 1941675) (lf 1008916277358034960) (lf 1941675) (lf 1941675)) (node (lf 13893165199) (lf 9298086864632337252424) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681444) (lf 909835982755938374) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3514795) (lf 1044956070835617828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11476787339) (lf 119859854393372) (lf 1044936280565547058) (lf 11476787339)) (node (lf 135801968418983) (lf 1135002771930857512) (lf 135801968418983) (lf 135801968418983)) (node (lf 191323345494106) (lf 860290892316508172) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304224719069) (lf 7231871349203642138632) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416458889) (lf 1135007172595253302) (lf 9003074058645175894072) (lf 12416458889)) (node (lf 1564855) (lf 1008916279371300910) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 860285396503117862) (lf 7986798631) (lf 7986798631)) (node (lf 3293443) (lf 7748371178268217606156) (lf 3293443) (lf 3293443))) (node (node (lf 29139809902597) (lf 1135043458626453624) (lf 29139809902597) (lf 29139809902597)) (node (lf 15638012103) (lf 1080987068085960758) (lf 15638012103) (lf 15638012103)) (node (lf 16175194347) (lf 101160975851576) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 801730899531415588) (lf 3408193) (lf 3408193))) (node (node (lf 11142328850567594819598) (lf 1117015862554853392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1974417) (lf 8855401038958056620110) (lf 1974417) (lf 1974417)) (node (lf 7986667575) (lf 111063492919370) (lf 7986667575) (lf 7986667575)) (node (lf 3482023) (lf 7231925408891845099558) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 106663500660870) (lf 3506557) (lf 1044942876830105638) (lf 106663500660870)) (node (lf 63225878454323) (lf 1135002771930857500) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443400389) (lf 9298276037806919712880) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554745) (lf 15570821208) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301739535) (lf 15033720872) (lf 9002956961756329164850) (lf 5301739535)) (node (lf 16711688377) (lf 927847081589604392) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 127558315245580) (lf 1827023) (lf 1827023)) (node (lf 1007679) (lf 7231952413996934955016) (lf 1007679) (lf 1007679))) (node (node (lf 10478164998020239958028) (lf 123158390112320) (lf 1044956072446230588) (lf 10478164998020239958028)) (node (lf 614467) (lf 1135007169977434164) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 1062972118746890278) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522845) (lf 7305739392490930634764) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981531652258) (lf 1134986279256391696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698504331) (lf 9298239979323086733370) (lf 14698504331) (lf 14698504331)) (node (lf 16175177961) (lf 127556168155196) (lf 16175177961) (lf 16175177961)) (node (lf 3195211) (lf 8117414159328276348964) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355786375) (lf 107212047810576) (lf 9002812842170206535722) (lf 13355786375)) (node (lf 64325524299827) (lf 1080966172666970140) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 882780300131205128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 129757942898796) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784712) (lf 1080959579020197934) (lf 8707709980683172020280) (lf 1224996691971784712)) (node (lf 9224227824150620029098) (lf 1117005965339246632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 846766896274964516) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 9002857859474782650376) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 1135017065582231587) (lf 1098986069003272260) (lf 1269903)) (node (lf 47834057990151) (lf 1117002666804314164) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 127558315491370) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 6272640672762163413028) (lf 3162411) (lf 3162411))) (node (node (lf 10994736874783047434250) (lf 7084387473004291375120) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906414733) (lf 1008926176184057920) (lf 15906414733) (lf 15906414733)) (node (lf 16577880275) (lf 122608700555332) (lf 16577880275) (lf 16577880275)) (node (lf 3277145) (lf 9002902910864219226148) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490004103) (lf 95668450738204) (lf 1044943976610185258) (lf 13490004103)) (node (lf 65424767508519) (lf 1135020364117164060) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357895706) (lf 1099000913752653832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 6789140484234552836104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237127) (lf 878304194132918326) (lf 945857082723811384) (lf 1237127)) (node (lf 12953559227) (lf 837765192095268910) (lf 12953559227) (lf 12953559227)) (node (lf 15906709733) (lf 990896932388569124) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 1098953083654438920) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813457) (lf 123159933640794) (lf 1098989367538155594) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 7379562420672666271798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 990889780932476978) (lf 16980484325) (lf 16980484325)) (node (lf 3424567) (lf 7305676355290286866468) (lf 3424567) (lf 3424567))) (node (node (lf 1548453) (lf 7896134284241535614992) (lf 1548453) (lf 1548453)) (node (lf 1843407) (lf 9298122893429356281928) (lf 1843407) (lf 1843407)) (node (lf 16712114419) (lf 108858027212870) (lf 16712114419) (lf 16712114419)) (node (lf 3309923) (lf 9003074047650059616292) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624500363) (lf 136352529055772) (lf 846774592386596914) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 109955995041832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1004410478438940684) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527069) (lf 8707610875103090622472) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 1044942878306500668) (lf 3959660571)) (node (lf 70922862567481) (lf 7896134300734210031662) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638257863) (lf 860290894061338662) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 6272640659568023879692) (lf 3293449) (lf 3293449))) (node (node (lf 10773348921001831055364) (lf 864770297587531792) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490495625) (lf 7379562422871689527354) (lf 13490495625) (lf 13490495625)) (node (lf 16040943791) (lf 127556168122424) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 9002812838871671652388) (lf 3522881) (lf 3522881))) (node (node (lf 11745419407) (lf 95660598951964) (lf 11745419407) (lf 11745419407)) (node (lf 1080987069697294480) (lf 1080987069696573518) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712130743) (lf 1004423676739420234) (lf 16712130743) (lf 16712130743)) (node (lf 3228021) (lf 8117369124431514189862) (lf 3228021) (lf 3228021)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 7231952430489609371686) (lf 286725)) (node (lf 1581231) (lf 109955994943516) (lf 1581231) (lf 1581231)) (node (lf 12470512453668972421186) (lf 9298140915524447191126) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 1098989367538212938) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206973497100812292) (lf 95668450738216) (lf 7748515314347014651954) (lf 1206973497100812292)) (node (lf 66524279136309) (lf 136347495333928) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 945860934504169484) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131196) (lf 7231889363602151653384) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111115) (lf 1135009371618508858) (lf 8707755018878469062716) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 1117015864568119342) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1004411579695415334) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 747674509863337996) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 1116971880478375952) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 9298023806540972556346) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1098979471933562936) (lf 1974385) (lf 1974385)) (node (lf 3260741) (lf 7748461263454904713252) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 127554489614374) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 113254932578332) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007261) (lf 1004379691844468744) (lf 2007261) (lf 2007261)) (node (lf 141303956185273) (lf 129757338239064) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892706443) (lf 95668450787374) (lf 9003001997752602951730) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 1116998268757737512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 860278799299035172) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 8117396129536604045320) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 1135012670153392192) (lf 891820484265033796) (lf 778273)) (node (lf 1728707) (lf 1116994970222805044) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1004403883382341674) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 9002839847275296391180) (lf 3178789) (lf 3178789))) (node (node (lf 22542605918217) (lf 837748699420852240) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663117) (lf 1008916280579260480) (lf 1663117) (lf 1663117)) (node (lf 1990771) (lf 1098981670956818492) (lf 1990771) (lf 1990771)) (node (lf 3359055) (lf 7453367401470543560740) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 900827137522073616) (lf 7748461266753439596586) (lf 13356032135)) (node (lf 64325524299813) (lf 1080969471201902620) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553951382) (lf 1004418174752014344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 134155989672052) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940489) (lf 102265520603188) (lf 1044942878038065208) (lf 9731940489)) (node (lf 35738222026805) (lf 1135024762163740712) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 891802892548751396) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 891787498916200456) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826967) (lf 1080977171206242382) (lf 909835982286176326) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 1135020364117164084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 1004403883919212594) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359023) (lf 7305658340891777351716) (lf 3359023) (lf 3359023))) (node (node (lf 12550758539) (lf 7600923328666862616592) (lf 12550758539) (lf 12550758539)) (node (lf 12322848423038629232654) (lf 9150666030031676768320) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224480056519836713138) (lf 127558315704388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490139) (lf 945846087607533604) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2885787659) (lf 102265520603164) (lf 1099005863836680234) (lf 2885787659)) (node (lf 101717107957927) (lf 138553498501148) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 747674510333100044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 1044925282630533128) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 963877534855512118) (lf 1062950674377670712) (lf 14429905047)) (node (lf 1564735) (lf 7379517380278345973806) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 127558315442212) (lf 16443547845) (lf 16443547845)) (node (lf 9482761497348356702400) (lf 6272631652368769122316) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 352291) (lf 131956429316208) (lf 1098999263142838360) (lf 352291)) (node (lf 48933166964745) (lf 1008916279908171830) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211051) (lf 860290895269298232) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 1044928583044513828) (lf 3391803) (lf 3391803))) (node (node (lf 1941645) (lf 8043744265628499492880) (lf 1941645) (lf 1941645)) (node (lf 16175079631) (lf 1117015866312949832) (lf 16175079631) (lf 16175079631)) (node (lf 16980549861) (lf 127558315720774) (lf 16980549861) (lf 16980549861)) (node (lf 3309933) (lf 7453250308979743342630) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 9002839861568947552294) (lf 548883)) (node (lf 1974465) (lf 15032713244) (lf 1974465) (lf 1974465)) (node (lf 14698602707) (lf 9150666042126304673878) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515480) (lf 127557443248210) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 9731940491) (lf 105564055535656) (lf 9002893911361545863218) (lf 9731940491)) (node (lf 35737953542185) (lf 123157516566568) (lf 35737953542185) (lf 35737953542185)) (node (lf 2072797) (lf 76972190007308) (lf 2072797) (lf 2072797)) (node (lf 9445872510601273245884) (lf 6936777487219280986120) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384602653) (lf 963875884313002048) (lf 945859281747066940) (lf 51131384602653)) (node (lf 17248559293) (lf 864791188308672564) (lf 17248559293) (lf 17248559293)) (node (lf 132506789404873) (lf 91265841168422) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490065) (lf 6789203536828359393292) (lf 3490065) (lf 3490065))) (node (node (lf 56628003266567) (lf 900799095143464976) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328513094792527882) (lf 7896134307331279798330) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202318730371182) (lf 1004410481660166204) (lf 202318730371182) (lf 202318730371182)) (node (lf 3211591) (lf 8707691955289546227748) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 13086654499) (lf 8707854085975643488294) (lf 1543577607)) (node (lf 1089973376620322978) (lf 138546787024924) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587207) (lf 860278797419986952) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521933496) (lf 127558114336860) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7600842263877932630150) (lf 864786796906020910) (lf 7231970454783723536440) (lf 7600842263877932630150)) (node (lf 138001394393267) (lf 123158724673576) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 765702102982148132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 7231970428395444469768) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 123158725419080) (lf 909834882774548548) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 123158187737140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181262891) (lf 1004411579963850794) (lf 7181262891) (lf 7181262891)) (node (lf 3309861) (lf 1044943974596919308) (lf 3309861) (lf 3309861))) (node (node (lf 1333088032240467976) (lf 981863889644191760) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1810629) (lf 7896134310629814681664) (lf 1810629) (lf 1810629)) (node (lf 7986896947) (lf 909834889686761540) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 8707745998485074772004) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541129293829) (lf 123156242235408) (lf 9002839863767970807850) (lf 22541129293829)) (node (lf 11363716799950764785700) (lf 123158724673564) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 189121973370952) (lf 127556167729160) (lf 189121973370952) (lf 189121973370952)) (node (lf 9298289549712696230074) (lf 6124949611188743929864) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422740499) (lf 117660831105076) (lf 891813887195267128) (lf 3422740499)) (node (lf 68723570860085) (lf 131956428636200) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 1004413778584485924) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 9002902895471056437256) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 981902379597906006) (lf 127556637098054) (lf 1318945)) (node (lf 118210990497927) (lf 131956428636212) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639378441600868452) (lf 882803389875388466) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162419) (lf 8117315080136474017828) (lf 3162419) (lf 3162419))) (node (node (lf 1400997) (lf 8855301925681393827856) (lf 1400997) (lf 1400997)) (node (lf 16040714443) (lf 1008919579651063880) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867061) (lf 1098986074036666436) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277149) (lf 127554355396644) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10403029131) (lf 109964249595932) (lf 7748461271151486107698) (lf 10403029131)) (node (lf 135802102669479) (lf 837765192095219752) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 860288693293219852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 6567788562548890320904) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319049) (lf 123158390030390) (lf 9003002001051137835064) (lf 1319049)) (node (lf 516143) (lf 7379535394676855488558) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1098968476817285156) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 7231862344203410636812) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 138553499082876) (lf 1099005867192123484) (lf 1400995)) (node (lf 13490512069) (lf 1008923976489680950) (lf 13490512069) (lf 13490512069)) (node (lf 7449960527) (lf 1004410481391730744) (lf 7449960527) (lf 7449960527)) (node (lf 3277117) (lf 7231925407792333471780) (lf 3277117) (lf 3277117))) (node (node (lf 25841409253391) (lf 8855419019271705673744) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646737) (lf 9298276015816687157320) (lf 1646737) (lf 1646737)) (node (lf 8121147447) (lf 1099000917913403462) (lf 8121147447) (lf 8121147447)) (node (lf 3408241) (lf 9002776811174164250662) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 9002857875967457067046) (lf 1597575)) (node (lf 1466419) (lf 900815587817930780) (lf 1466419) (lf 1466419)) (node (lf 14832787653) (lf 1117024664016584816) (lf 14832787653) (lf 14832787653)) (node (lf 13872528070710259286072) (lf 1062972121699680338) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1171471) (lf 113260637044776) (lf 9002902918560800620594) (lf 1171471)) (node (lf 12953526455) (lf 123157785034792) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 1004423672578670604) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 1044932979212042248) (lf 1056863) (lf 1056863))) (node (node (lf 10478164998020239958042) (lf 123158187737123) (lf 127555966009404) (lf 10478164998020239958042)) (node (lf 1597507) (lf 123157516566580) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 127558315458598) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440925) (lf 9002812825677532119052) (lf 3440925) (lf 3440925))) (node (node (lf 127005338427527) (lf 123154966315024) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772278987) (lf 1080987068354396218) (lf 15772278987) (lf 15772278987)) (node (lf 16175194345) (lf 122608163684412) (lf 16175194345) (lf 16175194345)) (node (lf 3424585) (lf 7453331372673524531236) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 89619861569552) (lf 9003074048749571244070) (lf 9597689991)) (node (lf 31339638579237) (lf 900822184887795740) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 860290892048072712) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615707) (lf 1062972122370768988) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035172900632860393480) (lf 981880387217866798) (lf 846777890921480248) (lf 10035172900632860393480)) (node (lf 138001260109979) (lf 963883575726948392) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 860288694903832612) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 8117414143935113560072) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 1080973869248479299) (lf 990899676335767620) (lf 1564833)) (node (lf 1876165) (lf 927851479636181044) (lf 1876165) (lf 1876165)) (node (lf 16040943819) (lf 990885382885965866) (lf 16040943819) (lf 16040943819)) (node (lf 3424553) (lf 127552744783884) (lf 3424553) (lf 3424553))) (node (node (lf 58827831894059) (lf 1134986279256490000) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810573) (lf 1008923977160769600) (lf 1810573) (lf 1810573)) (node (lf 16846332147) (lf 945863680263340100) (lf 16846332147) (lf 16846332147)) (node (lf 3424599) (lf 891802892078989348) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205152082650513412) (lf 1116982327450206224) (lf 7453367404769078444074) (lf 9740205152082650513412)) (node (lf 31339772796951) (lf 963883575726948380) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278219) (lf 1062972116733624328) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558125) (lf 1044912088490803208) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1237015) (lf 131952334995508) (lf 909828285704781880) (lf 1237015)) (node (lf 68723839311901) (lf 1135039055815114792) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 105014367027236) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 990866690986934280) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319057) (lf 1135024764781297750) (lf 1099005865715728454) (lf 1319057)) (node (lf 8486466157489772093634) (lf 1135039055815114804) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941739) (lf 1004418177570586674) (lf 1941739) (lf 1941739)) (node (lf 3424565) (lf 6789167521225479897124) (lf 3424565) (lf 3424565))) (node (node (lf 12684976293) (lf 8855337954478412857360) (lf 12684976293) (lf 12684976293)) (node (lf 16040714383) (lf 8043744296414825070664) (lf 16040714383) (lf 16040714383)) (node (lf 13724918087124272316468) (lf 1004413780866187334) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3162467) (lf 9003001990056021557284) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13624270987) (lf 15033720860) (lf 8707691962986127622194) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 100059182432296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 191321265094684) (lf 846753702135431180) (lf 191321265094684) (lf 191321265094684)) (node (lf 141304224719037) (lf 7305658325498614562824) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101165808402568) (lf 864793393975787578) (lf 7305793462074738245692) (lf 101165808402568)) (node (lf 1564847) (lf 8855337970971087274030) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1004400584578973734) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 738667310608580620) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 79167521783824) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512009) (lf 1117015865104990262) (lf 13490512009) (lf 13490512009)) (node (lf 16175194343) (lf 105015709204536) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 8117369123332002562084) (lf 3440961) (lf 3440961))) (node (node (lf 11745452199) (lf 1135030261064368144) (lf 11745452199) (lf 11745452199)) (node (lf 16175079625) (lf 9298122896727891165262) (lf 16175079625) (lf 16175079625)) (node (lf 16712130803) (lf 111057050468426) (lf 16712130803) (lf 16712130803)) (node (lf 3506545) (lf 7453286337776762372134) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 872488965) (lf 3539325) (lf 8707745999584586399782) (lf 872488965)) (node (lf 32439284424723) (lf 100059182432284) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728709) (lf 107764958093380) (lf 1728709) (lf 1728709)) (node (lf 136905775456441) (lf 15570034776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301985295) (lf 15032934440) (lf 990889780731117618) (lf 5301985295)) (node (lf 136352328261814) (lf 963875879145439272) (lf 136352328261814) (lf 136352328261814)) (node (lf 17248821409) (lf 1062954524816015372) (lf 17248821409) (lf 17248821409)) (node (lf 974959) (lf 7305739390291907379208) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 1080969474624847936) (lf 9003002003250161090620) (lf 270363)) (node (lf 680003) (lf 864793387331960884) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 1098983323579875366) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359007) (lf 7748461250260765179916) (lf 3359007) (lf 3359007))) (node (node (lf 1035923583015338118) (lf 783705503489703952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 9298276008120105762874) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 127558315638844) (lf 1974509) (lf 1974509)) (node (lf 3244363) (lf 1044938478649311268) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 819744752043212816) (lf 6936804527508742930474) (lf 11208351879)) (node (lf 64324987412517) (lf 1116994970222805020) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 1004410478170505224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 129757942218847) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971768328) (lf 1116988376039227438) (lf 9002857885863061717048) (lf 1224996691971768328)) (node (lf 9224227824150620029082) (lf 1135020364117164072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 1004406082002976804) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 8117450172732132589576) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 1135017068199903304) (lf 1044956072983101508) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 1135017065582231604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 1062942977796333610) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 6567788577942053109796) (lf 3244331) (lf 3244331))) (node (node (lf 10994736881380117200906) (lf 8043618164838932889616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062970471896088716) (lf 8855419045659984740416) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243)) (node (lf 3359067) (lf 7748542328248197529636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490069641) (lf 10939170844) (lf 9002902914162754109482) (lf 13490069641)) (node (lf 65424767508503) (lf 123159664312348) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003407855819) (lf 860277698176778252) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 6936714436824497684488) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1499287) (lf 864791194952532022) (lf 1044950574619574328) (lf 1499287)) (node (lf 139101174472891) (lf 123156979679278) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443580645) (lf 990882084351082532) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 1044956068956569608) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075617) (lf 1080983768276009050) (lf 1044956073385754698) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 1008911881861595190) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 127556168073266) (lf 16980484325) (lf 16980484325)) (node (lf 3473719) (lf 7453250307880231714852) (lf 3473719) (lf 3473719))) (node (node (lf 1351821) (lf 8043708236831480463376) (lf 1351821) (lf 1351821)) (node (lf 1974479) (lf 1008926176720928840) (lf 1974479) (lf 1974479)) (node (lf 16980549875) (lf 122608834773062) (lf 16980549875) (lf 16980549875)) (node (lf 3342691) (lf 6567806593440074252326) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7453250302387237781643) (lf 138546786885660) (lf 8117414167024857743410) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 113254932578344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 891789698409218060) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527037) (lf 9002758780282980319240) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107144219) (lf 123157785894970) (lf 9002893916859104002108) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 1008919577906233390) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 1004406082137194534) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 6567788564747913576460) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 927820693310242832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 8043645209526441345082) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 127558315606072) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 6936804524210208047140) (lf 3547567) (lf 3547567))) (node (node (lf 16040452263) (lf 3489988636) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1117015866715603022) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 127556906377290) (lf 16577880279) (lf 16577880279)) (node (lf 3277173) (lf 1044932981225308198) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p35057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b40ce41a382da068a548c16f152108b60b8822c846305c41185289864e10520cdc16d03350d76191835c8897126c225444989361122223c49b088d09de17a827684f70bd413d422f82e208ba119c171046507360b781cc86bf0c8c1af435b86460d6a1abc32306ad0d6619183588887126c22144458936111218ac2f10629128624b84a088df1264237446b893211aa234c49908d111b624c846ca5070c8c944526785364a0a265c4cb24cd4a862749188a35f126c8d751e382e2478a8dfc2f5237d09b60b6826ca53f137c2f4419f8962138c945819ea53b137c28e929b897a17a239bc80d0e6d1d76406875ca53320042eb529783820aea0c1c19d0962060a94ac5d7066220063c48800a527481c39a5291807e4a1c8fc528f8a0e13fc315528d82b603da945c03b008e0e0a944c0470a120d7a943c0a9014a0072198c31906614a1625f801723f14a0e17a85fd01be09ea940c48b094145ee082917aa4db0384936527f82a60b2493ec0fd022d49ee26e85208e3b1dfc38e52798c860af293bc4ff0a4115d62bb8575099949d617a80df04ed202e406880aa4e713fc28e52718d4e1abc342526f8daa1564343526d8936180c1a68448a4d70e0c1e6835ea4d30c9429f84cca4cf12fc00b81a0a4cb125c0ad86d709410afe17982bea4c7056c25052618a56019c25781bd0fbe1d163b88744a4bf496c92ec03b0341496e28385030d8549660e082bc844f05a411352578db20c5237ec7d30df949560ab80f6a4a705b427f819ca33b163c3a3d19d0e8d494604d81f485830bcc160524f85e6190c160524d8d8e173c333523fa47e4912925c16700ce06e2924c5810afa1332923c42f08a149160b38067037d490e1c183d306bd49069209138a2f345e41c1524186ca453a91fd1970e0148f635786a50c6148ee3648666a47303842235237804e0cca91ac2f30b6e16ec15e523382ce01ac0df433389a60cca375c4d30a560c640b38067004e1baa3c4c7d30f1148c6098813b01ed48be2d085970d8548b60b880dd034212f4118522b89ca19fc2f45229897612f43274b618a122d820cbc6b50d62065c102522785e21b940af8314a44b1b6434552238fea1fcc2c752218ada0bbc04d81f2a43f163440c881b0fdd48763658302a3b713448ed521b89aa14ac0b3806723ae06f490cd1970e4d485e8fe86d30d854856191849d09360d7a909c61f0c4e1b0a8a2c06b03791d3e409874e9f5f3ebc0d581a91e893ebe80381a71f010cbe19784d909aa4512197cfaf09a23ec2131c2ed04c5014e011832f00a6484637d8782a41f008c197520d86460104056835ea417099c5b052098ee6481e41187468e2b206c38a520582b2480e07080f6a3d717bc8f552018b1e47fe8ce87a6a3fb18fc31e84cca3f714dc2c251f982da067a5b0c16d16c147de17881e5062947d626f86250a3947ce07f845ca3e315b42c751ef8ada061c0fa51ed8c8a104c23551eb85da061c2b681f5025609928f4c0df02b20a5c07b41038c76040c15351e785e6192c2ba86c2a3cb1264179864d0d85478e2e28230a3b312bc8ec854ca39313dc01a834480ab01548e0c7290df7205437d51bb818e1bde1c080608c67133c87284e309ba138426f8f8921ce4314874802923823c848e490e50e5e1bdc3c484e1218a138c18c8f89005246ea317c6330d4e18ba8f0c7e30e55477e32d854ca393474c8e451dd8f1a1e02195c3190655476e32e854ca3b31f8440987d682f7058c0bd51d782c600940c051d58a5215228e9c16323a3091c0c051cf86320cca8e6c52b0a91472e32e854aa393078c85b51c7865e47162a691c38f0a1f8e40287e2a373091c32e85d88e7b46e439e46f38de61ffc2ec51c19f12150c01290e902c6133c25c84b506320ca427691c3238206048388247046642dc15082ab2092019c29586eb837e1cf437587810665470e18c84cf0e5e1bdc3c48332a38305a426784e309be3e24874823f030146fe30380e704f546f60658060a36b01bc8da51bb899e0cca3cdc79b2373204c3c051b78f36204c39351b580da46ce07780e9029946c62e1864d046546be30380e7088d46b63cd88130e0146ae30d86210d85153e320846a84db13fc13680430341152e2a784a50a9546a607891a781d605328d2c5290a99468e32582bca34313342c285b70d851a3e24e858307b11a3634686a50d1d45de0b89176a317462c39e519f8d46163c410919d90461fb28cdc8130f351e36375878ca33314ac2948f5ea32f204c39e51958cc215328c9c0e10299415e295852920ad1ed637987b48f1f13ac8c447538de61d4a376c6ed0f1d46463d18742a31f15348c6c79b2317204c3f0518982d6060a8c3c6c90b1d46162d1851e8f471bdc3d1473390261cca3a8c7510e7f201439f470d8fea1c328c1c0e500394606071801ca2ff037400e517d813602f25b0c04703410c161748304952301d40fc81cc95172a2c1488283051e2a42545ca8b16c20a145534a8b850e0a4c545517986ba0f6c1af51778b7608c28bad0ef048e3e2a0bec16302f93cae8bb917922e93c467888eed047e3caa8bcd1791f4608dc841517b8d5a1a940e382c0a2ef45dc121823504823df28bcc239048a3db28bad17522ef45dc11e82471ed545de7c8823b20f145d67bf9069047e42fa8b9c03f00860532196c3190659) (ReplayFast.packedGroup 6 0x10cc22d52b38dae4aca95bc1c700392d56247922496a31fcc2c54b4b81aa49aa599c297244d2c6e182811915c31c6c3bd4a2da60a0cc24dac9b5042228b2543c193003928b65168b5526562ccc36882e9136a2d441f48b450ad608245708a87013e4adc3f887f70fda1fe439b87ad240e1df496081f523de0c1c5a581a9034a2c6c30392e6945b4cac599815314594c3607e930ca65708344da530d85a24c32139c14d04e60812994c6e509414c9e02892a6a64b1a9c357868aa6471534990c7070fd14c7e0e681eaa63b1b2c16592f2a63717fc36153198ae60f2298bc5bf0d854c562b981f2a6274a8c1df5311804e022a987c53d03994b7e32582c0a577103c23586af088d4ae632084810d154abe0af8b598dae206259ec2d725bd2c9e95780ba936b26d45168a8716a20fc41f58b2716aa2cf459980510dca057c95d86c910322d628f9c6b704092c9e1f88b5502a247cc36892b925960b2416b8b2716b2158c32186d7091a1a2a986c6390551464e24d9192a6171b2c182866926131ffc3ba52c187f20fa459e92c116894c1e2079238a60b1cc43c55303a40e1c22980c1c50a814bfe8c0827ca5fb027c1e55259a4b202ea97dc64d08dd03ee07d8116811f023c00e52f9867617d406d843ea5ef037c13d52f581364bce18292c501754bc62b692cd25df4afc2c652ed8e3a207a975c5df0d094ba619a842aa5cf06bc0d9818505020a2458d92e581be09f2971c03b23f14b8627f91f8a5bf1b2c18251f3a3e62d4296ec56b07914b2602880bca3e747cc3628a87058a1b9459983eb25922cf296dc50906b94b261f983dd136a2d140aa805125914b6607f847325af18dc22e52d589aa4b4e8eb92d1a3c21532967c39900fd4ae63bc87f30b1e15ac95c52bb82a20f7495d8b450e1e15ac3fb858e8d2b0e542c8c1090c9a11b22c5c5910d2a162a966c15325971b4418252c9813a0c14963c0bd258b1c3c3bd51f3a3e62d42961c55d0bce1a12960c56b06760f2a8f9c15b0942122c8f952bf8efa1fe295ec15d09414ace0ae8818a55b00e403051f3945a47cc5ac8a87058a4acc59986cb02a60c143bd87790e1e1fcc5a892ad256e26d495dc0bd013a4ae61ee8b44a55b014495689b4a56f0fec1f48b55168a4ad62b5858ea5672a1c5ac8a2d23e608344da815100a2081c1078ae116aa026c36491f12563496405e52af8f4e1c22956c21104122d548f88ae0a55715cc0fa52a989fe4972953c0bd24b2163a952c70d0e314a5e3da8786a52b0b7411952918c6e116a3a2c14301ed1c963a28724a503138c8c44039806e00e40a6526b8dea1c8a930c4dd0a39497e09787dea4b31c443fc525189ae4a52916c4dd24e547ce8f98b3ca43b0d24224520f8c6e1f4a8f9c3eb16a147ae04e80bca3bf08cc13f51d38b8a08ca8e3c66709a219a28dcc32524d545f60b39260a28b0c648e3419f82da067a416c16d24bd014e18c805290570a348f5482982da4a42413c4d92371208e26891de90370bcc94b4819892e4a0240ac2ef24a1204e17b9258901b037c916480585d24872199c31906651fd618c920e8fab14bc8a247d3892247ca3e3c4d923a5088e0b4822282f3058c0bc430785d20c1a0f9c2ef03e506ee0b381ba837f059c0df41bd82ce06f21c9c31d07251dfe0aa917c867f0c6c19f434586360d12132c2ed04c906460b2819083eb0bbc0fa438f863a0e3a130c2ed04c105fe0b1817e8373059c0dc418182c60602114c169045108960b4822486070ba4181430185d20c0217fc2e905fd102e18f840a86830c6c1a0434386360d0a1a3c31b068d101e18f840688130c7c204445d892211721e4c49507911c7e3bf871e8efb1dfc3be476d8efe1db23b1c77f0ec51d363bf874c8e231dfc388412f8faa04ba38dc7d50e351eb63ea87ac8ee31f543e3470f8faa1c3a008c77100211cc63b887308e0f1dc438346ff8ee21bfa37ac7d30de91c163e987048fe71fd43f947ab8fea1eaa3a4c7f50e911ce63fa87388eaf20343ab47b7901a1eda3cbc80d0f2d1ffe40d88188f83206c3e0476790361d9a3edc8230fb51be641186f88f7f208c3df47a790461e9a3b2c8230ec91d6641187588fd71fac3ff47cf8fd61f3a3dec7eb0f791dbe3f5876e8f9b20143e6479f900a1e7a381c8050e051eee40a87ba8faf204c3eb46e990261ba23d7c8130f5d1a8e41486a2904b20b43514821904a1a8a3efc82b0d451f7641386a28fb7208435144af8fb612ba3ecc7d9095d1f5e3eb84ae8e4b1f7c25747238fba12ba097c723025d1c86390812e8e3f1c9409746f98e3e04ba008c6f900211bd637a80108de31bc400846ef8dde0042374c6e900214a8e1e6839ea3a3058c26891d0854b0bac15242a785d60a9a154c2eb0551116e248845a887b124c21e443f892610fa1e3c495078d0f2e24a83ca871b0c741c64391863a0e421c5c31d0715103618f840ca4f30bcc93c454f8932153a92bc2f124ad498e24b9262a4bb05b492e5239893648e2934c16f24d1482e284920aa46714bc91941978152065a20ac5c50829475e26a91d6a36305c48d8410385d6040a8e4c31b239147b624c91eca3470bcc8d1420585ee08121ecc49d07b1119e24c8466873f0c941cf427985ea09e213ec2f504f909fe17a827e85870bcc16142bd85e60af215dc2f3057506860b681a0833b)) (q (ReplayFast.packedGroup 6 0x317c0e98cad05460bd4586818305ee2b749dcc18714f133763f587e48c271b3c30988110efa0c1a665c6cf060d0eb633e83ad19ba115c665539983c6317a98ec09b02aa4c728f0c4bd096a1482707d1cf23861522413c82718ca47426ffc4930815378e17982f52731370e108851e8a6b031c030407185e60bdc29a807096cb14ac4114b4b88ae0e4250fd1e10a910ef617b82f10429060e50f938f2772060c0b98c4f00422d2c6f18b651c7a0ef47074b65a772313c5a58de31bfe370c5b287850fc64fcc17b82f10a92161c717c095042937fe1d98b4a9bc7060c0b993b927c213541de8e3c96974ee45a58e3d1bfe378a707d3db1b8606049828b649bff4ee40c1817307624f826f1d3b9169638f40c18c4f0042287c6f1818127a64f646af4de3a7721cbc3c48b650762370a5b2c1830042378a5a5d3b91932060c627802109aa4fcc5b28dff00d22d2c393872f0e56466c38287890fc60e44045854d08e638bc1d78dc31bc74fbc1984b4ba7724fcc0c184d5143e4efc6f1803300420c6c0b182f505ee475c0ce93d309de357c11f8e430842383c2d98b4a96cb4ee464c93cb1a760e849dc8dc3143e060c627802109aa4fcc9fa817d27a6357c17a81ab1afa475c9df8de3028a1aec9ea84490706387421083631c1e1bac217821916c94fd603387270e5e1cac8cb87050fc606f404385490a9a15b4364919d10294fce29585291a764f2c6ff4c8385461d4261dcc3b0046007c63c4c3b9876009c6114c6b98d64f2c6414183a772287c0c18ce2a7e306742589188a7df4ee450f93bf06ca378a9f6c2a31a514fae26181cca7d3019c0348d29279636ba9f3c78d0f020cc2392c52f0e4a48ca9e3c023278d4f9639e8330a7c7465c0df418382da0bd417b8182a7c3370c26d8ce2a7bf035437453dd898617a29edcce327ae4f6611d81e51b394f5e9ca8d5ea7ab0bd41788d14945b00a451653d385e60bd417b93d2945b28b40bf53d3845e12f40ce53d18066015a038c07103994f3e0338086a78f4f1c19853cd80421ca29e5c2f305ee4f2629f807d03994f1e3c586ff00ad4ee69dc8a1ea78b14bc1c753c38f6a1e4a9e0c495013e04ba394c0570df71bec394817ca77f0bd417b93bd8a12011c0d153bb9afa38743068e42a7730bd417b9252a76f146431453b589aa06048f091a4a747473c9d1878aa7672b8408b53ad8042136c1b493aca76301a439793af8e0a022a9d6ca2d03014eae01e835ca75301ac2978390a74f01a404553a582f24e7e68080868ea3000c00281bf0ea208a29cec74d10494e6e3a48720a73316ec117539785922ca29c8c0670115347e1518d198a564912680c7030e5533f61b483309443288c51082cb145d33e6019834499eb1ab435d863099e700a49b04ca789fa0d72617c5b301aa102a50fc2f305ea4e449cd8ca719ea1ab417a86bb05e2287c68f823f161e29dc6178cf9052a18b44da4c2f85ea0bc49cd8ca7143e347c11f85ad1a020a7c079860b185e00842eb4c658fd61cb250fd39b194e0bd41788a1f046e4e5c67c4a1f85ea33d417b8adb05e62c349cd8ca71a02287c67e81e303ca07446328d1919e6475c0db872b0fc60bcc178854d272719441724a1f85ea0bc458782f3161a0b2450f4d15a7320a7a680cd011a3e136426b8d149a034e4c65384db085234029c9c78f1a02134c0f08d189a2b329c3c78d0099eb4e7c07982f5273e4e6c653939d0c164e4c1798c2f004208b467a8d150c4a347c401c4d90b5a175e2eb880327471cc40c0539fa73a1ab435d862d19f24e6c653939f0356345461782f705e2032c9d0c5a304294e7e9c986ad026e2a0c21384a0a73b4e4c17a82f1136a0a7c67c828b051a29ea9cdd18909c634529ccc6ad0d7618a29c9c6ad05ea1aec178939519ea4e6465392a11a3e08e467c918927260a7a9ccd39519ea0bd41788237047e33e468f9397853e189468a539585e60bd4116539389c618a29c8c22d19e94e3e17a82f7271b00ec0cd538b8ada16329c4c2d510094e1e17586390fb54e169c28b2b05962c829c2c2cf05aa2df2979c15525e54e0e5128b3f05a22c829c0c02906564dfe982817ca62f170c98b42618bde08641438260a6fb177c2f39248a6f7056c07084a10d4e112298cc09f2631470602b91c102fd4de6018802300ae484419653778212193423553758da6178c31653738dba18b29b8c0a1014600729b7d2c5060d4db607e8639054d493e170924ea6d70b8434553698c0a09fa9b3c6dd26cb122425042658bea036c13253638ece20829b0c4db06614d7e2b5858c8e331fcc38c535d883211ba9add0f10c1a45c2225c0e708954d662f68612a6af0e04291480190021752967c0a7259d4cfe06d933ea6ab08b479542a9855214963b387748a47148c2588524a6a7070416046f1843a086c37887b508194d462078446a69f13942f45337a66e045a9a6c23323621714235534b8d5e46c413d53498c0208ca081c21902054d1e10c82a6a683036c9a0534581ce11229a1c0e108914d0624982eb0bea086413187638ec6209299fc5f504c54cf61ce810708d94cee119827aa6731c6c08b52a5817a4a9408b469589061a5299bc71b0ed54cd610b827aa667103c8d75331830a06c2997c087265b1c1c3c546f58dea1d0a995c6b50d154b9e01c801ca5831dc407f8637025e) (q (ReplayFast.packedGroup 6 0x5086359814103a60b0a34ec45b0d3a1be2a0fc5bb0bd150760f28d84a8370c24a065419883218a2a0bc47314bd50560008330a8270c2414f54118382493aa07c1f70581371e24d849d1b8d358624d849d1ac15036133829ea81700ec0305401893612746a9928319ed4ffe24d849d1ae24a0c67d4c8189361274640472980621ca28e0c03123814cb63c691c8a54b392c71d86611b5148ae11882c29c6738cc1194e059c0a115c70b52158cb61752723c2a10dd5390618c8b65238648da719c4b5231138863c58707279d384e16281ea882b10548e74e0182a24a926f3c7870f7a491a62bc0f318ad371e65592831991367e99683309aff100c19e86e89ac334149418dac9a7b126c24e8d112506377a68bc0f30705339e24d849d1a464a0c6f74c9d893612649444c5381960ff25b1cd132506378257ec45716c51bce088808a8ddf099c8bb44158f161c1c0454387a7224cb419941e9806a13dc1a140738dde1e7c649400780e638040f485290de6371c0038e33070e384c22b8afd082a391c2d5840d001a00141c88b458f360cca20ad2a1082a339a57ec5290f661ed43cf87870722000c19944158de6371c0038e33070e384c0398e0108ae07a4269852900520ccc3c0878523361ebc3f1839116c601ac6b08d3d0b7608cc15591951b3d0e1e0038e3303d21bcc6e384d300e6380429484211c8e388432d8415238a0caa003c0731c02001c03483b71939001e0398e0103d214a43798dc7168a1e048cd839109a60c7457e86ab0d72106c2138e131c4218a47238403080210bc1c38de7000e008c3eb8c5309de00f490a4b4583d21bcc6e384d30656105471046f3883e384c2148e4703d2150c0398e010d661aac24b8499084a38cc34284570cb630520f4c1e927fe327221cc6f30f0d1056a0083631bcd07a672081e9082a10847094415884e10a46e3802700e638047198afd028e126c35c849d08ae38842178de72506500419687810f5e2d8c6b091770b7609f414d922b082a04446cf41e99c8207a41da8e32870f127424d8afd085e379c9418d1702ca1ebc2d580731c020c7420686e9005600c490a8c53096213bc07987d7231235fc1c38ce70c1a09145a241e99c8210e40398e0108e2391c03483b11b8e135c8e7878b0e0e022c0888d9f03d210aa21cc0270762371a20ac497093229820f4c49b09320c9c20a8d61083e07a46e38ce7004e135c11f93a280e7126c24c849d280a34f421c8e13083e106c2108dc7251238cc72384c309ae0e7c0398c9d004e473c3c287e316ca0e94720540789864a2221cc439074e327221cd405074a390421c83a31c66501c69e86b30d56125c09c814103ba367c160866102222e6c51782a3058e3584525822d052e0c52a04c6eb05420b92a03c3a5074610e435986ab03ba1a2a21cd405074a020467381eb280a10e469e540589321274a01c07d0a7e0e7a21cc3a51c8210e41d08dc688730c7c29584d5246e1bac3c5878505421cc43f191d70a9a194417283091afe091411b8e471ac20f162dd8232878710ec21c83c50786497aa00c49b093a0d841b48359007a314a9ffc1e71c814ff624d849927b54dfe24d8499093a0d5c1ac84bb00260e7a9bcc02926fe473a9b1c1a726f14c5604f931495fb2bf46bf849709362d24355849709361ae43188c0b05262b0257ecafd26c6125c24d89e907da2f6424b849b01e6314c0288ac0a7f7113c3c1c7bb0f054d8e1088afd95fa126c24b8c0895fb2bf424b849b176e127424b849b17e60a04368856b0b1e1fe43be830702a6297a8cec6d10ad60554610d3f7060d2bf661084970936127414b829d040e083457e8bf315822dbc6058b0313d202748f786cd23392d562b18b5495fb126c24e856d0ad62bf231dc63b26c6040a9fcc6d106014fde9118778a6134c2433346fb8df601629f7c44d15814f6e1938414990332049418c68a7b300f41ac53c18c9a042416053bf8a52383e2698e0ea5b7011c96d53b98db618c20c8c03503214e6627f8c86969701a45a5518f89fa0d6a668c2670459327e320846681a701a40434065863e034c03286e8992701a4294838e990f099c0d04c758c861a1a637c267046131b61b183308897181c2254c2380d214a48c7838e8ea300940108e548453071c08282ba82f7035411d822919a206020bcc179094e05ec39391970e9e4e620bcc2250ea21d4c396817896ff060c17a82f1034e0a7c0798625189d089e6368227047631d45bf8c93184610846434c2389b600a46118b6318d74a5c8e74c23847631d411b8c6f03ca327c2d984db00520c640c1816508ae31ac8e787850f121f8c29585490e46161c27791f51931089e26d80290306108464385b301aa308c6378255034a089a611cc8d09b600a40c0872f0f120cc41b480f318454e661128223095a00340df4ced89b600a40c0422782fe089c668c74f0e4d32b659e86f90ee52c6e0a98b1a96c703545b14b7f85e60bc434082e496c716cc2064adda7821f7a51cc00d045120463be8810875b2b749dc8b0c80e34e5462f9399197632cc35a86ad05ea0bc49df823d19da0eb416782a304320b1c6568b6300e2109c34543ad997608f467686b505e61ab409b813f05e210842138cd108d612849ec8b9b0d160eb45bf82d314714f6617982f105aa0b6451a53bf85e64e6465d93951966) (ReplayFast.packedGroup 6 0x4f12aaacef9034e3c2aaa9c1ab034e403aaa8c1a91ea949ae01a926aaa9f135c7ed554d99da4c14679554baa92399c73dcea9034a39eaaa4d549035206ac7a855499f1a551e0d3900aaa8b134c7ec554389aa136c8a055418a0647e202ac1a700a954fe2d685d8aa7b1e048cd8390aa7716ac2ec55399d723e7c0d39012aa6f13e4a9ac4dd0a3d54ce7528f89034e40229f7d3ef15a105fe7b381a71fd50156018802100aa05faa98d17f01ed01663fa802300b14e9603393a4a64714ac0339323010d54be269832ea7ef1b449fb92cc8c2b1b3c30a8306aa5b302499f8b74aa571b44183552989b64e02a93c3651e5d16263688588aa4b1b442c49523a57e4b2aa90c32306420e0a5cdcb9b05960b5c51d4b9b97360b24533551f8c6e03fc239845aaa3b547416582d7147d547653682c9173d53f635b94fcaa371394a0f551984620af2a8bc757286552be30c94aeaa2b25ec4e954e58462131c8bf46bd8276050c03f917e84c71afc35e8539039a539403a814c8253098c09482a68c2b204430a551393a60b644d45511843220843b3936c937b474c225497b92f625f416889bcaa1f11f49944a4b859a0b3c52554f58d9e53d2a86c09d01362bfa976c2d925d9542e16c8b9a92f70b2c16b897aa713173c363815505224e249acc81126b14d960ad9364aa130edc994550785c654162b19224aa07157c2664b5585c62d52240c4810d09540675683652195523601a948ca9ff53fc16a82d712f153fe4c482d3136d454e1b29152a9fb0f4c9a154fba3a646baa7cc2cf146d53de2959144a5d71ac435492eaa9eb1b1c5e254a3804a528aa79c2cd16f953c60e3807ea9cb01e4a7254ef898213142c24b83948a2e041688bc4945728ac5988b83059a291aa76c6cf178151ee367947a8147028c0244b718bda17bc5b854eba27a08fc84454e9a1fa0da475c54e785b22f2aa72c5390399538e2808356a9c31ac435485df0d0d1a4ea54869294830b1c16982d514815376a6e896aa9bf1b3c3688beaa487490c2808382a9bb254c2268930a9b7179ca154ae182a60b4ca5d8ae10225536616982d514d92c9616982c7147d28aea6b8a2b05922c92a6bc2d3058e28f2a6ac2d305aa29aaa69c86f05a6232a036c06f00da0532a68c2ad0459524e020835a887f17b419d9493087d533e10c933ea93f1aa435b934309421404a4f54cd864e0c8421554cba94e10aaa64c0e7294e09fa47bc16f02e2244ca3e88f6a98f120c23352ed8c6e4bb28f6c10923d94bb623980ff25d947b624191eca98b061c13254c38f5a1deaa38c50128e1530627c851ea97f00541ad54bd830e39eaa5dc15305a60c0a976c11725da4932a5cc27b04f2038c8fc54b78ed60a9a208c411088d52d6209839508cd52ce0b6817104f152c627c851ca66f4db416880fd266d50be2bf942ea95f52a426654ad882252ae223844301ca0d6aa54c3270646110aa53c171064e171426654a59f720d947d654a389aa05f2349d1830891186620892388c2b18643498614a94310448d7549f8d6e0d5c20d9238a93b18dc07f866725da045a31dc4910c75526e073827ea9331aa435b86288c770bb431d476385da17d43b18264a92f399c11f8e96a92b04ec13f48098ffe2022a49c12b079549069208ed8a92300a48e7548f8d7e1af435b827f0566053237dc0210df5523627b8346a917039c13e5489a32e515aa43c23f1e294546014817e832313dc0c8513b8f5a0f2a895c15305ae201276dc7c10ee93b3601293cf1a0205f208fc11f1db63b341b18ec2823f047c89583672275047e1b2836922a104768db83908237046c08f811ca90b1224994548380860682a40c29d0a4551fe8e9827e890f121c342547d82120b0a908c04723f101669088058a8f70c0ca3cc8110c2d51de1568232a8eb120c207842aa8d33e04a348e5ca8e7470c199546ba8d651cc73083631cc551ce1b383691f4951c61e9804706b551be38380d2a8db39ac1b28fbca8d739947d583651f6d51a61b28f82a8cf1e043c68344811b0cec21f4089811a000c044546586f200f48c7546390161fc2101c2030b094e3e01e835a82f716cc0bd4725863a1c92543c171150d45162699144a41305549044227a72a089a97ac0670de54856268921498db009c63652f18da24bc2275c15525e9067e275819e905b4e3c416546189a60caaa2fc02502f9517601391cea8b7134c8d252c3891e4b0a8f7c2ef23dd1d460148750a6db0b449b64b3d82a62cf2a2cc15b240548de18c92368fab059c3ea4907a8b2516c48382c91101516e16582d710cd516647b892705a221a29d1c4db2745515e03394558a5606f2a29c4d719f94d163039344a8a313e427d86c284c717bc131514b83824f028a3d14d2296115c8a3544f8d6e1ac42e38574a89b01141ac544b8a6e0e7aa24c50106b5511e020814ca4130bfc9048814a7eb14ac9fa5445a25a08fc8424179a886060c6be8d3b1abe0a8c12a8178a887060c0d28d7ca8834a848c484e327a9089e1138c78a87f050409f943da62e08caa1dc7cd0f6550e67328e9504763ad2a1bcb07013627d2a1ac2c7059228a2a19c219049950c62b593f6a85f15ec266542d813a15ac1e5532982be4ca29d1c029274550ae35486b10d0950a636986289a873824a028d42a84f10bc6175425892e1274a11c0c907f9)))) (q (q (ReplayFast.packedGroup 6 0x47d471d824703c6366a64bc00716c6125c24e80c70702587a5b1cb63189a001c1c080071bfa37045b18c4d09b6032c64b53f5993a10aa64bc497093a0ff42c38dc1192e166c71b83bf246e50143c28d390fc647326fec0070b46001c24e8b63189a0dfc24b8c5296c7325c01296211c761364b118dfd16c605f4397878907423704b0e833096c72d8c1d08dc096c7501469c806709b20094b0e8b631bc34cbc3fa4b63ac3a127424d81a71a264a0c6f0831b004a501469c806709b22d8c0b180b5074a1fd471b87810a564fd48a291970dd206fc676838704364cdab11d6211c76136464b83852c46001c0d38d1309fe589c6e0961d0fea1e2c3988ced048e366c0f283beac4f13841bd9184ac4701a40128497093a05f4b13872f1b821c1400380870162588ab13c4db2c3a4e025b1c49b093a00c40198b62ac4b0dec0035621ac4210a46e056238b460dec1fe562189b658749c08007034e06ac6898d7b09fe168c8fa561f8b460ff2b0ec361093612741b280072c263782b0dc5ab08191d5626d8369270104a614382190c72173c0948755286504a63ac87650251545ea8b8768ac33168c31856178bca1774266561586123e22b09c4fd06ad5846083801cac1f1e3419f560d841e0b92b05c1090c9a0afab04c29d2c0f056418a5605903e1df4182521d8bf64872b01c8110c21580614e8214a98f0e6ca6345798af2530297dc10925f519163228649099957fe26c865f048e54eaafec4d728b9578626b95e0abf71cc4a5155f989f617fc26655f783ee4842af3c4950922579a3cdc0272ba21e6c19855f5848e4e8aaf9c0250f8d0e4e24a849100d614bc1c94349892a12442498c0506922fe2ae7d5d72b9e5772af8c6db2b5557be1b989b8abdb466c3f091a4abd714ac96855e983ca3632af3c7910f1a1e7c3c0838d00060cc2ae8c49509225742af2c52b0375578e20d8c88abc30cc494b95df8b5612442498406a877124424985ab2bba50ec20355dd89225772aedc491092616acaed8332abbb196c23a55dba52e101aaecc7bd0f25575e24a84910a520e2aaeac1e11c91574e3de844eaba301a41c655cfa3361f2aae6c1e71945572e2fd9238ab9300cc1a055c783be328a02dc05b24a957162948390ab871b7493154e5813e5392ae0d18909624b8aadfc2f50bfa1b0aaddc0472b7556f6289850d099945ce8b981a2a94b529473355bb8a120d6aadcc6030891175e26c85d6ab6f3a5474983631d2156d62e085bd0d852026404924ca96b16dc2da86c2a6b305543679359060d4b2632294b4a55705549644d79813e4aaa6bbcd791aee0532ad9c573030e205238ac7150eea0bfaad8c5f90bee1332a81c5552a054dbe0aa936eab5f055404e86d1254f15ac95340e78c0e039aad6c29b25c956ae2fd8628ab5314649dc536fa6de02f2ad3c5110a2e47f2ad2c6d30d09568e366809b2b4347c43a391eeab3f0ddc4dc559d8d3e163aacdc5fb0891566616b8b1aab2f15b404d9326ab2b0d5ca7195938a0a1b0aac3d4510a3554069c29586a2a744f48a98edca1a75404869443f889a10faac8c16d040954960aa9524a3e747cc13f558f87e60852ac6c04106b1562e2b694faab1305541824d019a024e42ac3cbad058e2e32ac2c1552b071b44a188304a9f71b342c754e58ae64c64ac081f4a73b12541778573273a07d221fc56b0d9a163c3f887f70f6e1eb421f54bf898252faa3fc281233951e62b59524811b17b4226808c93e3518c2c749bf82e2037ca7249b9807a0182425d479060d0986320826113e2212c2f189a18d4a1abc316484b8c82212c4e58261053a27c2130c6411096272c10782608a1f143c28a91fc84c3190442589cb04c227ba4c0d4fb237d039e0739345235e4844a3f42618d9a19044d0856d0c8626fc1758635135e213414b89951372061c2f782610ebe1d743a487dd025a47ba426c15905c6495a425c84b05f20852425c641134226044f88641109a212cac186af13cf178ca1449818c82190c4df82eb0c6a1b3cac289ed07ce277c4c089e705920c02ac2c641052a26524f3c573092a1dec3b987ad0fb64bf42f685ef0672279c9a289b8ab07144c28691fcab031eb43a552ef8da24bbc180557f89fa0de428f557d940a2aa41688a9297370b2c5354b8397362e0aabdca452af32f142398bbcaaef2b4c2398a0eaa8b2fa45d382d7149d31b62698c6c840714e4101552f89b65512a90c5432a5d10462ff8410a9db1b34a76481982b6206297ec57325f9514e01194528c3317fc30c548b8c0e522a908c50924210f0e24a83c28de30c7c37852c189224b026bfc31b1afd09ce17b8272a2f354848bc5243aa42490aaafd55f16bb55dc146829516b94fbe9f78aaeaaef2da41448baaa8930f4ca2455378b2654daabacfcf034a409aab9d30523ad55c68e1832a9c433884198556f89f2138428f556d83621cdc3bb54c9a99246baab5c4f90b09550601d9540aad31f343c2556780f61184085532da65a1e02ab2cedf1faa069c81655638a060672ab0d0051d36069c7bf555f95362acc1458a8c8407140c101555d89c6147a822c5290a56411273ecee1035240ca734ce7d1f1e55747344e7daabe55740d28e7caabf3aac0d3900caabb06ac0d48f52aab740cc7ec81a71dc1556628083d30b0953a6a749116aaaf0d948ab53c580d6) (ReplayFast.packedGroup 6 0x4ebe48e93978dae20629c9c5e329994e062f585ed26862442997c15110d54c0e2c19302a63723e431b92fb12294c0e1918325015a0f62969c0f30c5d1a3e056868ea58b091c7ba528f8bfa09e494794b8a4d70b5c510521f944229049cb440da52e1032292c5252255477614b9274a31b0414a784a01940628540948a00a3172a540948ab49c7701ec1cf4e378a0a17ec9d545318a6214cc3614e29869a181ca644e23848a090488d4e1d8ac2155c2664b9b8d4a171a51ecb9b147a0b5c5ce4b9b85922e6a70dc4b327b9382e35b86a90c611786aa1952f1f59176e2ed85e10999222e36f888a970f0b645c34c758db231d26fed237004e4cba6fac5fd04fd373e191834d2942133251cc2a3147206fa516c4db145937260138067010e1c0438391970f1606f425283309b6b070410243c385de0f0c97e4dafa3ba33ca587c28d161d198e90f86629b2b037ca414d8b8c0e526a6b5c1c90c960b0a6a6c0311a9907be0f792829ab3073c1024d4d8352015a699c01300c134a601d91bc99af07b4a2b4cc1879a56ea646d5d30f25317e25e84b50a35307e2d1852296ff13fc8c24b5b802646f21adc3cd06b52ca62fe95ac96374634ae24a35a58a02e230bc5ed089a185a517c2c9259926f62a6918b24651bce36f9608882f26f48df418d8de636540c681e51c4506363798d95031a078c646418d9982335c26a86b5031a0bc417986f31b2a0b9435685430d0a105c3288145029204dc09f82f525a615343f4822d0e623564a51823716fe35da20bc2f305ee14ac2948d33279237d20c6ca2f191a0bc417986f31b2a0b943408e290d06388c2688651031a003c0ee8cd7004a28d40c0872d0fd6105ca9d8e0a946b0bcc17a8b1a945f1bcc0f18d94944328845208a4b14691bce0c6800f084a0bcc17a822d1ab21bcc714823d058a1ad435682f11c361a2432f8b29166a0b2451746f3831a10a4007421d80d21bca0c6c18d1c4607840c68e2303ca365466b93951ab2076611d93a2831f08fc9d1418d831a4e546ac418d831a317c0ec8d3309a600a40c781810e561f8c5ad8e291a26194410e8d950546307a10ec2f305e20b920c7c1d91a6600a45ad8e2909a605141798149026e04fc178823b046e36546bb82e516fe1944af5817c831b07646998c8d1a52335c6a68d9500ce009c29584d30632060c17982f1031a465c68c9457031e4e4c969418f82ca087410d87d7031e1ba20c6c2f305e21f840c64d4d9a3e08ec8cb872723ad34a664681d91a6607746ca8c7985461baa0eccc79004e00a464681d919ad31e60e88d9505ee0bcc9e48df516b638a426981d3191a31e40e78cd698f301a4294823b23ae4b4c397870501160b4460fc42102f6382a5adcb5b1a66307c64692370f161cc463c8cd719834a0470e4c7985e60bd458d91d6983f076c0ec8d952bea335a5adcb5b183e382a5adcc7916b6323263cce410836386a5adcb5b18bf077c66b4c1f96b6335c9ca8d590b5a035460f923703be323260fc52b09a60c640c181650f02465c3eb81df191a019ca2b818f004e1ba25adc2f305ea4e8c58dc23f045a3562586c21920d102fe24d931a817302e409180be95db1b343bb877910161fccace861695cb1b2c07f847316350aa616492cd01fa0aa256dc1a90c2d29be321922482530b3c09448c5830e026c2b68815260602f2445c2990ea717f431847418976130c11994b88b631adcaa0827c844f089c62f45af82de05ac0f543ada9524dc40a642fd89a6135c8b842fb897612cc28e42e7897e12dc28e4223898212e428e41f182de56420f7d1af16c106de9a292112915062e14882d50b9e0932067c4e109fa0dc4290400f819e33040c182f305ea0bdc6fe800f0316362c11d83ac8317003c6fe80cf198207440f181e51a5231e46e48d19232e1c9c8eb94a3047e08dc6e78b7f1ad5003e6fe80cf19820bcc178818b18f20094007823f047608dc6e78d8b1ad62dfc0e881e51a52372426a94a30e561f8c0c6c2e50ca2344a0c5c1d303c62b92007cdfd019e330417982f7001e0a8c69493c903aa074c6d78dc918f214a426a91d727d24b4c39782d1275d003e0078183019e33040b28d8b03a2078c0f28d2918f237249f491d724361c9c0c5818d030e222c374418b819e33040f18c7903ca37248eb872703a234a490d93e90306059417a88c50dd2062453b400f85ee0bd40c180cf198237f40b2800f043e088456d81ef1b1607440f181e51a5231e46e481b709aa475c39387d7031629da0f7cdfd01aa36d417882f5043e2c3c35a86ad058a0a8c1658d29163a0754210868681a308d458640cfa72a35345378c1f03060bcc17382f505e251046b5825503be31e40ee81e1039e2bb46c58dc91a522d6c11a8d1f05f60bf40f881ef0e821d4c111822501a2033c2d885af24bd37f69ca8d4c94df510453793951a9a2bb60ee81cf15cb4fb46c54a6f9ad60bcc17a82f705e22b94576828914dd37061e694649b37135450f94a29af7037c17a86c304fe0adca1f4d39aa061a1a689c52b0a9933860b380670dd12d8e0038b632502338264bc16524d5313624d849d06e2584a5b1cb63189a0ecc6e04c4d96c6136c64b8c4d2c3a344c2c380070fea1e143f1859d1c6e47340e98d389a27325c626961d09b62d8c3fa93810f16001c0d381ab0e62344c6bd8ced09fe)) (q (ReplayFast.packedGroup 6 0x44f41198cf305420aac3c0840320c91f762638321064a211c862823319e60a841558781232e1f7244ac489112a109c19081e9227a03cc862824511a922560f484c7064a54a467993a30f02465c21380f3112a08cc11882a105562ca43ee9285051e224244ac017097e499c0d08847034a09148154847a0e208fc87447dda1ae48cc824444b862e131c25b8321089643e467987810f161e143d787310fc61f7442385e92992109c193910f064a442c88a8afd295241f4437d1b108cd211e192910b064243e4328945b0ac644623eed11b064243e467681e9048a03cc85b444b862e112c3ee8247048207a421380f321d120be04d809f107a0f94466444b88961f7646583eb11a9112e18b8241105e54a419083250fba02541df83ef0ac6112c437482f83d20c8407990c48fbb0c5c11d824103d2005c0bb8061071e20bc3ee4833853608c2417c1e9098e0c84192832701e6431483883eb065608cc3c292fb0fc652a49ee945b0ac6439a3eec1e9064a03cc86b438f81e6438a18bc3171ec60e3c4198f9b06463edc1938fc7064a3f041908fab03d2211c77b80690fba087444a8fcd1f12109c074832d1fa611143c0824303aa466c41788cf1fa2324c6bf95c48fbb1c04383919b0f160cc42528b4b0fba3f3244ac0f303d1211e18b81d31ec520ce1908fab004e074c77b438f862e07447b1431786463edc1938fc7064a3f041908fab098e0c5c0b3806b0a5e20cc3a19233054208cc7ba82a31f36211c06a832d0f02466c3d786e9071e0cf4617484786423eac01381e31ded20ce1928fc10a5e01ac1938fc706423eac3c487a30722115c7e6832b0fbb134c1da8fd089970e0428f448b8042135450f817c88970b644a041e98fba12dc19084bf064607a48c292408807465c91943fba7ca515a0f4c7dd064221ac0f48fab07f60c84265913887f70c9c1909133064a44bc46584c711c608c4844823f043244f447d8457084e44da0f4c7dd10d6232c2638325064e07a47e08fc707f6238c1188f75043223ec22b84031f990fee3ee81e911960fec225828f1129112e8f4808c87f70c9c19083fb0b9210ac201c48912610fee4358f8907f6534c25b84bf011a0a642908fce87f721ac7c488cb1f360c2404682510eae112c3bb884727f224c41fd893883d31f7443581e91212232c2018833091608dc11f823b112a069c265911721ca409c18481e303a24a140468f3720c607b46e4844b86460c9c225892b05364d6449d48338fba21ac48481e9080654a40d581a7099643941339026899712dc25f851f0a42082ca78448b896e12fca9481a721423fec28f820b2509100e2638231080622540d384cb1ff5100e47188cb043223ec11d823f046e0c94193840321d2446c8ae91610612115c0469167126221bc245815312821b2ca4e440391c6232c10c88fb098e136c25b8323064a0c9c2138331228e1e2c37f84030bd2570c4984403896e12fc2f193d1034e132c290902683d31f7446584c7064a0c9c76a8ed11cca07a447182311d2a08fc10c890d1db907a673289111d4a136c48487dd11960c8419281e928723a5411f8edd03c607941c4c427077d07a63ee8323064e112c49583251da23b547638833098e0c5c13382331cf20a8401a88fb08060cc43c0878d0dd20e240f44911864a3b441938ed50fba232c2638245046e3b7474a82330542243647d8457084e3b5a484c0230052399247cc2451459238626d817c9163134c2a491c30fe91f761f587dc90d712dc8c447dd86460c841c185a312ce0c8c19083830b461f741f2820d0412251404682e7250a228445d809f0da247c43f6920723de2ca447747dd86460c841c185a30fba1b44364949b011a25bc422c2e30de51f76429876705f2214c19183210706168c10a88a1260625148ce828f11a91d9e448808d117615b404d88a10b1e1fb490391ef23d223ba38fc457275110ee035852f2a7910c63578686811b2474218808d256624a2218c891042a0fc448e408d811a21aa1e1c08101750486218845a811b2474046815107e62112046c08d2a062494363931b1242224445882ef2702247409088210ece4db410b882501fa533419283270e3e035c496891101b623841e1891508fe119c357928504fd0f0e44888b105de540c49293810d8e4c6c490891d0242209404680fd299a1c7c49689110fbe1dc4191847308b64b0421d84892299048624a890c811b54bc1e181212a76540c49286c71242224445882ef26364e04193832511f24bec48a84910fba1edc48e808d12110f0ea9d931b064e0c9447c92fb122a11cc07f9503124a1b1c9c0889111620bbc49084910fbe1dc422d92d70f5a2094a66871f125a0f0c488492d81ae24b2a9dc91d121b0f74486531b864a0c9c31c931a92432244458856d0ae624841ef890caa5f4ebc4885503a9922472a78c5fd250a56b2a66c8911162026c04f884507c22432a64c6dd26c952a69ee896e912308244484c978a52325a953c6cd013a4a9a496c323064e111247dc325064e23ec97d892ca93725ac3668966a87f556cab286612a7122461038890a7db1a9423352b18b16014495853e99fae3ddc11c8f8aa7bb21e4239895ca7030c8c9c04891841622429d7c323064e4cbe070844491232244981890d124215ac422809d275e24a4364891d265e4c9c484c3eb1211) (q (ReplayFast.packedGroup 6 0x8649b687690eae50cc14288a08243005c1c795c308b225bc46a871510f210dc24984c7064a0c9c0c586c902424bec2338901046618d493388ef0bea5442090c017071e570c22c896f0d92062c43c88d505b20c9c190842b0b921c5421b84932952257407f86372476207440b877102421f6a1c7c4bf071e235225fc437097e17b400b8321064e10ac1c785c911420a4c39089672936062c4f886108e430fb4a6e44bf871e25aa25bc2852989116600b9392886f254c1c7c327002e0c8421584c7096e0e3a21ac4270c590fd60f186f286470b5c5724017876e005a173c45300bf1e0c196401790d6017c24482e7085a005c10b832312625374933848311de21e44ae80db01fe1c5424983df07ea2514429833b02a2027439087ab25fa082c45d432387da017e24482e7002e12fc21b83230e2a062c249842d042e11c4a6e9267091e120c477896f10f225742fa86c901fe18dc3ef88210e361ffc02f923b022e17240a988950c5d017e16282d700bd0c8e24484bf086e0c84191838307de0f6c1da804b10a6251422c848905ce21e404e8151086a22449638b3c886b0544364809d0316124c45d80bd0e121c3490387a70ef207cc97e8b3d036a10d404681eb270e0b74480471585d20bbc44888ba897f12244b3443789120b9c21b88bb076a20f43fb87ed0ff21eb4903877d097e1d9c38a88528ecf0fbc1f08931128a0cec97e47158da24884ac481b51c2512fe24484b7097e023438a820d10a6147c1c08766907b062c38a858e90331b442c747158d921166247896e886f122417384b7097e10dc42983ef0a3d10de44886d105d24c0c4a2818b09260c9419380b102aa467404e83fd0b1e0a041c087f70fda1eb4a1692dd246210d421b919f0df218d422c846f12b9062e2b5856d128a4c0c45d401b8e36212200bc01b0912062c173801706460c9c247896f0e2a109c46a85cf222610bc884471585b22352173d3af0912254a0c5c48903160b9a34ec2472a990b9e241895c83474eccac4418b802e11c424780ff12d625bc02f815305ae24a202fc6f30119005e9d780170037122443c40178036109c02f8017097e062c17c889105ce068c18484c704620c8419183270d3a18347f8906b1e1e41b48378f6b006a13dc1b18909085e519a34ec4c7046241e434e828711cd0b9e2639295052e0be4448928524e9062e1628471011a0a44367815306061ddc3bd87570e36062c424886105ce258a02fc01b058a11c4192832700be0a04184808d0e2a0a6c43e88190ef61c6c93f8849120a4bec4b04819a25652ec4b589750d8a206238ac309011a0a041628471107a21c40a98715064a0c9c93f884911fa4bec4a7483d811a0b142388325064e20f499f886502a60bfc3bd871b24fe212446e92fb11d520f604682c508e21d843ac871b0ee6218441e8849110a1b2c1804861858a11c433d8819090a21e44ae884982a603fc08b483d811a0b9c4a7896311d64cfc3ac8773225621d2417c6370d96199a173c325064e4bec172405f8036131c02f823105ce25542fe842726e6254a173c42705cd174e034852f037d0b9e263823305560a841908325064e0b9c2e9842f22b23ccc7e59061080644d22e9c32106460c948a48f31225a3ef482f840380d2009426d852f105e473a173c32106460c9417385d309b209148668f1d2086100c860482fa7c61e022e9c32106460c947d28fb31eba174c77842e786420c94193842f05ce09147d48fbf1dea3d842e9c4d708075174201878085cf0c84192832721aa3e1c78f9047218601a429781bf06c61cf4679405f80360c8c19385d300be109c34e824505cd1a761918327213a10bc84b45d3891e006c4aa842724ce239c1908323064e256434e808d050641e48358f0f20da41bc2e9945d06c6379a34ec95910e211c416e820d11fa21240a8933685cf41b4217906e80bf0c8c1938f73085e3dc200dc42708e2006c9d788ce80370b14263801b064a0c9c4958861046208cc4df92fb11a2017c22689b511aa0a6c2fe937280bf22a407f849306420c8c19388cb05ce24b402f883d02a220bc08b87130d3a1be42198939224922a617482ef112222a249cc323064e55347da469d8f7e124c21784370d3924b694688d485cf0c8419180f305360e0c17383f711a924ae193892b125a24e4217893a92730c8c49c493baa9a3dca49cd54d1ee124b64958323064e11341b18f7121223c4c84b84db0b564a64a2e492b86420c8c1939087085e4212494d3b3167924960a086c2924300a426d8c6b15f9247626d9150922b17f413c4911992624368cd878128b907a643581e89213136ca2e48fb84824e8a466c4db26f10c5e8cd8b4a83d30c5c1b081e9019607a400b8060905f027441788cd260622a2471c20f0119112e935921e871f4994ae185e8862f112c1c78316912b0a74046438f86420c94193838f091e10ac33f81e3077d1f763f1945a871f07a426384b706420c9419387dd085617242f480f3299223541c78941112a238c3f394a90f1233cc89b438f858a07a41928327126221e402f88e310a622849ee895d02a20e3ca4e828f0d9202341078966912b07a41908325064e250447194a9112a44da471c467070248f244ac32522b6516c0f291648fbb07a426384b7091222542f480f311aa131c19083250fba091411b90a322ba) (ReplayFast.packedGroup 6 0x116c3e4871d022905ee2d98c8302f51c4e46f82d710c516be44782d710b5046e0c5815d0b5e046c0c387128b5f05c40b782bd0c6a07c43c1816b11be23a42d78862823705b40b58f4302e23fcc0f8818b0e26046c142823f200a405c14f862511411c4e0b8816f057a18d43c1816b111e226442d85af82a611cc57285af2615046e42f816d023640540b6816b1e864e8c1d89010823705c40b782bb02620af43528783023611c423984a112b5046e0b5818b0f0605c40b782bb0a8607ac04080f90236244c3659598823705b40b5818b02de3d0c2a181eb002a046c38981ab1ce646ec809411b8102046a389c08115ca05bc0b882bb027603e415e86350d5e1c5c389875d0f7e099422d890f07fe111a0c5c20d031507c60b8816d02de0af415d86af2929062e0c581f08b5f150c04081ea8b1b05c40b691dc879705ac0b6816f1fc6069c7ac418b8796083c452817102d6229c3d3818b07d620847338e97047623621e5c4b9098216bc10783cb114e16340c543cb802a20e444a83ca9073083c3d3c4b9098216361f5851e8797083c45186c9107216bc0b5816f10b60f2c0f5854302ba228c2b683eb07620f742c68893112e1fdc38a87ad25f90f2e0a8815d0ada026c04080bb0e121e9c1f583b307ba224c44b8715079516be2d7888905b2216a2d7c6f30b5e083c0ae88cf11a226d446b8b332b46230a468c2d907d620f22d7c20f244e0a040ae8b330de6088c467809b11a20b6407985ae91a3057446b88c3030e47bc94981b0919f20ec16c88368b5f05740b694bd10c507c64b681f111a60b6443b41f182da083c0f886f30446404a0f8c89d02ba05c40b6818723ba23b20aec15d0b5e07c41038918916b056492b4303851249d447641f183e216bc0ae83031286082442781550416560c4b241f18b5e057416281f111fe22d448c82c910ed232eaba90e4917f05b40b588bf2c2a23060d48f4c917f05b40b581ab061254ca45ec5a30a39062e0b5816d0316552a45dc17102da49d245cc0e12b3522de2f1862e916b081c0ae48b3866a0efa457c09d26dd22b695f93f88b5f0fcc0ae82070b5d22ae0aa952a8b5f057424488ab0b5e12840b8816d02de04cc09a91f2915700541f58061091205b40b795c326ca056c354829f0e8a0812454c2950e4107c60b8816f05760af409e86b103e1229e00a889587d6018242ec16b02da1f7eaaa8e568d033c0477581a71ca116be0b8816d02de1a9c354827f0b13050c102452d82aa51e2181c0ad0b0607c20aec15d07e222e20aec15d10b90a9688f8f9d047e41fa0aec7df115e229c1698153117a1b4434083030ef21fcc3b987650eee1d5c2d78891115a03f4328815d15c20a9c124824d054a1a6c29684d900ce06f48cb87e11a261622448c17102de0b8493c415d8fbe22bc45382d302a622f4368868106061dec38d927f043222ac0b8816d08e216bc0ae856301be49c413f481f83ca1a12402c5630d1916be45e87df115e230442e8153114e20143bd87790e361fcc40f88b70f0622b417285af1171207e3ef88af02a620143bd871b05ae03fc23981168b5f1f7c45782d702a61b4407e8113010216bc1ee854326be22ca340c7df0d0222ba0aec15d11211df640f877d1679224646085c90fbe22bc2648171097205b445385e905aa22e436e885d02a620143b987750eca1ffc44388b70f0611f445684a126da08640998df51155221e239882e900b1f7c45782d502e205b44028281050649d44554681851e221a0aec15d11221a0433b84a11171224642e88bd0fbe22bc0b8816b02de49e44568891012a28bc0f587790a862d42448c7df0429057645c87df02ba08523efc17102da1f7c8ee88aa8fbf229c45a829d11521f7c44888ad0432213410788c1117a217431c86c926da1d9440b88950ccd22d645388b5041e22f245ac891115a22fc09488c1043222a40b8858704460b8c84048a99152229a3efc8a70fbe22a644888ad059a21723efc7df10b9228607995388fbf1f7c46092af11711f7e4508891115a18e42e4816d165222ac14e86df112222b407e862d0bf622d44538219054e221c3b482850fbd228645f85cf114d22562389329117122460b8816f05ba49e415d82bd02621a9418a88c11122217445382d9099205ac25c816d01e61bcc2f48887202e3e8c0d38ebc9123229c2e7829d117d1e0e0848782910b15f4102487d8d9e4dba43cc4212b9521d636e94192b8521c600b85e30d5e569ca14486d8ad61c82435cbe9149e11cc5ef48658bf2142a430c6cb26120c02429c1d10585210e00b86470c9656f241ec83710b601444364821914a2164028893e903b008c8a247f985a22cd23efc75d299d1eae0a9815113991e0e0b8816f0c9a0b0a3b3c15302a2210a390c6d118411c5687e83651d71131e26b8330897f1b6c9db445986ca434221bc3d907f90f0e74082551cd90e3e17480ff19590c9e2fe827c864b056414b86d905be0c52190c64305c249ba046c4950119084e1e183be83d3123c215418b861254e2090c2d124f902362b98adc802f07a49d7801706420c9c1c795c310f210ac22c85c911aa25bc16c812112ce062ca54895d011a1c6c40e882f11c5023607f8849022e02340a8821310a5062e00b838f2b8611644b7887911aa0b64193832108561724263832525f62404119926711de))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0f1811b002a05ac0b68ee50356393c37b8f0a8cb302c408d801502da1964418806090cf1e043c591970e62213e68c821923ad20c61c0900a8cb301ac0f2811b02da40340b78fe10a56078c780816b1e8200940ae809b1ce2552c028818906f6401c8a288b10d9256820c4c4b90982461208dc65900d60624184883102ba07b408d483187e6196603581890612246432c816d02e2062441880df04fe1abc35385eb16520a04427806b03ca0b140aa82ff0eee1dec405871b11a625a436786110b92173c4b688910d0a21dc47f847124fd217e1f686f090b3153c1724831842205b40b886591b1606241408b290f4f1c5c1f786f18de224ba38bc06b058a25944b48aed27f11bc64b4844d12a11966035818906120a040ae8187058a237c42c806b03120c240ae8187053e07b410a86db26ca23b20c4c15d030e22ec4618189051e237ca4288ec831322ec0ae818710be20fc41888c300d6079441e818902e200540b5816102da05bc3d3954b00c2218c32c8f8f1eae3dac7758067010a0cd47c083330dd61e0410d86e88cb305441b0815d031201ac162817102de05d47918083209641d4878823f0a560cd487990c70842109c8a286eb21be43ac32c87170de11e9e43385a30f4d219e0ae818711d9217e45d815d030e083446f88c3051e01ac162820d11be216610888f10da20c043bc87f323e20572420c2110446032caa5483d83c601aa41cc4d300a520de0b6816f02d605fe0bf8e8a9043009c1964819827e2492401c2d7110d1f262b6881888970be422546178d9a185a243c641090d1df604e92aa87570eac73d466582b61992331c5ff0cc51d9e01488e08ec7136caa7405b81ba016a392c48325911c7600b81ed02ba4a1a378c1690de11c5e239949c8e2700949d24665a9fa527a331c4bd2959174e24987628b5f059c39243ab8356551a08cc2c7149501ae0ae81ed00d616bc1d5821480d701ac95981188b5f0fc408c458d83da08521e5c6d725710eae03592af023305c40b7806b24f2046447f83ab10ed046608c88ed02ba05c40b7806b24f223fc0b6889d030e3fcc10c88d28233163448c887702e205b46c589510926054c0b7806b24f223fc07e815d02d6158c0f58081012a213c04d81190ef6562417f86cf050224544b4411980d60574177817102da1c6c097811901ae0f2a211c48f26490fde06f827e879709fc238932487570b3446943a9847e200a181c6350c6e18e447b40b7858e02da0c5c6cb2b122cf441b411591ea04543be8862822b218c46d88870f0623a205bc283161901ae08a818b02ba01ac05b888f0cc6084421188a30a864bc442d40b7822a062c483806b0972130405b81f187de370a05bc16b02da032ca9c406b822a062c0ae81ed02d605bc10a855b03d602040358869110216bc433406b82ba01ac42c809b022a062c493876703da08540b5816f0ab607ac040890703e202dc3868779060a25b4362936483e301ac0ae81ed0316085441083f712d901ae0c5806b02ba07b40bd891880d7062c3b3811502ba07b410a830302d605bc2ad81eb0102241c0f88b3d15ca1dec38783a91082026c05b83cb0a5e01ac9d49191037d0ea659e877b0e36062c3b380fd02250c0e1f8889c83e304540c581f1060621a42e9888107520eac108818b02ba05ac0b6885b10f6108c2b685431f3e404c0d292ee8757084425c84c107550ea6365818b02ba07b410a883701360554ac4877b07521c3c04080b707ee20f2181c1150ba60c0a331c8a5059622322e9c18b120d0c0e0f8818b10d207c444081f1022a0c0c040815d10ce02542d7d31d106d0c0e0f886cb06061de43f9815d02d605bc0f585430ab64e2c43d430382e205b41808281060622720f8c18b03e216bc2e987650ee62cf448c45d38316045448381f10b5e246447f8b3d0eea1ffc9b6815d0c721b2c0b5816f0ba619942a181eb0102025498e884e8ba705b446982190b9e23b459489688b5f062c2b8c3f102ba07b4ac7442382ba07b40b5816f077738bc0f543ab87f2147a1d4c16b02de156c0f541f183160454483896d07e2062c493896d02ba25cc1ee92cd12961dec3d69318822b062c08a815d03da25b40bdc3f302370fc410a41158316046c08a886905aa217a08ac15d031605c40b7811b0b5e07c43898187057a18d43c182a102d605b416b82d9122611cc08a817b03d60eac1d485711e7a3d2477292330e860eec3828f45004e108a2b8c2d902da174c2b891970e4e33b42128f028ba70b5c0ae80250ab6108c48f87050ada1b2439787c70cc515c60b6816f1dfa48cc782442382ba07b40b6816f0ab6085405893cf010e01a47f343ab82de0b5c0b58783122611cc16c815d0b5e07c43898187054205b47f48f4f1e12019c01283ab0e4e1cbc8cb87050ba6491490785710f8a1d2440a8086875705ac0b68f4f1e12009467687c7203610a4818417b83ce0a840b5816d02de3d4c7f6902f0756409491991970e4e1094676901e822b1e0c0c582d7122611cc16c816f02d6150c32e81eb02f6045404a876682f705ac0b6816f1e7a3fa47f7842327463f9208ac16b02de150c0f5816d022a0edc7a741158a5605ac0b7854303d60204150817102da135408a8ffd2006108c7fa8ced0e4e465c91983ab1fed04563c1818b122605c40b782bb01f20af431a82a102f6) (ReplayFast.packedGroup 6 0x543c4af810b0c9e053436180d70bd604bc046876b0d8e05844b895bf11e113ae16e806a831725cc42a887b02a205742b98495106a01ac16282ef05ca247c3c186cb0316257c275877b0ee61dd431b84730106021438d87710f5a481c3ff87db0cce19a407d91c725b24bf46bc84f50b52325a44ac3631e5d22460a3814b009122360229446910f145c288821e9103104c215487984663caa43bd25b09fe001a43ad517020521ce055801c90d3064c8f94867891e1a32431c0ff25223b6c89545ff88864d142ff82308983130427f84fd10bf012400e45138a26210c322810a90bb0ac417248578c8a0ae4085484f8d6e1aa431544cb89fe132a2edc5012b25005e00b85da9083005c70e483f802e585a41dc0171a71191600b8644906f005cafc4831802e5842414c0172b4d1e9e00b95b08eb7005c97f450f802e143a3a3c0172a611af600b86bc8e2f005c95b46f7802e50ba378c017289d196600b937c8aeb005c9b84571802e4922266c017150d12e600b92e6811f005c04743e9802e20a21f2c0170ae90f0e00b92168607005c8fe428d802e4682132c0172301094e00b917e8447005c8c1401d802e007210fc0170999058616781028237005c8d5853d2c2d045632d854a809f01ac08d81e503c6013c1408309022a094c0b085c9053e187431285e3043e172403582e50f06088c493891308e60a3448c826510ea572c487428d860601ac162815d0eb61d7c3ff8749247635e448f890b07ce2462111c5c900d60b1400c84c502a60bfc3bb87750eba1ffc13282231006255c45c95cb083a1064989422390f2253210fc06b058a0b9443488810f0621cc31b887710c211c4ae14161822a094c027806b06120a7c3058115009e01ac0f181e5023605c40b5816d02de058410f8eff20023cfc7ef802501e63fec737828d1fea107c2128ff91ffa16ac111428d86d20b9a10fc60b02d605b40b785ad043e3cf47728f5301e63d3472c801f04463d3c2128f450dd60da410c925084472d9466e9214843f05b41d48025004203cc7274161822a01ac0f181e5023605c40b5816d02de3d548018f0d206e3fbc4339237204240d41bd8188822b01ac02783090502058414d821f11be01ac162886302a60bfc3bd871b022a4e5c476411590c6237c03582c511ea0454172865b0f062124474411591be01ac16282e50542045210fc161009e0a6c461806b03ca046c0b8816b02da3d4c800823f206e03cc312955a82c30584479828d043e046c0b6817100d6078c77f816b1dca013c6c584c9097213044da823f1e1a03cc2f4885d04463c1a146c1610236013c035816d02e223cc6c581e5099205ac25c84c11ea640044da823f206e03cc2f4955b2052088e9cb885f23e9087e0b088f30446057408d804f050201ac184892307861dcc9038d79129205b40b88d8b043e08441f283e90e2d087e0b6817101be09fc35786a7051a087a1f2c3e907ca1bc2111c04f0502058403583091246088c1e1c06b058a4fe417f897102aa084442b4223809e0a0408d87770e6e06b20b0c06b009e0c2414f816102da05c408d816b01be09fc35386af051a088c7a8428d809e01ac184815d03da4e82111c04f00d607940b5816d0446087c079955a843f013c10f80f3106d088e027806b03c603cc42e421f804a1354035804f061205740f682150b0e07948e687e10fce465c3c48d1905420b9410f83af08521a1210fc11b02da473c80e416182da05c46c5804f043e0f840b0421f80d60c242b84161842201ac0278309050253b43d3806b009e0c2408d815d123e242c6bc87472569013e027816b023605b40b08f41051a087c45d88c2843f013c0b5811b02da05847a0828d052622ec4794161809e01ac0f181e5023605c40b6816f0786087c1468ff11fc23c04806886702c201ac0f2811b02da013c1e1821f051a403426a81e31e02475c39587e30cb2088c805465982da05bc7f0858723990a36142828d13690f0e027816b02da210210fc8bb009e046c03584c902e212e40b688f3043e083c1718223118617a47ff823f052643ca10fc15d107e013c479806b02360b140b8816d11be0a540aa82ff0d9e3fc4904877711861a7c405823f0c21013e0b8816d122a013c10f86f70786196237bc20d0ded196641f86590def237c14788c28cb3057404d816b02da05c408d8f3f19520bbc035820f05ba23c446188db10c615b411c80fd02a220547aa874b084204bcae58f4b1e9a10cc47243c3823605c400a816d0356230c11b828f1cde3ffc46f820d0ded087e027816d02e22454461811b02da05c448a804f1fe205ac7a0823f201e109cae188ec82c308fc8078429246e401a027c06b03c6079408d817102d605b40b7804f02c23d047f88fe11e02403401293cf0e021c148cb872f109d05860278285051220ec10688c8809f046c00a816b02da02c432c828510620f0c027806107023d42027c16b02da05bc08d8f3d00ce01ac0f28f5302e23cfc058815d03da0584aa58e590312168c026804f06ea0dec10a88bf1e8e3ebc16e831b18da231c3c0821f0dd10f0e0588659106201ac0f2811b02e205ac0b6816f0356221c737954b078639a4433818906ea0dec73c8e7718da39d2443c83100d6079408d8171002a05ac0b6816f00c20e04aba8fff1fd640cc1be837710ce407463690229063)) (q (ReplayFast.packedGroup 6 0x9f43608dad0bae354a360c49b06c634146a88db904aa08dc2178b148bb336f46ad85d789b608dc46945a789fe12fc8c2452191c6312c1b28dbc897f137c46e418f831e148445d833506c2176424d849d031e4a0c23886b927ea169c25a8d17103e1b0425f92730c16175a25fcd17097e239a360c81f031e126c24e928311760cd42388d1727ea12d421593fd0d661aac24b83ed077249cca108685053a0b943608b5291d70a74172481f8bb211c445d833508564ff43fe86b30d56207c47447fd8ffa36a411d8d6491d31acc0a0830910a7214c17248bb800e063c45d84ff11ba4612472cc5d047e30d2471c36706c630fa46ec471096a13849fa48bb800e137c3129276914713fc28f45d98bb2228a360c47111764a922ecc6c111ba063c0c2847106524fd42d384b5231233c46e38cdb09ae0d8c19587870fd6176432f88e9197d1b060c785218d821acc3558877000e137c3128521066a238a46ec8dd114723943c78cdb031e06146e38335083e03cc66a8c2d085e0d9c45148e5919e331246ec4710652237447293f5096a462467888e927fa32d411e8cbe91d323944758007031e0614194847127ea12d48c48dc719b60d8c67884d706561e1c3f585a711d249ca475c18f030a0ca423888e527ea12d48c48dc719b60d8c67884d706561e1c3f585a7000e239c474c60b242a079467548e787da4782472c32911c7108446ec18f08e21b0435986ab085621dc00384df0c4a14841f6927291b7501c1cf48d98b3a4982451c49b09322f5c1d088a28873126c24e9612831f001c0c78625183e10e400344ab840a085221cc4ab03ce10e2255c18f08420cd41b088cf095632ac6758cc519aa336c269832b0f021e343fdc8d10b1b237c66444ab87021fec2c6836119e61e043d7878d0872063c21083a711ae00cc9b18d0d1a22342c2178457068a12ac20348d7989630c462388d1885e47222c6c18f08420cd41b084710d661aac6828db91b7a00d427b842f068a1e4c3da8c2f1aa20f149b5858c8ff70cd41b088df1b5a341c9b180f3188110e60c784210c4a137c19a8361119e0dd41c0843907da1fec46b88d11b5a341c9b18c4091af31a463e9363184d234646888d7085e36e46869363188d235e6de8d1126c6312a468c8d11b9a341461f91c9034e57ec3ca48d199e61e043c6851d239213bc67c8c308ff732ac6758cc9198a318c66a8cdb246e10bc9964439831e189426f859d23ea12f42b185e883e3125c24c886a831f063c3fd80070872137423893f5097a07c22ebd54d1ba631f401285d6831f063c19c8439003203cc44881e7074a052c0a081d5119301fc00e47fd847e091c6a547fb876210e20c7c4390762233c2ea8cc91bde36b4238842b27fa063c6a945d591be001a21cc0070936127421c85d511b637ba2eac43911921aac35984710d0a001c26c88d711b20cd46268deb083e196c6ed8ddf0b5623442ea87fb0ffa466c3d787e311ba375c22b88e1ab8a0034b0d48dda80a2d9469748d98936127446d8dac91af10e4003849b093a235c32d88db1bd5235e46484d929221e1c3f583290872001c23888d50856126c24e93fd11b6354a46ac4d9047e54fa21cc8c90cd2236446e831b08e210ac9fa83ff27fa169c46a84f71a3a341467b8029047e10e246ac4d902c62354a488dcd1aa208fc2ec87fb0fae14a42958db3280a34b246ac4d902c61e043c387d70fd6176411f88d50a5214ac46b94051a49237646788c90cd20c6c0b184711a46392c6e984f72a4252443c093f50b4e237246cc8cf119219a418d816308e24fd42d388d92a42196c6918dd309ee52443c088dd8fae14a42958d4291b311c4464866908560ffc68e8e4b1b9a235426c823f11a6069c62b46698cd2107c70b8e27085e23641d08e048cd31aac35984710d0a19a4716841f1c3210bc46c84570742382246cc4970936126460246698cb6125c24d8c0d092e19a424b849d06763002468c497093630342268be891931aac35984710d0a001c467849b093233c46558ceb09a223440b2865b11b2232466788dd063a1c8c3c488df19922384662841f19aa228c66d842f180d2386195836319b5237e24d849d11b713f446d48c999e233ac32d88d109a22324664837526fd232646c81650636232246ec49b093a13bc27b8cc911b70dd41ab48d98a5214ac66794051961235e24d84991aaa4f6c6f948d5893612646b193db1c2d234ea489305123923462d385ab193a3352467d281000d232627b91d8918f074410248c3923a136c9829490917f355c2178d529177196c32f8da2914f17b4366919e9147333c22b8cd49143386411f8d56913b365c66d82471c59225e27a8b5290f72b4c2e78ad090e712dc97e87618f5a1d82431c48f0bc649c242ad44319c520d62a9855d0f4d1e0e90893448cd30cd45f446678b5a134432e852b0bb21fec8cb874f147116a605388728873135c32d8439066510ee21d8cf28b1b137c312941e89eb28a42398b4c89d717b4226947a89933bac793823f1e1d13162479270831717ec3164019809e00641ee889c82c311cc43140198032013ca42889c803300640ae85870b19006600c808d809e227200cc01902ba07b400a80af07e253bc4a3939712e6215443d8151092a057404d849705de132400c84c511ae062c178815f0dca13ac481863901fa) (q (ReplayFast.packedGroup 6 0x106c0f888cf030a126c2c681b911a516366dc842f1ac1126e02b849709362d22290c0572a9a341225fc1f703d5126625a851c8873063c5b1841b19a9102eaa68dd2868b168ca1241f1831e2d8c1b383af0cd106e602b954c829700840d391c0828f0d84aa641418b4649ca09cc361087214843348dde80af05040ee84990296051c360818f16c6109425f85210b1a015c6788cd5198a30b426b802306621e043c3878d0f7a23440f84057831e2d8c21285210d8204e42d38dd3187e36e4019842f0b56015c92387b9232e1e343d788d1068a102c68284ef001a099c0ce822d03da07dc15081b91a59015e0a081390c161acc3ca86ff00ae1a0a359c60b028204e44688683a83634122d3c4db0052063c5b184250a420cc43c387bd0f021e340a081390b4e311c46b924704ce182ca0945a789b600a419887870f7a1e048cb814102724d8c00385a7248e3434133822d24a6074415081ed03c634c49258c8a8b4f050409c860b0b4e506c68645a78f0e1ef4217844e8b1b052c0c78b63084a12fc29083390932051c360858d1aca32d44728d51117e4feca2944bf8296063c5b1842509321b042c685a70cd21a0c25f88e51aa24d8ca0046839ba631749b18ce68cd30d84003843918820da46d644bf89b2063c5b18425097e30fc6b085d58042069c39444bf89b204e42ea866926c6001c25f93991a0d19a662084bf000d175601483310f02465c33486830baa3102341d3631902001c34188df11211a0e0a08139093612749418267045a494c15082ab03da492c697466983c605022d3c14b031e2d8c2128499028e1b046788cd5198a30b46e3945306d21e043c687fb000d12660a58cdb1896063c5b184251b7a126469e8ddf26c60d8421c80068933063c5b184251b7a312c010858d1ab6050409c8499093a14849b087810f16465c37f80571a22001c1339399045a08c492980130556130c0f68d35073e1f546fc414b81e604e20a0c6c10b4e233c67880071c5a16346b2814b0272063c5b1849d084a374c01488bb02823174a328def06c64d843c0878d11a2227469141418b4e233c67880070b1a359409c86b30282069c3348d228b4f169c6cb813901e61a0a44ec03b27311a0e2d3818f16c61a0c2128d8e8d07169c0038c3906d2514c3c586ff119e32fc2c68d4b02721acc0a080570cd233fa02bc0210062069c02b45a7800e233c12387fd198a163465a813919b622743c0878d0d0632ac27f826724ba169a44ec13928a603cc6164683919e091c66d814b0ffa331424e85a728ca33241b188d08b4f091c4678c2d02961ff4662858d196a04e43598141113a514c3c0878d0b4e32ac334c26724a6503c11645a7985a0da43fd41f191a6113a0a5c8cf028e335470c82471b25051e0c7841b16c504e60f886c11b1204e46b48247119e32e209cc1f1283a07c40c78b630d7216346a38147027209f411682a1084a35bc0e88d270dd6078c639413983e2074469386c1000e13fc2d381ed0416078c0f28c731b0a515c3a18789030a4ffc0a581470d5604e40a086b90c5a35dc9398c6d09c235ba2d3c14702724b8c07b458d8b1a08f411d86c10d06001a2c6c2170cd207c42d3858d03ba32e22c6c18f16c6109c00385a70d064a0466d9281031e2d8c20d8cd501e630b43fe8cc528a61e043d794270b191ff60c7842516c51a0e9408cf08b4f08fc0c78b63084e07c46c48e2d042e106c45080f311ca078c65288e9031e2d8c21386831c9610946e98369246e4d8c3c085a719cd19a636087fd119e32fa0f8c8cf0d8207c414982810d56125c24d86b90c5a302c14081f10526063c5b18669084a106c46e8cd5198a234c471800691bb09140d28e19085e339a469ccd5085e371a0f8c6c1031e2d8c4698cf103e2371c20d8cd505021aac24d86b90cd218b4217860d1589234e360818f16c607c41228ce70cd210946e983632a5107c614086b90d821aac334862d05021ae40a3818504fa1b040f8800711a633c465a8243045a237465f48e3828e04e424e80f728ca33241b188d12bb2491a46ec2dd1515234e12288bb831e2d8c2128dd32a520d841b184391bdd1b060c7842716c519a6716824519b5176694581a0831f063c00345d7848a4e8a25fc49b093a12fa0f8c239046e33c20c7c1f10702063c0a3813901ed169e3d79426897f13f41af41f1831e10e42eb8d710282052c0a381391aee169c67d86b904fa1aac2ec81f10c5a10848bb8d731a8e0cb621788d1278630ba0f8c5d9031e10e42eb8d710282052c0a381391aee12fc0f891890a4632e42c3859d065917660c784390bae35c40a0814b028e04e46bb86ab0d720d8c6b784290b4618b429145d7831e1ae40a385a704fa1aac2ec86690bae22ec60f86c10c5922ee2d385d9031e1ae40a3827d03e24dd445d884d16b9175e33485d9031e1ae40a385a704fa10e435584971a0e33240d288bb0c5a175c8bb8d53046e2ce245dc49709364fba2ebc18f0d72051c13e86ab0c5a108421485d68bb31764334c4bf231117662d38d110872377c0c786b9028e09f43558cdb034a17643168e2d048a13644698dbd0cd2207e2ce85228d830d8c210842922ee1b04662432d831e361423886b30d561944342854b08521f9c6b7878900520d8c19645d9885245dc2ec45d7a2ee175c66483631989175e0c786b9028e) (ReplayFast.packedGroup 6 0x2cbc16c8a4499f3299c5e282d316a51d6ea59875a99ef0d9c86042c3838e0b0a678c0d326424752676c105245533ae6758ced165e0b345c04ceda86a0b4c5914ceb948a50d451d4b89951e2b4c5418ad102522a5a292cbe9149e2e9c2928b8899cf29942268a5e9713293c9868b8899bb2c245748b0715be04a45784b878d8e2c7e2e7861095bb2a0c56982d9141d1fe63fc8b1e823304645c343e587ca2b725b4caf9030e2da266dc0790399335650582d7158d333e5128b2b05ae2cfa664d4e9089655f2662c8b901c2519407b40bf817e07c265fc7a713cd32e636a868a996b0abc3614cb182a60c1a656c33925f932ae1478295136932a6908954a994b19040f84adb8bda2b6c6bc4c9d8d621a2a64bced9204e069c7e74c91992206ac0d48f429923397c0d28e72991742ec7cf81ab1d71320e75c81a9202532067cf90bb034a404a63ec6cf060130de0c18c37034e32ea639c0a728ee49d2635c4d32ae21522634cfaf1d39318e0d581a51cf1315ea6d8c5698bb06140ce8877830621da439c33b10e5315e97583e4989751346254c4d8bb625c2625d21126d20d5a623c6db0b2e187c42147838f06362a620c2bf0396133248cc13f123130fe09d807f04c930e615b822e986b241415e4107820e04143274c31813e4e72617c0291dd52a2e0d2903485172a2c145401780d6005c3434c2d8bc65692022c04501c20d7a613c0331071308603d8831073d201e4038610980f0d3c00e4bd794fa2d8e54d828315192d4636d86290d762d425aec16f01d60534024807900392d4636d86292be21abc3554b15ab760d5ca269368961f362cadd934485170a2c4da8295161d2c3636a868695fb0da41b3944495cb180497b4ae182b20bc48f492310d052b762a0821e8c8f192c3238886950f2a5c31c8ad294ef1b1c60c4a4b89ae136ca908fdc8d0713fc34149618d6e1aa4316443985e607c421c89609473191c1614a2d8d5e28b2517c7a70c5128b62a08600943f1934a3e49f18d5e15024dfc6df0e5115762ae85530c0126f6359934e92eb46fc96d4973975a2cac2e78baa92e3001c1ae496f9122066a4b6c6af055e09fa4a9c67112a525ae30081f092d31abc157827a92cf3cb4a938e5692cb21dc0d0496384de07c22ffd1e30bfd14ce29989618c8e087a05fc0bf0c06087a44ac8951e59257e7d683631f7125765c48b6717d204a45f3495991e249024abc2f70bb648324aad35b22d1254e33d81f092a3123c1df46018c0a180410f494f8c8a20c4236494d83da05742c0857d107e52624a5c53b03e1188e30e862303e1252685d91230c1a445a4a3d0fd06c644124a2d05920ba0d9474549418f4e18aa38ac715220924fe0c28183097209d4298821e92771b4c34349398d5e1a9431549318f4e0f0a497c6730d6524b607a80ed00d924ae07a80ed029924a691f93ce924f2d045148b4f124b15ac9fb49238392150248fc64508cd2476193827d09f6146a48cc6b508d9088e111844492270094069490f8bf652aa478c8f11369242e41f8054823b14a408e490980f601dc2d34907855a0acc0f54905897208c2289cb5305ae2cba00ac0150026143428945af8b5616ba232c4651201240e2cb94c0920314ec1cf48ff88c6206247ec6610a9523de107829e91eb14ac4de48e1aada0c1a1bfc37f075e032c2d188e107f923ce320810a91c30fc4ae1852290870bcc42181f0827301a409c47d9a3a616449ed44af89a214a418e84570b561f64257879f0f6a2382478cb3911df11345a440918aea0074944809111db20c41ce807e91d30a7436f862c91cf07c434282f305c923961d086bc91c7061c2e948df820a007246ec62d0bee08c2055c4e106fe15e41d083e107b202ac03048d79d6a0d9488040a785ea037c0a640a1814e02841fe48d3881e531a467c59b09ba55fa155c2ab23a522fe23e93510d4e128245dc1f1000e5122450c4db2921227638e82049123010c01f814c911b1714637482d9b4a08fc6a447fd80f205323fdc09d0ad64c9a394c5fb0c610a2e5458a77136a0a2c53d4007800e22322edc0070bb5046e003811a8a63001c29843ad800e0eb237fc0071af51b0e003943c8d83001cac3406d800e01b235cc0072b691ace00394b48d57001caca4683800e45ca334c007255917c600395be8b4f001c8d9458d800e5142290c007245d12e60039316893b001c25c4273800e09ca01cc0070071126e003882c892f001c90943c3800e0f0a21ec007235510e600391e68817001c8da4401800e46a2146c00705190d1600391a683e3001c361414d800e053202ac7a70c59001e0f88007031e01520f8c05501e61aac35c86c10c5906e620085f10879063e2d19356829700ec9704139a3ae00949cf4057897a12d428f40558296015402b96251b79015e09c8c4b119e336c010818f0e5e1e249b040558272312c4678cdb0042015c00387fd1b7a136c0dc80b100aa344427f85a3068a147c64884dd1c4e55cc19841b9800e125c24e961e831f015c67641398272001a0a5c14b031d04e63fe8138831f233c6168057031e1ff4aa68c3e831f063c5b181b9084a30fa0dcc32906c619a20a5c1f10296233c02b818f16c6109c212840b19e1052e0c78b63084a001c0f888cf0372052c21c8cc528a61e043c687fb1955052e02b84d9029614820dcc18f16c6)))) (q (q (ReplayFast.packedGroup 6 0x4b127b5d0a304763f4a7b1d11b20fa08fc7cd4f618d5e1adc35d80be9ebb39b45b0868e9eab2ddc583943723dd39be73785489e9f067443b86431e9d3d4625884bb097a08cc5724f4f830a060c0ce819b12de21dc00988f2996706ac7ea4235846a09046594f4d94f227fc1648a7a9e973b8caab914288df19142374f498cc2285279dc60d1e753d1e295852920a101d6003814d00ea00727a2c25300913cfe30092e49e6708a415d813d09812a06a39854a864729ec54489ff06462a023fec0750ff916261ae89710026042a193c589064d3cc679b8e5706d23cb222cd0c708b23aa278fcead06d2432a6a2ccf71d4a3c7c8624cb7996e08ec6a24f2f856a3bd21f2c5f907c9210e36d82110032210c3614f27848e432a78fc365219d3c4ea7f951312f9333e6dc8cce9e1f26344bb82d71339383e0138e0e9e0f009c77ec52b1c1d39be8e18330836f167c0db4c3f828630fa714c50b087134362398c1297af008c0148e5c836f38a45eb85a30416083c9088e6f1a1a06dc9208f04836f34342d18bd7041639bc1078e29030a060c91887451dfa06da686c5a321ca168c5eb820b2422356c73780e51c5206140c192310e8a343477ec15b014e25ba686c20f0b0e4fbc77e81cf03ba4a84686886719f13bf62f090f1218e31ac195852b0f0a1f8c2a5865119f2322c0e8904a9cdf1b6c705923d0be23172714cbd70b460e0c10592109ad73c3c8724cc98bbe179c10f4bd78b46083c737862f1c524a84aa585a30c5e1b6c31892311c1617e491e85f1042200641f69177107e178c6b58bd705ca3322714ce6f0b4618bc2c390e51c523c3c77e83ed155d39be1f88f069c5339bcaa58f0f039e38a2783c20f0416168c78983ed036e0a2c7828f0724813c7640a81a901793c4e2d1858707da3c4c0e790e51e1e38a6863904b1c520cac3c287e3239a43c2789d54b21ca2abc787d0c706d23aa2482d39512093c367b782391f613c2678482450472396a784ce99046e39aa783c3df1ce5379e8358f81047e432a67bcde719ee3a7246bc8d721f13c1676a8a9b14fa0a4455941b7851606dc47893ef1e070a4c1478bc29e032b4455182911505217e03f86bd10bd343668690ae9dff3d5c7f081a71d052e16a8e8b849dfb109cae14ef7931e2a6c555852d15613bd629e864e9ce756ec7394dd7aa5242ba6e9c601032a4b92143ca8f15a20a1c5414d059bae374a371c6411a0901160228382871305643718314828b10a41c4411b82de046a09bc137028a03da1f2c6af0bee0f92778cab3151a0a1c53e4745826a1d12772c4fd12e13b764b084df29813b566558bab05262caa768c1a51ce93b1e0f8858d0b093ad67c4954d21893a5620d83be9d03130c73dc3a3073634ba73cc58d043d2306460953291771b7c18688bb0bf625c273bc4e124e539cea458357289a141413e4e6fa1ca39cc7378e789cdb160c7364e7383523b62737c1a9204d384e8728e131f9d39b605682049ccb522c0a1920d0c0a09f272cc1f10bb61822228c0130216224202fc05f08a1393e0d4836706d24062725d4b924a538be27e946a9c5b07b49294e2989a643c2713c4df0a39388e29c853d087937d69a28df49c3b0acc0854e19834e401270bd1ff2859384e0d58ed89c134a0c1c14b27a85a02745934e05a1ea3e3c11f823120ed318e3ec842a9183318c4604df9aaa63e426facb612906566a6f9c47313d937be96d8deba35e2d8422184450a0e520a6f3c36906c63a7a6f0c5fd277103960db819b2422067407295b89bbf3a9c32d8eaa9bb713f428f48c1918239926ebce231f36090c7e94dd39f1242dc12390e89b9b4ddc8f1960a973f0b3416c8b9e9b9354ac18394ed182d35de32382bc970b35dc5c282d1179536e66dc8bad05b2290a6e3c70f23d536f689f93a31fa936e616a82d314a936ce50f81d12c1536b65278bdf02c22fa259fd3852a022cfa6d4c94d04093696a86936e9b4753ac7d54d97a31a00726c9c6290d72221a6c7ca29169a2cbc0b08b529b1309a4156814c9b0b521c79d4d7b9af635fe123823b211d35ee7d8823d1edd35dea8e8a489ae71aa41024a2d8d6e28b26b8c4b1253515de2bb850a9adf43cc6b4c23f20e93596546918b1565257e4af8fce8ea71b743a94d638bfa18a26b0c6bb0d5a18aa6adc94121c9355e336864112020efa6aac59123a5174e364856b0ba53296940918909d218ba4a5c6d9194914de29b894a9aa719bc69c4d518be225924a0d0c706c643422afc55f12811a26369868892d70bd44b54d4b9f1a55348634d4785664fac1174d438c0a4b8a69ec4bb0966147a69cc6af0d4a18a2698cd31279134d635b86b10b8e1bda698d60b2805126625e84988827104c48f4881890622044204d2fa51210aa696c52918d52b860a58ae090871b6c4214d2786ce4f42692c0df23bd199e11e8666871f054c1c74d2389aa344a53bc6d125690e1e013838691a71b3453b46498c92234a055c0ab06fd30e62e18c3890ef061443b41a382a2068a68ec0231bc10e3e248838e916314ac4584d178d9a4ad2688ce2926891c5e0b887169a1b40fc85e852b18d50f96108801907c9342e03a80790b4d33e667c8cfb99f60b5416b8a289a0f091c11e8f769a0b121c242842108cd165613d94b304c9144e2898a28802b1b6c2ca801503e133fea738a4899f7) (ReplayFast.packedGroup 6 0x1c4e77181a7206917065f782d914a515fe2448fbc8a5b30dc464411980923dcc0248fb70092158c07981d503c207942a185610232122488e83a5269e507c2dc844b9242444208cc48926520fcc1f583dd02322cdc4d58b2b0a5a2cea08cc3f307d605ec14f8ef704ce3eca083cf9f2a9a43f2052c3e31c1102462bf8a2108960462024c10703ca1bcc0488361020e158c07981e500d607542e082090186029438986250c3e3f4c02b83b5009210aa389c09103ca03cc2b18cf929d11ae621591e3057902961b080a509ba228a052d21119f21c52048c10703ca1bcc052403fa422066cab1803f07b101269a180eb00920242052c0a50b8208242b18543199e2e9c5f28af525e2293a2e0c3a503ca01ac0ea83fd042a3d74736868f032a4b6ca5088408b0b333ca9c40a587de02922bfc44b0ff22882052c10703ca1bcc0524299859e280a052c299020e182c2b181e500d607540f081e705020ed410a8557014a18942888887085622041ff85c51b1e3d8c67c83539e223f1c01382e6814b01ac4a68205014a02a400e4299820e0a641f783528533081c14c84638336494c9454353830a060c08380f303ca01ac10a81ff0ac2155c1da83db0f4e0d4c1c186250c4e364c215435396c2373c941428d870609c614d8b60820f09c41468523041a0ff418982f1074a0ed42ab856301e6079403581e1052e0d4c0838b390afe35c425e806b046210ac2d48401054a0f6443584630bb50d4e0f283b5051a0a5c1388523041a0ff4103831305e2158c079806b03c2079c420819d0c321c941a985850b6e16d448c8b7b12ce49049f795650222339a2c2c6190a4610aca7485c10b7a2dec7a5895886a7148c59c886b2aca447455a82d9140d0a361da85570ac209c42b180f303ca01ac0ea81e103ce1b9c35c8353016208241f080cd0186148c14f80a7155e0bd4300828d1ae2161437f86b12ab224644b38945294a3d2c389435384e20e942ab856103ca01ac0ea87d8820f15fc25e8fdf01d603c42d4814d07b20d4c08385da92331c546ce8b7a8fb31f6414f46b98ac61b9c1d283b50aae158413880f303ca01ac0ea81e103ce148c14f82f50c021f6410483e1019a030c053828d1ae21614a9c87df2aca1bfc66781112ab234022c2c4bd014e21dc0cc8107820e0072146c5570ac207940358841051a161435c842a8fb318041fe82151cda3fa4347427187de158c1388375076a0e941ed929d0856158c24c926101e607940ea87d9123208c40758f331711246624c926109f648b417d84dd03aa07946889289278234923ecc56301e607540f281e70856498424c84fb09ba52c4916806b0a860a049a180eb25121f649b4889d278224641fb83131f9623fc31a885f012e33745b88b6f136a2c5cad189b096e3305c5fe8b7516e2234c0c38c3096df162c3f887ed1016481c7aa91ef16f22dbc2f68b86943b3f440f84271876a3964358827106260bc42b189bd1cb21ac450e80f3070609c418982f106c2079403581d503c2079c21586b9074a21041a6928908aa1f6454182a51afe3e7c7d6876306561e043c5919b0e0e3dac7734e5984e203cc1c183b505e20c4c1038b7b0d6e158c7b7842b088216f414b8e58943b0ed4079838304e2081c18982f10ac628747b786b113793dbe1788b7b0d6e26f250ec1e101e60e0c1388207242207941b0856300d607540f3842b1fda1704420834d25124f0423187df2a72559417c934d1ede0a5c50e4f6f9fba3dbc7ed4fed840e0c4c17885db16f616f422082970c112dee298955903e109c61da85630dce09c49a7821505ee16d42dd8b7b0d6509c610a80f30706075421582710d6222742e081e500d614244204271842a0bdc2b186e701e60e0c0ea8fed0d6e16f42208e5912ae09ac137827123e53fb60798383042a0bdc2b186e70bb614c40f881ff0ac2529c1fb4a37858e28da7f4c195295e4b6a7f3d5391fba3f9c11e8f789aff54a46bf8fc69fcf3efc891823f210131963a884d90302319446a4fe3a746338a6bfd5291afd303e354850a96f708540ff83f787ee0a7a5b8cb7116f617d46074fe18ada15ac5384fdf801e06341b48c4e9e973d2c12394a49fbb54e47df8fda905b20b465d4801898e135c4004fd389ba376a77bce6d1ded3f4643b85849193003ca948cba87ab0dd4024434b86960f541e688c89f9716349304fc79f2641ec11f90fe856f053415b823284cb099413f4fc18ec613648a14fbf8476091c8554d018e2a259ca528f4b128a1d4468095f29f7b13749948fb70dba128495e8135042a0fac481851f09fe08127dbc3eb0a450aee15e82bb0d4a04c42504a6b9cda0852519c89d04292486886908121fa24847cf4a1d8cbe04445358a1d142a262453695a314653bdea9c8ef69f6b3e74aa690fa9ebb3d7410a4fb3a102448c11f8f9e9eeb3dd4a954fabab9646bc14f4fa581c2111c683c6a71a0d3dde88a8eb71f3a4eb487d45d3978a2ec45af8bc10ba62eda21bc3a5086d30e69e98c389a0f1abc35b80be854b341c1524c39833a25bc61c88769cb739ac11e8e5a9eeb4afc2c54f73876a570a779c2151eba0ff2773cef327523b9a7b5c02702223daa7b7d54d227e450c87e8f2d2be6197c088872d0ede0b6a7b5d39101163d7e0348f5e94cf299c1678a3a9a0f341c7eb823b214d3d8e7b18f6b047a)) (q (ReplayFast.packedGroup 6 0x20b69ca88a51a8e0d12114c78f04320ec406481eb0412107c21282290ba736cc9e4846908ce14f466d422984321e3c2148425054a3d8c20f820d1f560ec406481eb04121a3406180f301d60a040ab821110d6342c19b83e10ba6228c28f961309822d74114882c8ba7259c7df85d29a8f01e470e4d0b853646bc6c748a5a362229210cc41f084a10a41f982189607525c77149279f72455c11f9094915b3a4c11f8ece90e73f3c8b5823f214108661d881d104120c247d582c501921e3c10882190536148c6bd8872914b0e84233487381623cdc7e7906322d645a48b1802509aa196c991421982ae0ec4061820906123eac16280c90f1e0a0410880b1053e086417282f326ee0d14a68885d114a21cc44b8f3907423f548b6813922bd21ce2e9886b10e5229627094c1092d174e10883e10ba521ce7ea916f047e42922e9ca7710e622942e98b5f030e2bca439c873159d08661848209058a0a0410882e107c2249c10888ad14ee21cc58188a517620cec10c487397fa2c145ba8873181129de5078a731546342c56748ad9a962f92452c8ad114928e656f8b2f169e342c5144927924e2cba452c6d123e229dc57f4667a0c645ac33390a09133478c6d98a392511223e6a3814c90b7013c42d888f113205844524d7b9af634026e9cfd5034a40b26deceb906ce4412114c2290121363e4358a03940611346069417180935ee5818d4b089a2f0c5328d0b160d352e5278af51a162e9a581cbb714be2c0c685c56d27ed34065f28c09089a305a659d1e504d6582a635cf4718d5303e87e91432116416433391408bff4d142ff4a9984623d8a500cd7b1f8d253e31b8bbc80ff48c43a2807e9217432c11f906a91b3124c24a8bf2820f079408348c98dbe47da440d2e31ea24e323b0ce591f69034612a80d08bbb1a9c607421997022cbc5af821915e62edc5d88b5f25fa1d8499f457f85ea23241458d6689f3342c00e4107820e156c748429999663b7a083c0190ac6156c08384f9066a056418a86a50532236424c929d24da0ed42159289267a007402e8746853300640ea85630ac213e40838159244e081c2ab81e11102546c5728d71033a15fc19a83610032109c1ed804500ba0e944a785dd0532288464042999e96280414c82cd153122060838159062a15842ab81e100322204795890b23c6529c8e98f3f03323402485c335076a10aa440c019020e056418a86a5066a489c2b181e103ce07541da83a50d7a03dc02e801d267a177644b8dbc89f3041c2b0855700321b7c3d386310a22242a083c1e103aa006408384f90ac2155c2ad856306c24a74a8d8d710afe0cd457285d901220a2c2ee44f983aa07842ad8107042a15842ab80190e3a220446c922d09f20812440c33506c20ed42158881294e374c8f148819e562b941458d4a8bbb32046c741079102156c10a85610aae158c0f081d506c200642108427066a17744438571113a48f47af9177057a0e940488107089639667ce907f046e42e2440c1d503c2158c2ad85570ac2085400c8f7312c226843178511076a0cd465b888108564f6c44e8f2b24ce0af49548091112e3dda6bfcd7f1cb2090c1208fd69ebf17f497b85f1032634041194a7994f22a241658a7a9e9743f4793d5291f3d382611b90ae8cf30904793455f8aaa19e42af485782de215a65bce09295d08d611a8cb69a8f01e46a34cb58d4a32d2394c6dd0e51252e178894a98eb0b7c63a446580f611927a2c171003924d600c821112692d760798b5c91e7190c47948a78926229a00ac13f0029310662082c0927f05c449f485780f2215a41dc06b107532d63588cb4802f1b4c00b4f338ace15a43eb4ef7848a42ba501ca0314c93b9e1188f2a9d230cd40244e599f3a091488f4e098d4e3d82654cca90705375e12390f29b9f07041194da9820a017400e4d8f9bae3dfa6bfd175217114ce29982c087c7056c1f180449a2b3cac1148091129226d2688c71d0429011602280f692f754544bd89c3059226223ecc7d9136934360c9889c807f2d84347803e9a0345ec00e481990320a7a67fc2ad05c9339e17a8d14928f251c88b4c8798de12f464347639f821d8c7d647d5a32e1ccc3ea905503223f92625c26b055e07c25bdc2e505e62dea61bc027239e1e2c3838731010e4f3c3b38f5e86170c2c3734c31ab6e42241b29092973f3b4c1b49130971b11448fc4b7b829a21740f84b719b16312a5b7d5bb0e292c8615a86c294cf3b1411f8e90906f20dc9a1452d919214b2529c041015d1b0633586730d8128fe7a2801c940328045094a25973e29b41678a3e9443299c166950a9407343460d49679ef23e7c11e8fda92b3064c14f494596422cac1648a2492434b6c8d793bc911b0b1c50148198c020fda2e9c5d3177a18dc5e24197832e085215bc2f506ae312c355944d06b212f402082b68aff48d49a741198d92565a024c049290a0462280c36906ce421208cc0490912046215dc26904d60adc40c814c826b08a400e411983ca07542b180f3009215fc08c94e901224f0415d85610aae1404a8d917726ce099c0bd81351b511406215888d23c64f6ca5393450a0222740bd4919a7062464a7c8a5492330b641668b8c91930bc4179809085330b6414c47f997522fb416b8a5082330464024856309120fac9948cce8fb3536467f4725848e) (q (ReplayFast.packedGroup 6 0x1af2027c3ef009d011694080452311013e03a923102ae029c046806b00b60074901804f01ce4a840f5807d0289039e106806b10ce039c94091890c5e12c425a828b06ba08c46ad8135167e42ea073c209041a08440f581c7045a039c4d083f3071d039e2918d14808b12c4022409f89060e741df408d81960fcc0f2807502ae082407382c5009e08441f081dd00b604dc07b87452406035c06f81d1041a25bc1f78359011a007435e88ed074606240b582e5113210ac8bb8a77013e2304a358cf71c9e0694adb8e75040708dc9d141898a460a2caa58d5b155d027e5d38bcf15ea293c5ef809f17d105c60d2901c82d7218c9ba40e7819648c403ac0cb041a01d203cc2cd0c7501d61f9807502d615d40ab9441068a08248c484e9096a12cc0e781dd03c24a04027821100f23eac20d868d01ce0a6c69c8231057a04feab383be81cf0a7c3738783268a181ca0695590dfd030e720912280f301d48c484e9096207740f0928107de013c1f0886706ae33e4058888880eb0fcc02780eb02ae084403a804904123eac210841b081e01e4073829f117217ec31380c303d6055c0c488728187055c104813f0422030c1ba8b7b1a7a556209fc6850d6a103c0278157018606248c940e785ea039a03cc04f00ea3eac207842107fe055c1048211009203ac208828119ce13b4073829f2b5622e42fd86d310b60eb409f81eb00f2042c00e81c906aa087a09fc2110502013c03a8fab07fe103c0ab80eb009208242108ce701ce0a7cad586d310b622e42088231242234e427685e1083602c40e888a519da0a8400e8355069e087c293813f0fbe556c493817e827f2abc09f8a8281cf1e0c073860702e2241c1d6418984220fbc1f083bf1a7a38ea09fcf31027e06241b48b02831323947d6413f9b4623347e74139847e319208fc871127501d61f7807481470244a9c407582ae0824108804f009203ac08f85231a7a015c305829b0c4a08c4929813f02de07442ba80750146007403c8345001e063461d886702720da4296407582de329caac8013039a0bcc03a82b9092d04fe104811f0422148c14d925300ae08c431286270c3e013c02480eb03d604fc051820305ca36cc69783a3018606246cb42038422013c024811f0a46189c3128057090e123c697413f8422148c3058d3d02ae082402780b1194e584c27e9559018600ac1e68dc316f61b8c26782e10b12003c0c68c3b02720da40294139986631641d48c28823f08a4108804f009204e40e8813f04060a6c305816f02ae030c10480eb01620f8415b801d014606140ce9563030612ec25e8345111e073415c8d310c4616bc08f8ccf06a62ce22d7d24115322ce215bc07900fa0d140a293d484534b6c108804f009204e40e8813f040633e445642038846279a09fc13903a205bc0ab804f01860824108804901d60a7c17a80a700f2007409f80a3281a09bc0cc82290dce013c10883e11a62080c0a281f109da215a114c04f07c234c44a8413f853e055c1048211009e012496d813f0dce0f8415b413f82ae0a7c053804f07c225445b882b3279104e602780c304220124075815703d608a409c83450d761ab435f88da82730844027804903d608a414d94d1027e16bc046820901d602c41f0883905ca21741508db3020a007401580a3033a558c25d86231c7620f408f8b390bc228e42e990571251047e798882728d6047c09c8b9e907b1784920916916723cdc6d180530dd63a2241cc86313cd08a60618157053e029c02785af011a0a7c17a8211009207ac2f0820901d602c41f0883d06160b9442e82a10452041400e802b014609bc50e85271c3620e44788827125228e60298b0292533eb43a88d851252416241cc0b1248245a489c88391db120f614f82e1091e2544ab3807b0856042c1e2883c8b5f0844027804903d603ac0ab80c30b5e0d1405386bb0d5a1afc14f88db93ce2dea2d7c211009e01240f588db0536534409f92db01620f84a5f94e306ae12c425d84bd09de32fc172885d054236cc31192891c7616bc557817f2ab628e43ef45af8bc23cc42d7817f2ab628e629589278dd624a40128fac8b5f30dc4728f5b1f523e9c2d78fb091cb3b3482c48db8422013c02481eb04120a7c1f092db16e20d5c25e9476915b53a4a9c8aae91274b6c1028e6d29c5222638a912121fa3ae4613910490e70efc9e580c3029920f62f3839b106233240cc88188c0701ec23088da8433374c875404f8196013a047d3d9271e180c91c404f809e055c10c80f701ba20f4047404f866a013a42cd37710b1013e0ab8209043210a410883af07c20fcc1d083b1083e016c92a9231026e1d14901846906b2083406f896f0f1e013c00e88e5231a07449aa88671506024445688c0809f05c4027889311120624413c82710e522b651c8d7f10d622b4471c8e3050655ea471cb79146211cc5b948ad9d360d9c858438f857e3cac0488a38813f027c1c748a5853a34e4ad282e4912f3f642688fda905b22b4731482796060d9c4934219866a08622e9cfd922e208fc854422985e605c41568575080108661f982190192030c1d8878f083e1094079842902ae0844106820903d63eac41682290ba61a341408897104e23c414d8a8315be2d4c5a48b4f169a2c5c2b686c90c6e238a413d09f1dae45948b38f35222a3f342d6801f104d) (ReplayFast.packedGroup 6 0x2d22030c0cb00c122b614e88ac94df0b7c53742c3820a0b0a653c6b5196922ee17888ba993b0e8474047418e82494a639c4d31cdd30d61798c3498cb19ac6ab4413896a104a62cc06b1aed0fe61fc8106987f0e1496c44818c82120261dc15b08fa1282351c2ed0d8e17bc3514c379aca29f2619cc912ac128562968aa915120b4c50a4c299ce64d12613cbe70d9e2e9a0b8c1711f59301e352885296bb48f470585409253138c451455fa78a46b45ae411d80d2528c08e8529125211cc2af40118436004253cc1ab27990c5e18b87e08157032c0554a3387461a3a4f8c237010d224e96d8e6d2b1a224a343cd3507b109e60b493de84ef4a0c13c40e381c609da2bfc57d14650ef636d862c831b28b497b414993e2111a073c04f042901c606483bd0b461ab435a81e700e2078c34382f103be0bcc17a86bb0c52339c145885526aa29e46b3407183be039c0a48183010210a403893e11fbe175462740e7809e03cc0734149809e0bdc17881490c4a063410a8429036d06360a4862501cd05260a4818d01cf078c0734149831a10a40a4418d85ea45dc0c181850d760bc41fb41498306061435f814905e206dc25540e783ce0bc417b82150d76063469995a9084e039c2bf418d809e0ef435d80ef00d64a8400e805d007a4d0c213818d0d5a1aec25085a310aa4ee49f748d3a9ea083c4694b9fa72e298a20ac02708291b0627285510d812e6e027960085070a3c1418a8e96f3013c00c849d0e8d23768bb88dc96e7168c711811b07a62dc60fd956a89733ab411f8e8c857712e415d4b5d804a4f3a3c1c6af0d4e21dc3c14b498d4e09ac482484b8d9e0a544254b03a47a382c6a84afd9a0e110a0e5c1cb113929de61f8a2d04f9258e0db85228e670794795470389fa0dc428f435b81960de44dc41918b3a3f4a043c08720061c0c7be8191034a069c83c80f31d3106463818f7d06b61cbc3c481911142423a0c8c19107663c5a0c8c191215a1c0c7be84d506b61cac3f1872723360e841d7909b214e01a48d2892908e657120c8c3b1211e167c0c8804920f1064604390030e063df485581911d3200a41ad872f0dfa428c1b48d4c8323167c1ad87270e66021c8018381019603cc9ab8fd3212e06440f688ad04290d6e3818f7d06b63c5ca5190ad0ece0ec4847435b8e063df41d98767211d0b3e023835a84db00ec29a40878e063df413690ab09fe082c104873f215a135453b8e9900420b3c0438963211e33f48514087859e42ac27f826d0416082439f90ad14ee3a640438f170e063df426a83610fea0ecc84742cfa15613fc136820b04121cfc8568a771d32021c78b81e321061c0c7be802103ee40f429584d503da1e043c58785232e1cc43f181bb03020b3c6914a7784da42ac10592a90702499c291473f820e54d2043c087215509b613690aa80c30df4030426d8e063df41368f1709fe067493385a31cee148c847836103c65534795804f052e0852136c14b1d32021e3818f7d004229dc8568087242209b484b90790356528c39786fd1a4e428a043c7031efa29dc856802103ee1cfc81e8743232e019c38287890e4e021ca5185a300a233cc847857586f6258a136c26d274213fc14b819c84db09b43818f7d14ee42b426a816d04124b84908909721460d9c2ba806900ce426c81e81d107c234c22bac013016234742ba908e8e7f07b40fb873e94ef13fc3818f7d0b3a137428f8a77035641e41bd804894ef0d843818f7d2a520dec8474a4b8662022c3c24a3989fa461239fd45720791c0e94090aa815757bc055408b80ce1cfc38187e31a32022c1688d1293ff3b8c8a1836922d514b629682d905ae29ea296c9ff05aa281205fc0bf0a5928d651a88aa882f522c9088416946f0f341c14a338c7e4c0250ec04f020d1a4e60386928957074c25544318d4e10c2439c06b10e519d60e78a328cdb19d433686b31cf1279e367861092c71384451494587ba500a49dd569239d24be49c8684925300949d8945e924f4e449908d1291db405c7a1823f1fe523967c6860d1fb50aee15d82308b2712d463745518daa137c33585510b2624bc73c48db819626e2206c5ab001a000c20691ce9193478c9bb822c915b0564464408f811e4cba452caed115515d62ba821101961304270837b0a3d226656786cd15a1222629b8ec690e720a449d41bf8a5606fa431c0271b3e4c423e4d5230f91216e8628857919a3e2241ec6a919390d6e27e837506b502be01b80ae905b0da41b18eca8f0709bc0ce455b8b3e01221a9c55b06a5199e88b866722d11bfe9088b708dc74bf4ac093148d331a9c5cd467d8bf650a22dec4b91e5e07c2220c4410a0a16f4304463b8d521ac434345d38d3218422d7c2771a864bda2c4c4ed145d157e26a92d1294514ce0a9886c8a5b176c1ae44e986d2399a208cd8b26d20d7a1f9c94502af055c1698a3680b751ac57e805a875b19ec185438f83563b021aac67d0abd0d4e1d88048865f292c19742fd82da011c00e42b780d614ca14cc2a1078908a614c90ea841b07fc4b141c7852e49d497286a70b7e31cc18a418985fa450c268914082af53cc5214137856608b2073c6ad2655013e064804e811b396c11d82471d3101d62f1886680b756dca358a67105a08fc1b19152809f02340358575019601d4046806b02ae03dc02781d5074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3427b8543092a12445e68bcf09020e8c5ea8e390cc224421bbc03d06ee46f223bc4f7059e33bc23b8dd109a61e6cae34477859e33bc24883b3075e328caeb8e390f421f3c23b8111122307746d344f7844e0b3c677836119b63912113ce45059e33bcae38ded1222089c6a38c5a844f37b44888361092a124c05580cb237a3744a05802b1a4213dc1a3878d044d31b6013843a9223244462d82cf19de34ec3c687810f1e38ac6e881df18da328a69dc49509260d040158e4519eb0e048de4911892a124c01983410f261ef42278e2a8877134c19842cf922233d46e882cf1bda0d946d78d1e859f10ec6518cf51ba2244426a8d3b2a521e6c0d38e071a420b3c7224d3b922233d46e883691c55347e24a849300660d941a0443b99ea3744488849103a6350471583690876347a67accf50766328a67ac911092a124c722837b09c233d46f680331a761c9c3c683411a8f0d9c7154d3b9222528c0d38b7f1a4133d672285a30449244662d8cf51946135424a8e450156374469d83a31222381a69dc0ab1ba233d4651854309260efc6e08ded1c5631b41b193fa99eb33d41d98dd099eb33d468fc3a71c0d33d606384950922124c294838b0f3a466c376878119e60d84acf85351bda00ac01d834709ee3482671c20727e122fe0ad80e1117d32eea0681ff092d235632d88d4996751b47d84c999156530ca16482da48220b489483671d810ef602b85f707792426484801c909705544254c798aca4fda35dc6ad0d751b062e790f28cff19fc03586c0989f0d5c1e29368989b4c94285831e98973e147c384571f152c8626a8b20971b1f848cb8b79a8ae412a153c0fd054d2dce1b08522964313447c84b0393562cdc595919d167529feac28a7e95fb25c4791417182e2431a4decfd9034a40ca4b8cef9034a3c2a007c00f1a8d0c7e007831e9257003c495496f801e2dca4b2c00f16f11b0600786c0925b003c4964909801e24223fec00f0ff919b6007866c817f003c05f4551801e15424a9c00f15f924c60078b029113003c44442bb801e0aea473c00f1b110836007820c91af003c62544f9801e13e2448c00f1f95223e0078b8c90ef003c7d24855801e3b92228c00f08a1046e007811a8a6f003c29b4843801e364a3a7c00f18991c0e00789528d87003c4b846bf801e26f2341c00f0d051aee00789648c47003c31146b5801e25ba359c00f12611ab60078890800f003c00345db801e176a355c00f0d8501b6007806c8cd3003c359463d801e1aaa2dec00f0cd1169e00785a68b1b003c2c64521801e148224ec00f093900e60078038892f003c24b43c3801e0f0a21ec00f087910060078400868b003c1a241f1801e07c20a6c00f0299168608381ea895b0e543474435807a14d21ebc00f0ffa0732159c29b04c717f436e84352b8503361598b490d5a189c31e82630622033410a4263801e074415984ad16921ab45b886270c7a0f5c13180eb111d12b60078627092e1b0c32184ac84c709a4133948f04c512b60078b49120a1b0c65985bc8567003c5a480f1095a09a42d0863d0d6a126417d8233056a0acc0f8814d07ae55aa35ac00f0b2e2c8429045a1809e168418984991b9e0852256c4ad06260a7a356c00f0b2e210a31ec00f038207ec36144ad846224142cb849887ab17ec9a8431d985a178c320863d1a5d0bde272816d0b76546c10f866b0ce621da17ac39507b10bce00786a70d5e1adc16086c285e3164c8c4425591ae09541b383631d5d095687b83691d6108d62d18574844f1e0491b422589c21c0a00dc47300361dea101c5992ab1060e4728fce82f30e041ea4135965208c2039c06b0269003e0398203030605e417b800f0d6a0bcc35f86ad05ea1aec1788429277626d49aa81e511cd080e0bc823483071e3c007417982f210a4007417985ee4f52039c425001d01c618e806900e5003e17b807102f2313c0ee8ce3001e4e540798d5f040635f20bcc07103ba003c17b818319c6069c466407180e2075417b81790ab635f20bcc22705ee0a0442a93e1001e3674671802902fa1c9c3a79395048234ec14081831abe05e412a82a3095a089211ac2f719e9089e0f0807185ee003c68f82271b3a38f4627807103be073c6f18c991a7631e46af4071801e38f40c180711aee338a113cd1f2542347c17b800f01e60bcc1e282271ace32ec1018d48844f0bcc1e280f3046a3f8a038c071044d347e17b8d1f00e2326268fcd1f039e0bdc71e93d505e60bdc17a935527e6338c7218d9d0cba4b5268fc2f705ea0bc468f93d51ac20a2c6c04d1f9a764fcc7218d9d23b61f848cb8d1f27ad35de0d38d6589b600a40be8d598e5e1e2491b4d578a5631ca17bc2f105ee35462d180e69a9713fc7254d478b1a18c2658c6d11961350e36c831103ee3d3a693c33507f9345615190669a170f943144d07877e0f7ca014cfd9ab2085267bc3bf07b6500a676c1531995339e0658ce186c226e44a34cdb89c628e265fc2a311e90dce01e8373237920ae177939b23dd047e2f1811e8eb31fb4345d2070eb220aa0fac56d03e9093e128824f05024cd22e9c6910ba5086e10d8ce08a6349c4a14431f843e0c0c298868a84f30c7c13c411d89aa04725b8c53916e1103626b840c996b134c8ea41c782b2071a209c4bd0825102e038840a89031b5c2404b498d6e) (ReplayFast.packedGroup 6 0xd34024842708424fb461d434d83b60124210835b08ea25140ed804908420d6c23a8479235e12542488b6d17f2250c9bb864917220f9c4a9849503b60124210835b08ea11e42488bf926ee2e443248943235e2db427b834d107e33241c944f783b60124210835b08ea11e4240c04f07f911e69b286a7247111d623a9329092a124c1ee8bf5175e4d94249849509222fc49bb8b8f0d421b5c5fb8a5705964fda23ac491092623641ca8c0486b711d41ad83f1072a236223ac3f1092a0f7c024842103b612445fc9377172219248d78b6d0422006443b83e7809212542f285e707272d045ff812918010d6e24a8491092630141f38bf0855701241e29177092a1244249842126ee46bc60283dd17e102260248429011104b602789e8824f013c4f6408986b60d84155804903b636fc6e284df0b46228c68180891b6257443d2879d0e0e1bb44888dab09fa557428d8cc312de009423a8d2b1b964bd4af440899b7e022409381e51b95049e6df80890b46012426f83610a3e168c02484df1146340c29184fd1b5624443ca8731009218946b681dd19860694a5140898b46012426f83611146340c3508127025a1a5c6c68111074a372c1c986610f961f443e7878d0e0e1cc43f289110112152c6d5932709fa528caae8cc2817f139433985530cd602fa23acdb1092a324c8cd87e10f4a1cc438386a1024e04b434b84d52946244c99391d486b70124155835b085211d46e2847789be28e223ac2ab119e0d6e024835b085236aa1c9c4910222198423c435b869211d41c987950e6211dc6e5835b074a36c21c9c49509260e4c1a08c3d005633d223bc04909be0d2423b8c3d070203cc6b692a119861354a2f81a50b461e6a23bc3490092168c9508cc309aa517c0d581a71ada340c27f91f488eb0d246e2435b8f261e421a4c42900910aae02482ab085231ea155cc8f092a124c1558c7f06c611dc22784a32c1e1ee2155cc8f09260aac22787bd0f0e33cc63082cfa5420122155cc8f06d2326c1ad8c2483b7109c02440d58b6603546ff404985560b3c23a8ca103b601241a48c89084a50ec64a44758766076a1c9c495092657221a4c41f03b712041a4859b00461ecc1c983a703b50e4e1a4859b0902008c3d982cf0f9a38d20edc04909ae473c3c387cf0f02466c167849109ee11d4701865f072636840ed8d3e8b3701241678dcb069236fcae78db105560e9c63d448186920aac1678049090231ec6e58dbf2b9e0e9c6d844818b360d2416784811c6a077c66f80290f9b10541d38dfa8903166c24087cd03be33623e6c2cf009200a427b8e2489030b3c024848118aa077c6748e3f070209b40798d1b1b0606943e3c2451185120602484d72bba13dc3e587cf0052466c3c395d706560d8c3e3848103be33346e08cc68f8f077c672459b8092135c2cd834905560b3c6508c95184a57743e587cf0f1a466c3c395d7065632141b0940b18ce244463f8dc11935166e3e380c90556166a3e3c34905561f1c3e644f789ae13da3e3c0230f8d1f360648c7a8f8f03243d9c04909ae0aac1678ca1192a13de49d95dc8903077c6154477892a124c1b1844f0f721ef43c6878708ed10565a295d686930aac1678049076e0e8c6508c852bae1e843da95df2bc50aae02484f709a20d2401395db239e10543c387cf2bba0aac6f883a31c190aae1a4804909ee106c01384d1239e1e1c3e795dd0f161cc43c091970902475caf9823f1b3235748e982ab0542346469b448199be4a0471843498692107c240434989020d2427b80490f8e37c4aef87b30f9a57742128dfa8f8f0e84240c349009213dc6d884810f8e36da4a2c3cd265d1f1e1d1943b1b7d12061a48db109ee0b3c02484950926106c6df865b2bba1f3c3f28b651a561f1c4a28481072a103c5fb47c794f20e543e34a7980fa14fc167849109264a8c6028c1524e24d0a1a4c04909ee125464987a10f9e577453c8dbf0f6a577c1a44a79884a125464987a10f9e57743da95df083e3832488c49509265232486c49509260d9c0198c8d068113de16784f71b960e8470182cf09ee372c167890d083e3852486c0492bbe1ecc3c9c79f2ba113de27b82cf0092135c0138e25082a38fc701890d1bd237043c98c551c2a0da4af0490d8092124c1b193fb098d1e4e24a84911b8213f41e68c5506ae0da42078bcc89ef0d8427b836f06f60df424a84931bca314401983410f261ef470f8493089d233e1b783751b8913de24a849107d60f6c27b8bf88f8f103c46c479b9146340a2cdc0cb184911dea0a8340882b2434ae842cf83c2079c16780488693106c6db42cf83ca07541da83a507620d4c167834918f631dc47d8c708693009420a8d2b1b6236341a487c6882b57f43c093a32336091cae88d90859f31846618caf197a337c26b806702221052113c6dd031501261138e492b9a01247038227074a3922024c2271c9201241d88dd080930b3c62d8049044e3924ae8879d0b3e1bb468f8ded1fa63912167c2271c920b3c4678e44859f37b41138e49092a124c1dc83a51946381cae8879d0dda391426e859b0996523469040499c8a0b3c6778361044e39241c0837b06ea166c62d8dd11bda012426d803314f2361a1a4d1b707250b3eaea8227844e11dc70383a1079a0b3c1f5834909ef51d446c42cf844e11dc70382cf19de)) (q (ReplayFast.packedGroup 6 0x433c1b28cf2812b439402580b121ce13ec7c4804b218a1c0446081a7012a3ad4790801f0096025421d87850fc61e2c38387810f1a465c87284fb1f1213540b186331aea168c4518375219e00cc0808391068612a427984f1103a15248c386c90fda0cfc16886551a32107485b4391a1ae13fc31983c129ca515c824853f00fa49a4a0181f723da0732080d19b0632007c294806901a632d4a2d8c93274e0e4437480b50ad6461c16c810108e64ce43fb470190b613ee3c88f21003e439402581cf03ba02540589049216e43142698a4a883b074482440b1812a18cc2d1837b0a46147c1d783b109f6438c873842921d226849b9865b2b4a2fa204ad0e5083a02540588f2106c218cc1d783a10762438c86b90e70b46148c28f85f9085243a49b984d10cb60ff41e08c22883b0d8475290c5036e1cfa058c3611d4a0ecc862873f21ca00544b140958162025479040b181623a9400f83b1075e0e8487390e321ae034c29487010e0e466c3f48b4b1046437420e90e88f230784873473f8c660d948678ddb21c91be62148d048d33106c34c44ad895a0ff225cc4b91cb91bb627f8d948aeb3bac0fb8f5703da13fc104820b0e7e3e3ca2b87430f1248dc2ba8f808daf038495d46ada4521632243c6d3090d1a8e36786cb18391a86177856d067d1a5e47382328d1307c415786aa8cff4844ab2467383c61a322edc24513e111462c685db0705068622881a08cd7077406584e3099653049ab86f30ce9197eafb81ea8c931e24450463d83fe550229bc0d51ae10bd627e858d05ea48a2006c61b0a6e0032315c027004600a47264277a37e0d7c28282768b6b0564070829d243a33144df45b3ab86166e20d95ca8b2b013c00c8cb709fa20da2b8c1d11cd9156e1ba85228aa328cc1fe451b87420f62253c04f0032480c01e8d33003900562d180150bfa0a6c9dc401583be074c2d183a70766079c36d801509da342a00ac20f03c6074c2cc85a307da0e9c1d9801503ce178c253821110ca1b6c00c89050a36251c04891a3107d146e2c38ccf0a03448463590fc894f1b6c2d185e30766077c105820f03c60fb41d383b7002a09b4253882d199e44740788c390897108422544a783ce1b6c253820b0949129e2f293b903a60f92252c62b127217f462e4015894a0ecc1ef83ed2b76129c2f18015086a077c64b820f03c6285488b401587da10d400a84a587da0f7c2524015802a0fb41ef83f10766129c2f1820f2b76077c6678aaf03c654e200ac3ed07be56ec1d383b70766079c1088015094e178c274829d1372128c95085e103a6078ca748091142a3c4c150943f02fe014447a8ed289ef16640f844e9a77238dc0db44a78c4a51940db401587da0f7c5a8850d28ca463cb099493036e17ec00a8400894b168c5a844a3a2820da4770449589d23eb2249c03707b11246adb850118610c6e18c831b224d11e6168924488eb260c6f989f687a30f4405744159d7e0d8c764440b82b6029a204c5b70b6a1482203c371044a033c36d89a103160f7c31e43e79e9a0f8450282cd15250f86169888c871b470c691438b8b760b84119435b89be163428f415d83da05742b8434d8cd619cc2a88890800300043514349800220aa1a0c00124bd0cfe000919e85a300049c3412f800204ba167c0010df10aae000882483b700043ed40d58cee19bc0f840c99e8a1652063c6ad0341022649c8688809343bc7c5823f20e5003626f8669043d002e27e890f2c250006000800b06ea13f402484df0a3e168c005c00b1c3d000600580011bb9002e0068049069210840ed8db705561e843da80d5001500360248421059e0b441b480c701120324006802901120e9c1dc8c43082a3152006c0190112102c0008089092a124424983a711421e048cd87af081200341c6801d007a3752063c089000237640638c4485a30b3c24993fb19e50b3e24982cf19a60b44615802306d2113c24884930f721ef43d78787080e129c19842d180020b3c6638089018f00f4063840b0013006400e4005a46211b2000c001000a01242108e1080030d2404480011b760aac3ce86ed1222340c48682d11879000604483a706b600043c8879f00120d8c71295d71bed00263c6878100121e443cf84950922579c252838a80135184701400181120e9c24a84910926347c488834d06c60d0419f80090002128c198878123360e3462182d11a110d6e1dc808886a319fc335843c855702241dc83a71b96575c6d84005809210a415580051b750aae002849305561ec437687bb12220d24681844f01120d841b3826d18790aae00280d5009210a4213800b8556353a002c4950922124c1a8836306b61024203800500150d6e24a84930f621ed43768787067e0d04251941486a30d6c3c0878d06a10d6e248849306b610242038005094e473a1adc7b10dda0d4668f8911069b02246248d0f1c3e0b461c0826c8017002c25393e7068102fe0278982811302fc1ad834d01120ca402486a10926109c2108591193e119c23486af0d4a04c409d935111b2297c6068b9507c20f7c0a282d113d230242a195250ab647dc5db40bf86b60d3402484950922124c4ad8421180a2fe41f3814509ca572c91c932f0c3217a435b8351017d0f9e248835b092a0f6c5fc435b80921254248849307ba0d6c210847917e10e4e353936486b7) (q (ReplayFast.packedGroup 6 0xc6c1ee8281233a28223c9c15b009e0d844ce8aa915ae2b1c1ee831b28fe2afa3c8c7910f261e6c5508acb132a0b5c1ee958515711e6e45f8a9f13262b0c66a95850f2b0f7455b4793941622fc5064791959a22fc563440ba4621d142054747967a3b6c96c4741891e21c4616473f83861c0603685a08df32c744db8ae32b462d5a37bc3d10a451ae6464839e89e713cc13e46a38e2a529412084588cdb0f341df466b8bb6211a1bfc2cd06fd192e325892287a30e040cb40c181820f4232ac4d52399003e2fc800e823f01ac08f44cb8c96132a319c6d10d45121e2f184868aff165c5b845558aaa15fa022c78f008918ae07988808b5f0be46e4459d8bb6242a2bdc9bd21e115e626f866c8aef1b4c49744f981be16ba24ac4951f9d05be0b784f88ab3241413a86888a7b14f4879454984164e3229fc6d50ab21a12264c30907b313242ed83d91df514f65458fda8a732b44a428ad1272e14e41f88ad08a732b645098ad1009e2b5455382d7133656141ee8abc8a4306142b8451b84160392286c2dd032113ee44a8f3689e74d2493a44f183d6168493d44a988d2119c09d934a892325d448a44438a7214f424b405b80b6124411f915287b308e4774435b8d5e25a4355827a85eb0b1404882b9838207aa0cbc5a30196065c36e83fd0c4e1884353805701de12a418d8442832f4d942d1805701960ff40cb80f3019600644b0862d031616a471b844307b1065e2d180cb07fa34f469980190bca0d6c41f85e3298216a417a801d0b4e0ac415c86f3032d132e0e482bc82130424b0644a981e646f46298edd09250dc62fc850d0aed002e1b8800a894f18ac3a88e61003e3bba221c3a107460e5469744138da620d40f84391875e570a058c01907220ff2024c0b100910e263659605105d0dfe07e93468447317c94f41bf81e606fc1bf822306bb10a4317422386fa1e3c1d8842508521a340df837f1292107c03591bd002600f401d822319022af456c8ac515660cec88491070cb6440a0dfc37d06ba0e840df435d876201ac19b86f729c20f3c1d7841307ba15ec1e986a90d6e10a420f8579145e110c88e8d8f222d06461c49227009e0ff40ac83150d520d7407b8191037f124c8de419182b20d7407b8389244e013c1fe806b0732007401d81bf07421bcc29183cd1ab6251c18a86a726860e541d188b50322363c9f78219254223c4121916e86bb489c1c4804f07fa01ac129839901ba03840a18389244e013c1fe8159062a1aa41ec835d097a129c379806b0d7a07540c880e101be051447881cf1dcd129e9138389009e0ff40ac83150d5201ac1d384a70126094a253c15901ee14d4249c03d092510ee00e841d87fa0e641ec419182b2064407b820723d248c435a83150de60e242919227009e01ac3a3917b07fa0e6404986bd039e0754aa5814526aa2a0a0c8c159062a1a9c37983890a46081c00186a90d4a489c45a804f00d634cc20e849d032226e409e938d087655d40e792a1027a013c1fe83d907460e541d086b9021510ee1fe843b08930e9c1ec443b8a460ff421b83d90746458c79b81111e9245a220ec6f30712148c0df8159062a1aa4913804f07fa01ac67089b9072316a428d41bf87121bcc1c881bf0a46445a0dfc39102b20c543538389244e1bcc291831b27de06fc8f48c8b040e4a84671894919062da480241bf837e0e4691388b516722fa41a1c2d9149d0c6e07084a7089106fe1c486f30a46489c5f38949254210a40df42a394fa02de54d8a8d016e2a5211ac59324e508be017812e828f05cc64881ab0502322c11a84ff00d60c6c26f8147046e3a3c2dd83c522ee09d4117821f0c96148415141478b463abc26f814711450c6e0d5817319220a0464582351d7a09149d18eae854713fc26f806b0b76087c713843d0c960f12117c4ff09be01ac2dd821f05021adc0ae85390e8248c496f422182e6324470c8e9a83b30d8ca13929719e506fe02791bd0076148c6408ce1155d06468f48d2925c9040606f8230818b1eac52240b18502176c9f440959a2a448a044c5e3011100d66ca928c804300ec0304003800602548714003804200d40f190b703a641240f390e701623e243308d230fc21f948cb87eb018a000c0df82a1054641c41e290e92bfe107c86e40c581623e2401a81d32092079c8738d230fd21cc401084d503c61be40c04095884a008601a81d32092079c873852b03c642dc05890c5012a0d0c0108ea5006a03143198361137209b429a8d5b006e168c29194c107ea12aa01ad0e5006a074485b816f01623e240108ea50c66032c1c085a30156132c02b8d3d1e7e148c86286f3042a070411781d920e100d60588f891e4200940b180211d4a18cc82480cb003243941c085a30156132c28f80571a7a3cfc291957f218a402427790cf0636136c01a810121ce06443c088a0832314ac03391970fae1ba468c8221054208bc8384101874a22b47b98ef2816302c40108ea521ca0e0433540b18b46439204ac02700523c840ef8f888043439402580b1004218cc87290c5012a077c02585a31146230442b4021812a077c1b0810121ce074c0f190490a56064486290b71f1200841a1ceb5228a3414330842721c50646872804b016104060f38095812a287487280950b3a18cc451804b09f623047c483b1218a1d9c39787890322) (ReplayFast.packedGroup 6 0x3bc0278b59237a00ec4dc80e901e6006492b848f100a10a421092a10bc611142918563264a20f4972850b22ee0a2c66480030772356c265815711e1088e2de8d3302150876aa88df882374a840f540dd825e1d2c0fa400da542003201ad423076e570a006c5a309be00d40068dda806b037408d800d0852041c01a8962823700343dd40dd801a1eec0068429009e006408384df1206258c310861b01ba13fc451843904160f146a540dd801a041c2d18223165245dc31087452462013c26f89030a3e037410a88c71036046c35640dd820e088c3a2804f0032056407b842701ba570c21d411b809e12b423e95c2806b186c9ba400d82360034083884d0069046e006821d0236013c00c84df069a109c191831d24e6147410a84fd0e3a070c37b8a3e8647087408d804f003200341a6810709be109c41e83810e8a07ac18e927309550c762878cb8843b046c33b866f0b1a003410e42618bde09ea08dc00d006b137c94e84090bd100361b0804f0032041c26f85110c42186c50e837b06ea0e04918874508420984006843d0786046c237885b078a4bdc18e8207040a00d41e2809105ca109c0a280810ec20ee44718323165e13d41448b1c8773000c85a9069215e42c40ec8f7e863b013c00c810704c2144408d8621001a14641ba8381042a2b841fa831c84c3041c28c86210c360dd41c0804f0d62098410a8ae10de60fd40e8831d079e222218ec7452462013c00c885e84c3041c092c04f00321602083c5a30c4a137ca5886250b464a7408386250b46013c00c82fb0af1041e31285a30a46168c312929d09be147493682fb24e64a04027801906a617241c083db084203ac083813d02f21304610806f1165041e07883db009e0fac1a98281068a153c04b871d042a2d5414b81070c6a2a4441b8081063a09840928b4f18222e7c5ba83bb172d0496092856b0ada2bfa092c3b90249098613089b11382260c4dd83bb859a21d2092c0bb024a054452f88a714c90ee6384870f240e1fdca7d8f54863b1e4444c8fe1141e265c2c7815124b10a66370926284f7279c4088cca843b137c45e420980524ed20b6c15502a62612082c09d0ad6480496e4049870e3a0a021c42708523a740b68e51004e3a9c0218eab143a0e940828ea1104207943c58e9b0e0e0872021c00308523a740b68e51004e137c2a18333077e1e042d18049232e1e341b0837507de0f6c74f8019041249cc0218e7084131444310800d0afe47ec66b8e8282db3a741dc83b7074e3aac7538ea109a6078c0e98e9b1d06198465f88f505323a3209cc1d31d05041623b8d448093137c1d080491a8a13f40db851e8093168c02483a51d55012674e8c6d0f021e3426f88a31ce2147c27e80031d3e010e46884211d45005e021801705c6354200bc043002e0b8c25a84b302da0124443829f01e20412024c0170092082c14d85228093010c00b82e309c2137414f8b610c3e22e40ff87030639005e02182e3041214540738017096a010c11982090a2a0d841dd865103c6012427084e30aea553483590cb0dee04e2024c48f09c2005c25a80430466138c1dd8de703c60f6401381d104120d8437684dd099e1944938804904f60cc47028787228a1fac2958575209e235481c42098b46148c36984dd041249c431642098086148c41d86d30ce21314104848c898b2d84a3885f0891b123429185511075123629184dd091a49c49b943bb80860b8c00b83bb183e1b4c0b6848f10ad0eee26e84b5096605b4443828b0466131497b404389ba10c431d801709c612d4259804309e24b8400985a3039a0eea278c4e309ba07dc0f583b70d19010e27f820712964b84929888f00860c4499d432185c2219a00bc4ff0c86137425982e1002e0c843468c7509c60edc02784f0907712d427f86d324a64a3c119864305c220ea432d1d307ed216e323923c90af258431689a1082649c216fca6f05be0d4c92b48478d221a6c2c74837842a0c240f5483591ae24122fac091037d0d564a3938f29d10d465af85f5176d086e026821a81131b4c04495352a6e17e41a8862c811300640f28355011120ae1708812904b070473647e583fa029c06346c3a75648c4361479f8dbe1e7a3edc6df00a91f4674b836521291bde1c086f68b0315f44b08581107d1e4e16e86f28f231e445674741943a1d023c8d3970fa211c43c8932915491e4602789990fa20fac5588ad708e20be450884730f22570c3c9853927122a123e8ca11290a2a9424495c3272e14e456b8b3d05ae1ddc3ba880b0ffe2a1414885cf0ba7174c92647cd8d52498a065c01303261d6a004c05d019600223e5c4f92719034607e86390681025610395c101e605640ee81cf062a1a9c35292e52502462425a8231010e0af487990352246025406847bb8b461bda3dcc62f0a711ed626a91708f67123c2a9932489e313fc10a81f709e11ec677c81ab1cad1ebe31789b4820f123c0838a6e85630c2479441058416148c1ba93451cee07fc24c819304de1ebc27f83e902da029c08282e50e0620c4697410583fe05b408282b1092e0a7c0c9801c8f5f13fc10591f48e271c4c7ed479f8f4e18c23cec29511520c1c34f96028f3703dc02e89088f27013c23895c3272e4ca493185390dc211343c8847124c61b84353815b2652013c1b0879308e625dc5028a111416)))) (q (q (ReplayFast.packedGroup 6 0x4c3416781bd01b21bd2002c353074a00120b1c12117ca158c1e5412197ca0ff416280fb17ca22fc5ed847d023a2ea436595890eee202cae18beb0bda1b2c59d8291163d0476a428be4822b0b8c32084852a0903ee02789d681a7167c1ee8436819f28740c8406b919a3e32005c00b07623e82005cf9b037e397c20f8f9900d60d9c1d98f95004a3bb406783a1075e182c0058f971f3a0f0464987a1001a1fac2658fa280d710a420f8f9901a6150c0358fa3084a3e74346865b127a009427083a11f2e12bc22b84ef123e2f8a069c37b0049030e08e8eb2804b0e1c21781151d7204847cf81630896135c85d83532242030c88e802521fa009c18c80d30436013491b80b50f021e2c3c2919b0e0e1f8c1d1910d00d24efc64993a728b61ba42b5857901f50e1e08a8121004a0e1c87e442f822a048401290fd2a720e1ea748f268437112c01290fd004e086c1c3910d28de1e921c3c1151d72112c26b90bb06a6448401290fd09a6086c8868069192634741e08b6e8437030c1d1911c81a7009487e844b09ae42ec1a9912106c231b43c287e30f161c1c3c0919b02423e7ca9481151d72058c06180270632086c8868069277e324c9d380d328b615ac0a8804d230e1ba43fb871b01f5086e01290fd02423e7c1b095290186447408a9539070628dc20d81ee8243135c85d80f3004a53a475c844b0242019c2e34121804a43f422584d721760d4c8908121202600c4061911d004e134c4318d1d02a24a8420d9123070e4442090c4d72176030c1a991210896009487e84d306320bc48408169039e414c033852b022a3ae495091230b5a445ca749453103a22c428788630f021bac32b8f33016a048438c858e822b135c2a640c3804a43f426b90bb06a6448422581152246390482981cf0185045695080c3804a43f47cf80c30afe54e410d90532bee04542179122822b009487e844b09ae42ec1a9912101863e7c2bf95390436414cafb871518da1e143f1954d03ee013c08a823f0b0e420421e8214885f441401290fd09ae42ec37791172102076421091108437030c22584d721760d4c890802521fa15fca9c8eb91f3e009c269831900ce39046ac912323ae1bbca74908118da3474375821b0f01030e01280c321f900960df844b0102135c85d83530f1e10bc012444b9e520e9c22583b321f9112e1db81df223a0ca426b90bb06a6153c061857f2a721bbc22544df82aa137a26bc5750502135c6458f9f0b1a43f475c8755222d1636214811689af135c3c790fc89af15d42c6912109ae077c79481cf20a6019c95091231d72390488e85ab083644422d5c01f1bfa02d4026838689af0a042eb4387a46e1e143f1878109ae073c829806716ca0e1c3758d1304f24cda2c6c5750502078464581e71f3e0ec487e84db1e52517c39787890b5515d60df90fd0bea4a8489185750b1917d67cf81bf06ee251c87e954d048a030c8918427223915d60df90fd0aea009c14084d70b92445c4a491cf08361e1c88887bd06ee1604923910489af135c26890fd076244822ebd2a1022d171e0e790528b573e7c26d945d1e51165e4a487ae8b1b030c88e4581837e339a061c0c31f3e160489180f30bae42ea2c0c58101863e7c02780f301d203bc85d8c81274600ec11b91bd21020f147a287170e011606061857f919a3e7a061c1e103be073c95091211e52030c829454d81e642ea08bc9490f7100967948f9f224200941d08d6521f90096a51872b0fc61cbc382872723361354012910d023a01a429480d3274e324c8ea854d2b8a054407f856b022e15e638c91868a9f4484886911d2246196c2a787dd0f0915d60ef8f288a9f22840ef8f9e871b0e34199442f99160d4c89095390852107c2129117224644446f5911d0d1a196c217836f25b510be6de9105085e0cd45ee451d9c6e4ee2203c313052e24121fed39717d90d0638e8cfc84b7026c15583410e9a096c40a422582a2055452141c3826e1094ae1804f01e2070c214862f12c2101c05841c3885204dc078854e826f1094ae1813707b6013c6934137884a570c02784290afe04dc11280b0826f15d42148d390af2107c14e813724ce1094ae1804f1736204c1fe851d074202b40e18467021610022bcc575053a04dc93384252b86013c2bc457faade52622bcc1d10a3b14741fe45758aea04dc21295c3009e0ff41d08429009e006431784e1083e16a4ae5857f0d0d04de09b84252b86013c214841f0c5e2584ae58579016215fe27e86c28af304dc2bac4290a9f0dec317413785360a7421295c3009e344420081371a4e14761d08f5c89b313643da4515834a39fa287c0271c411426172931e89eb053467f827e89e3379c1b484b889c731b43fa8e5089bf548c2c544cf8eb2562a024ceab1d3a012472844438c4e187c2218842899716ac90a44c58a120fa2260c33510d5123608383530d62165c69a857f0b8e057441b44458536494c31384ff00d607fc0fb8497120a111432281a088ef07ac009930e88df109434644478e3a239a222cc4718b2228a21ec26706220c4c61c443b86121bca21cc2e50122251a204c2e50be90fbe20c8446879f1ec479143bb8382287a1a6c11d21b10c8e027801912110c76079884d009e46f401d831d0646123c8de803b03ca08540e8942b11390c8e0278019042a074432c889c863b) (ReplayFast.packedGroup 6 0x6da421c1c3070521063c88a0f15464b343bd8abb1b8e153a41fcefd209520ee14994fb0d3e2e1a41bc1ff01cd20660aa80be879320f440c414982c623da00cc0190291013e02783c88243013c09040d3809e034a221c019088505b6027816c8447013c111469380321a4a246c019009e1232419c04f14a51e7e00c879e8fb700643ed48318032216a414c04f106d1d0600c87408113013c044473f809e1cfa37cc04f0df11e6e00c879a9043006451f44138032104a2c4c0190b1102c602780b0883b013c20e40c5809e031202ac01900a9207600c8da88aa3013c2a844ad809e12b223ac04f08e9168602785a0886f013c21b481b809e2c0a40cc01918990c7e00c831e9023013c67e48058032237a0c6c019031912ae02784aa84cb006413247f9803229da33ac04f0ce902be02780ae8fd70064714462b803218aa3eec01910310d2e00c834a8fa3006479f47c7809e3c3a3dcc04f1e251ed6027897a8f630064516455d80321572323c0190c8d1ebe00c8ae48c03006430046b380321aca2d4c0190b511eae00c88868f4f006443847a5809e1eaa3d0c01910811d8600c883e8c8b00643224759803220c23a6c01910511cae00c87a68b7b013c2de46bd80321af238cc04f29fd1bc600c86f08e2f013ca1b449d803212721e1c0190785094e00c82528e2b013c4284701809e269a37bc04f136d1bd602789a88ddf013c4d546ed809e2692374c04f13591b8602789b0803b006400e46ad809e262a343c04f12ed19de027898c8ce7013c4e04671809e270a10fc019043d19be027899e8cb3013c4d14657809e2642312c04f13c9188602789dc8c37013c4f145ff809e27822fac04f13bd175e02789c68b8f013c4fa45ab809e27122c6c04f13b515fe027898e8af3013c4f54575809e27ca2b9c04f139d15be02789b28a9f013c4cb454d809e26ea28fc04f12f11466027897c8a2b013c4c244ef809e261a270c04f13f1135e02789fa8997013c4e444af809e2732242c04f13a111f6027897e88db013c4c44467809e27da22bc04f13a5112e02789ee885f013c4d743fd809e272a00cc04f00310f2eabb8ac8878f003431843a99146005e0068016844f134c271421daa96003410e8ead0a2a39aa10ed5530439047608e822687134d742364341837e251a10acbe9174e0e245ef414783ba051a0a4c14910ed051e0798191028e4a0410a878f07e20d041c3cccf00490d060278cf919c10856940814701e606440778d29009e4a840e782150c5e26e48de878f23120d0425a86b70d521ac406595190122088c21c894918762f9a0a3c0ef009e4a840f0831d1a6616f44798b0c818700940a3838701860dec757837506c24a0472f81071d7a553411f8e8f074e17fc1db8c62828f030c1bd83752502051c72f438781860dec1ba92811cbe0ea40a3ce9b028e0f2c1c343a98752394c061837b1d5e0d849408e5f06a6041c2d18ebb1d7a31b4aa68781047e12648cb83c71d1d0ea6061837b1d5e0d849408e5f009e1bcc28c85a1042a07dca9483a91865030e9408e5f009e307c37985a307fa3abc27080c307660ec41d783a1028e394c75d8eb71d66147c74d852900d207ac08386272742070475e868d0d5a208c22a8b1a8753003475e92811cbe00a43058353075207ac0668e8e87fb003475e92811cbe00a460f85a30c160ff474d8057075220cc74743fd828e1f1a1e5ceaf04aa23e21e4c1cf14d50f1e11982a11a32033474240c387660ec41d783a11ca63aec0618eb6870f003475e433da1ea08fc83b4199891e0662196c28f052214e2108cfbb1ea63f241968f7a833306642cf8672833300341f6819904da10d40f182110daa00642cf883d0cd2179c626419983320c0e1d981b68437167c1708643197106662f381e3002a084400c859f19720c0c10d820f01260a7c0cc801c8437168c00a86d50b3e20f43348cb90c864c941ef83ed0422006462682110032083c049829f10ca094c91c8c4e83e71f44845416387e2083c5d383f103e60a6c1408a4f17ce2ce467687770eea1ffc0b18be90b9e200c5ef933317b217b41c3416383e60a6c17c8c27009e27541ef8bcf0436013c4ea81f305360be461383df0ca2058a0f9c2f90792182c78281f3009e4b941e3818502aa332c3b9920707e20f7c5e78d7906790f260f983c90db658620f9c04f0bfa0f1c0f983c987e22f9a1e3c3f113a907ce1ef82f90bfa3c140aa8ccb0eee1b3c30385eb05d20fc45578bcf17b22ce410581f3070f202c5c38be884370be47828155060e2abc10d833d84162bd210dc773240e1dec3d692fd2b660ce49a28b6682c7058c9cb8bcf02c6055417c8f05060e1dcc903877710160ba4457820b04364fbc5ec8be703e702742cf8587126a123c62b8773240e1dec3d686d50bda2bd42b9931903e656cc0ed8385036a2d9c31a8541258625aa10dcaaf15ea2f9c56d8bd882c70fc45f4412198fa0bfc0aa89d8823b003439440fb82b217ec18d40d9852e45da002cbe507fa52145d48a5102a653245f5800517c211cc16b83890b9e2cea002cbe5117e2f6c23e80fb07ba2f4404e8a5102a204840b18bed023a2ea43fc82e90d962cf43bd877318761c3c3d686a525e647ac0408083010a012c00280d9070a0efc20f846681b31d94499893726320f1c1e48af7067a15bc8a58b8b01fa)) (q (ReplayFast.packedGroup 6 0x13540218e9d084a107c7538ddf1d460e8475085292bda2d2a071c04307663a72024c04308523a72021c043007e3aaa021c0431d5a4a8402440438272394401385611d4e0ccc3c387cf00920ca402185431bbe075c061811108f50126194813900863974071856300924e8a09cc5611d4e077c72e8bd703c6030c330838d027115861d18ea10ac2077c2138e5d17ae3ab445087810f161e148cb87310fc6474406181d31d0619541c692332746161c32882a1077a08cc1728ea907ea12622b0c3a31d4214a47288427246e3ab43c287e323b6158406145639ca2397410e8d648ac30ca40e88042811733046a24049848e0744061404380923ab40218e831ca23a7401384d3246e1e1404580c303ba397407183ab119901267418e9d1ca23904033802709a6150c91b86eb009237f43c0878501fa465c045945701363802071c1851d3a134c72885610b0e3aa40068ead0ac63a0c6b281b10e6a481c2bb81ed0ada039c929881501c60d842874577a8ae19243a1456383ee074407380c30de62dcc34e45619ca23a742b08e5d1e0e3a0cafb81d10186158c47e91cb1d4e109c75645639d3a1f9c3c48d4519e5158674e802709a6073c741852b239a31cc3f08361232e515c0f6921108b2168c49440e382b247a40c88b5b237a16f4694875b01c616fca3b40fb8b6a03ea2aec6c70aba1a7c34d88090c211576363858f0fe21fbc40587ff0ba5118e14b820708c5155e8c6801c8aa7192c2c445218ba2121a282cc1f105907ce11b81f289fb168c41644f7904a039a272c6c309fa14143184299ab860a642919162890f172c8ec437f943a01d4ad2874d1aa5061e597818707d60dfc08f8b310dea288c0a886c916561fec53d437f965a0f745974187a72e2cd208fc3f1165d040e9cb811f06a6121c1bf811f05360a045de8aa316be014459780c500ea0b141708b8102061da43b587370e1e06c48f58185030e2ec42b88af286ff047c14d8353050201d42f186d3090e104c2478685285618d432180c5058a0bfc3b987650eee1cdc27285210aa656143e4855706fe2a3c5b684f715d1155e54b8af109ee2e422a9c2c505fe1dec38787770e6e1e4402881b10efe02f40c28097118e2c12290cb4f058a0bfc3bb87372b0a1f245418b4115be13de02885210361139606282c505fe1dcc3b284e489e31a7c39044e5945228c453081031475104e08f83530b4620e20b5c5e30aee24e44278412823f00fc0b5408989020e843474075823e01d41a9859f011103d607a8136839317c40f88c3503921caa26ec0ab277112e641a86aa86b71a941ad4439943a21ca1f2c59f07c903ee14e80fa886f190c4154043820e010a060c3810f7501de03b80c0883b167c65c411f943a047a1fcc20f2901006e16b801a86b71ac41ad43bd9e1212e21dac3bd23c10bde2cf8d06856f0d842c1848084fb025c0c288c684bb168c1d789470291079e2d284f683ab00540a440a1814210720afcd170672385a06ec2ef04ba097c06e40c58f4a0312069ce2f0929031640c80c4819f0c3c34440c783fe156201fca1d018e167c29180cf018e13742cf803f06a63f4c69e87db01a6039a067c0c7007e167c1a983f9019e4dcc2fc9534819f031c2cf83f90a45031e50e81e506a6064415b803f018e0d4c50e80cf028e1ccc0ea803f06a618bc50e80cf10ea057c2cf81e7000a2cac78286ef02aa012ca9587770ef61cdc38791eb166e39b40c281b114f9079e1a980cf0762079c1bb8d5a83cf00fc1a9862f143a033c43a815f018e2d6c1459275030300ec00e41338bb613c433540cf943a078401f83b10ec60d4c31780c7040e07540f381e5094e3cac2cb89b5030606043978789019e158c66740cf8c5e27fc4168893237e0a2c00190c728a63aa201fc1e506a6033c2b184e50b3e09f401f85e91ae228742dc85b718be0ec417b83dd0cc60d5c06381d503ca0af421c8a1d02650bde2cf803f0762287427285e918be16e413e86e710ea120435f83d3105a04ceaaf8132807f00342cf80e705ee167c0ea827d143a00fa17bc3531c1648f436e800f0cd21e8215bc59f01cd09f6063835309ca155c3d74133943a031c1a981e103ca333c1dc40c7856e09f40998231097a0d4c0ad80c6856f28740998353046221d41169231096a12f415b427d826608c42e1822d04fa287425a84bd06a621d491882b783ca075415b427d8b3e057c0ad80e703ca07549a9813d1ae61582063d25d2462031a0afc15f04f904ce50e813284fb0d4c37291f6826710dc1a985dd0ea6207c5ac85530aba0ed409982f704f9207e21b83530bba1d4ca8d83b586a60ec41d283b507ba30a463145dd86a6098c40f4561876a128221bc5dd0b3e0d4c2b0887711462474a45813b0266050c42a881f12c210da43bc5630ac2155c0f285dd10ea167c1a9862f10ee21ec3738195127e1e84a5381ff045624841d8882d167e25245f3487b90ea47a243bc3530ac2155c3e845dd8b3e0d4c272800d0b76158c0ea941f247a382c2f8888b0f420654a4585dd1126039a0cac19501cd00fe240803f1cd921d62cf835303ca064407388db01a521c66bf8865136921be7918f3b1e6d2196875916f0c1a458a01fc3a5007d034e2408583015a034a005c00b1f25217e5eb81751f010f1e36f83c690b70f2c6aa886e90af21ec54148518f1e) (q (ReplayFast.packedGroup 6 0x1ed41d083af21d6164423a404185ca028a007c0410b4600542cf858702d6027c00780ed0bc2129c08d9565192e1f7caad83a300ee141429440778b46003c0768041023601dc2f1858500ee05ac00781b70c3a178c2e4809f0b321b6c17291e50429046e2cc80770b4605ac00781b70c4618d414085e30b92027c1ef83f12b7620b45f48ba72a8a2182076d2a100ef168c2cf88390b4601dc0b5800f07be2d4441681c880ef168c36d862902d6003c1ef8b51105a18bc1408d39013e01042cc83f10b3e162441c835d0746150432581b50a49003e2d192d30b46166403b83a3028e012c0b580410db600542cf858701da48f423d85f1001e126c4de821f12e103b62cc86db0cd2178c03b81470b460f7c311861d053603b424183ef27b2179408d85490fd5046e00a859f05ca3bd40f54077828e027c0b580410b4616641ef86db002a167c1df811b039a48f4232820b00ed07362f886230936086208dc16b002a167c1df85a3039a22e40a386db05ed027e0b585a30db600542cf8471077e027c0a381cd1172046c17bcc9d0b11046e04f816b002a167c2d1814700821b6c2cc8587023648f42f8800f093615ec57e821f82e2383c2938760823716640b5859f08e2168c10f811a839b2d6c2cc85a307be147471b93d916a2188c9838900813f167c2d18471043e05ac2cc83df013e2d440db811b8c460d6400a859f077e14ec10582f7073a19340e6811a85ef00542cf82f702350d662cc861d050201041ef86db07e20b1417291e504160f9204fc5a302d620b40b180150b3e11c41df83f110d6082c04f839b06b21d8446483711b664fc428443598b4605ac36d859f0b1207260ee838682d7168c36d83a103920d640b5435d8a0255921acc1c9058a0d641ae878f0502168c1d783f107be0e8402085c90bc60b94105859107ca19fc13b8215858a0fc4062821487cb0314abd847509160bfc3bd870f07ca1dfc8f58b0087cb1b2c6d241c988521b6c2d18d39004a01d42cc8091066e07221acc0f306b9010602084130b460d5650a80248083010421485a300820e8436d816b8c5207440b5421f8bc614c20b5c33707c901062d183f109ba378454188b7155e087c50a84dd0b46082c1ef8359008205ac36d8599002a161c482938d06e2356c27d895f06aa08dc6cd81d10a5640ea26ec0f3043d0d660a3821f8082168c416856280830f7c2d186db0b32087c9ec84e906b251341ab8563008217e42098a1501e22deca74421f8b46572c21095f082d7158407985610b4616642cf851d0b2e0e841d78d2909ba05ac1b885f70812192c10f45978ac2167c2d181471fb223348a045618ac206dc2b0835d8b460d722b0c5a30b3e158c2cb85610f1e128a2cbc41307e2158c50a8aa307e20a04209829b15a60f7c365830115762a3c3bb877b0f6e1eb497c820b158229cc65688b88ac70fc455745618b46167c25184290b32168c1ef86db07e2358c5a88a83120a209a2a5c65d0e2514a676093bf1da514161b4805119e244c2280c20b0f05135609e885284ef09dc8aa445f98fa0c043658a6c80ef01dc49541d58a0e4b8a0ccc015094e431c2cf858718e643c20c7c45f10b104e64168162811b02340614099813202f200ac1d5041e00540c7819909aa140450a81d507da10d41d9814712be03cc1d981d507da051c136804b027223ec0b8450189aa0fb41078199199d13560ea83ed03a6078c00a818f07660e9c21a859f0b0e0d0428043038126007215dcb0f16290756181820f002a0a7c04980f107da082c18183b303aa0f7c28288330dfe16642d282ba891721ac0288474874b32ac08f43898eb20e221bfc5e306fd087e19b821e873f14a426a91d509161fa4398876703ad09de76f836722c505ee13b8b608213012c18b403980860e8c01c817b07ba0e54084831d10d504260eb80431a5204220bdc0431a520e8c02180390902056c5ad83a1074a0e9c24e831d06ee498c994813d26f61a9c354817b118e180c3ad842b22ee0bd41dc4039808603bc1d181d7074e0f7c249810900860d341d083a50bc200e2084cf8b043254a201cd1bd00720fc42c3803b16b60cc43c287e3021223f42bd8aae8213161c19887850fc604247c78f7f239a07447ab41098b0e54a42bd8c8118e6152c293865102120e7a249cd29008511ee09c831703ae167c2c3834d21b24efc878434d804e30ba09cc31703ae010c1bb81390b0e167c1f883ed074e09b41948d5b155e15ec69690d882730e9c09c804306ee0d3429a848109261a3c35481e32c0e039a1a6c0930012010a09cc04307d609b429a8037290a04e49b243178182010a0ebc04301820184863414d830205c2030c04300c20df40a341398d5212aa071ca03098102ae0f682a10c5501860718043015610a43178003084a0ecc1d080610a722394437834d10c90186055802107661094214837307424364294853d0432196c57e80ef01d2018401b814d066e107c9978f8d25aa04e4123823f24ca4ca40df9075055a102209cc37d000602ac214862f11e2008407780e900c200dc0a683b30762091c11f81bf20ea07443fc94d081c7010c05583b121e1010e0218e9d00920ec4755404980863a7402483a11d4101260218e9d01c639742128ea703be394429480491d5a107c75183171045038e0218e9d08523ab40718e510a86) (ReplayFast.packedGroup 6 0xb5c49283db1575003e00782b68933003c27b40f5801e03d2249c00f106d122e0078840832b003c0ca4481801e210a044c00f01110ea600783a8800b003c002404f801e013a0e1c00f038504de007813688f7003ca96416d801e05b218ec00f063900d6007803488ef003c4144475801e1e42232c00f0df102c600780b08143003c050444b801e18ca20ec00f0aa1104e00784ac87e7003c2ad43f1801e206a1f7c00f29bd0fb6007881087cb003c25543df801e55aa1e4c00f0ce90ee60078898875b003c1d643a5801e3402185c00f06150e7e00785ae80af003c02b439d801e53521b8c00f09310d760078a3c85f7003c17d435b801e535a1acc00f14550d3600794ec81cf003c0734337801e1202199c00f0dcd0c5e0078b1885ef003c5a142b5801e2fea145c00f176509fe0078bfc84bb003c5314235801e304210fc00f16e9086e0078bf48433003c2bc4215801e15d2107c00f0ae5082e007856e83cf003c28a41cd801e291a0e4c00f178d06de0078b4e8337003c5e04199801e2efa0c7c00f09c1063600784d682d7003c5824163801e296a0a4c00f182d04e60078bb8823f003c534411b801e2f22076c00f183103960078c0281c7003c5ce40e1801e112a06ac5e705c6541c36c85b7079102d632e8024815f31b43c287e30f161c1c3c0919709a239042878d192722344c05a9336813f003c11a4087801e2e6a03bc1e300d7123c03b803f0d1a00342ef85e7264a20f403581d300ea03c4049801d010e081c36c8a6f129647a418f8f4f0216001c2854087801e039c686829e80ef003c01f868d001a4c9441e806b03a601d40ef88b501ce10a42109231113a493c1e292f716c20a2c1c1882d07e60ee2035c06b01260022035c00f007e01d48de826d086a148c01b800f10ce123c2f385df107a0f2436c84aa807328944da401989a6471419940158476021a007c3ed001d004e2a5955a801f168c10580390026083c00c800f11ee09bc133828107be16942cc8149015e03cc0ee9211104e19a406a85e909ce20b2009c20f003234a400c820b2422168c91880190072003c1f8859f01ca01ac14593f1033a066c00184bd0a0e004c47881d1046201dc416819907be079c00a83a3084e41147024015802a167c1df818f120101de21490f3104e2f9c6b4818280d70064072923100d600e400783f101be0d6c09c878f083e10a470984250452216429f80e280d7006400783f100d63c04001406b87e2003c28d93ee803301dc00c800300d606dc1ef83a10072003c00a81d1041e0a2c3a2807f1ce6208200cc3f100ee01ac0db83a1001e1e3c2d1954b0072167c9f7948b01c2186419b8429083e08c437881d1003101ae2d1800f013e0fc41078f01013e051c025807700d6075a04fc04b00ee00e4076831703a2027a076c20f001e0fc478183a4813f167c0a3857b009600542c381d7069a20fa03bc5a30072077400788f702c601dc079882d0416027a03bc20b00ee027e00788f707be1bfc13580390b32169434440778742082c03b80390b32169425c4077841e003c47b80f3050200e42cf83f703a20f7c3d884e7104e02ba01cc3df0072058c07685a3013e003c00a859f03d6083c1058077050202bc08f86050c0e09ac1ab811b02d6180427380f3105905ae3d98e1a823f037c0f3827f0b860ad469240af801e0fc44da811f0d9e2a0c37080511b4901de10783f1001e00e4076816325ca522c2f58077136a047c4778a8310961b8203bc0ed00720fc493a92e5013e167c0578077036e0e841d793250852216c6bf4077807203b4057820f25ca1abc73981630b460d0403b8a14815f00e407692750416005404f859f0b3216942d1954b16b602bc35589070b4d03b62d1803907be058cadd816b01da063410781cd105903b610a816b01da172410783f10072058c00789b5237e23bc08f92f7018a17ac0e48612842b03b41ef95bb0072058c2d183f1002a09bc0f3818d041e13f45ad834118ca33e20c6c42901d905ae07683df2b7600e40b185a302d610a4416416b8072027c2d1816307be56ec07680f31a5210a435140ed87be56ec01c81630b46027c07683af031a05ac1338d290d45063604f859f0b4603b41d784ed07460f7cadd8039041e086410d821f042a1f2c0fb818c843f003c1f8851304b9086e2cf886684330f7cadd80ed041e073410ac3af007213f40b141cd8072099c00783f10096124c0e4c3a5150503b62cf868d01d905ae795811b81e6209a076c20f07e2168c67c80248147106c6f7409f8b46027c01c81630f1e051c1f894e9041e33e204fc59f00fb4a844334077891e107201cc5a307be003c47b80150b3e00e436a820f0516028c03b820b03d6166403e809f009603b204fc20f036e0ebc10d83e680ef082c00a859f001e083c14586d500ee166408d81ea80ef1b5400a859f18ba066c321847680730f7c00788f7002a167c107828b013e028c0f585a50b32082c01c807702370f7c00788f72a9203b623d89051a6100e604f80a30416003c47b820f051603b4aa4803908f503b69c68ccf1915028e00788f70145027e00788f7013e028e0a38850813f003c47b820f051600542cf81eb0416285403ec3df002a167c2c390bd1e323dfc1cf8d9b2166149c1d1807d0d7234c2007c20f001d01deadd83f10926012c0288c8b08b2))))) (q (q (q (ReplayFast.packedGroup 6 0x9666f3859d1e19095e336833684873cac024420b863a480a104c5db067907a67368336837b12c425d84ff0a06141c3cf8536836f2d743b041af8b8a07a20c3c583015a1122097c64316a904362e7855c809301240869485030d043608683eb009104360de81af036e04bc17c810d0a5a29fa0dec12f00924e5c54441b788ea04be0868155009204bc6558289036e1b441ee81b700920acc0868b110ff62c4a0dbc04905660c5a0d7c3dd009104be02494c9021a055417c8049272e26d42258c1f19961ddc3bd87370e1e04bc028877d0362061407383dd168e0bdc51388a926de0b5c2b28097118e0092097c2f900920f741f8410d821a5324024410d825e06bc08689b5041601249cb86f70cde0bbc2b681b7037a0b7438084170c72229c37441bd821a06bc18481b7966601220d7c6ad136a082c376812f099e19ba097c207021b061c28f89b5021a012410593970dee44ac3bb801b101610bc45f86e90c2e0fac377410d99561ab2055c48f10ce4c942f3831e813348f400689a0809b013404c40498156061c3708155036e1b440248a831956042418287790fe6163c0558a830dc206dc0248187195615ac5a083db167204340818cf909bd043602480ab030e2a0c65586e1036e0a2458b8b29030a043434d856b16821d945149267042e04bc59c805102062d4c59e87770ef61cdc38781af0172475c393919b19261d1c34a8b4c825f28a45918ceb054d043637081b70092061c65581550ee64b2c084c2c500ea33e2055c049050206dc3708109145221345a986c9021a1e4c59182070c7203f456f80ab078e2c5a086c1b70dc22a0c0848049136a081c56f856d0136562c3fb87ed0e1e481c78e41098dc2054451440d78c7203f417580d704be096409794b681af18e417582ab037a1db412b936c80932a0c08480d70091042637081b7030e05541608049036e1b840848a83021a00e406b818701ce1b440aa8a35115e1c8451488e101022d0434d8185028a20940da82a91645035e0db86e1040e0a7414b80d715bd04360db8a830dc20424086818701ce1b440aa88af26de1c844708b41012e15940c288c7104a33ac061410d809204240db8a830dc200fc17c820706120fe456f80251dc215b404d8209048605cc3c781cf03663b04745873b0e6e134c013870f0fe202f48c3810d124d090e040809b0ada3b8423b8e67036a475c910872d0e96481c3b7870f0fda02f48c3810d05b508260db803f1dc21b8405c8e570e1e077c1d383b30fee399c7698ec1230e0822084cb3904b61b8206bcb172b4626d2024c6e1036e035c0c388ab0ef21fcc02489b50212345c12140d79506035c02489b5036e1b848f48b172b46081c56f41098dc2035c021825b167101260e1804881af012c0eb83290092018c59c91bd007b000c02581d70652018c01e8c1f1281012606b86e1167204240c3810306461b840db818711561dd43ff8b39233a2d045a98a29007e000c6ad923d0c5e17241e68803169a0d2402484a2869300f41c4410996721b7c07d8159000613944a081091a890c8e37081b7145205447ba83d100932ce4370804904b7014454140d78dc228a40a881b700c607cc12d92811506035c0c382c190da090a06bd2310dc205440db8159078e1e4c1fa820701ee1a0c58b8b230d022b7c06b80fd01660d2212dc0632462096c91e8481030e1b7c07d815908a2001c8bc425b80c606dc37088ab0ef61eb42408339285a090e1ed8b4083e7018c021413b881e0f5409d8468837b05440684147a2ee5264482414586a639b423b40398072051a06ec1f3294902ae2b6809b05de037412d40638096075c01c8a1d06c2017407480ef028a3e3c67995292a9a1e048cb824321ea08fc83b8f450f360244031806d21b60e048268f250af614bc20180ab0379090e1b0804b03ae287401c81451f1e33cc3c0919b01d203bc21090e10f36024421390db209a1c7c87641458096075c1b084d30072051419587812336017412180ef01d200743cd84270842018c7c28c4b2b89090e121804b03ae0d84269832b0f0a1f8c0a2803900ba516c1918f848487051401c800304860e0431788e51369090e01c81451f22196c7c5804b03ae0d84269832b0f0e1ef400185cf1f1a0de47c1924708363e1a0a2c04b03ae03bc074800306c200a467987870f7a1e6c04890452a9a00640a283810d82114a0a2c0ef01d2017400e806d143a1e6c0a24039a54200e204ad4570e7a31b201cc1cf0071024602e816e807307740798a1d058238cc652928110ce00e44a484fd01224bdc1038243012900e601c8024848725544a4865d0792090c11e90748793119454442c180ba207403982c10d5e1a94358805d079220748c4890509624b941f485a68793321c20383c889fb1a9c2189607012113ee869823f20d913de99483dd0bad07160e2888489d3055496382fe89bb2fa42708bad09d213dc15984dd16d513de2708bad09d22fbc14a8ab489d313845d6858d000a2fa48ce83dd17a9139e0f680e689c352145f444d789ae0efa26ec2891569135e1ca8336895b0a6c59480df1a5203da1e3c29b0bfa0f1c47443978326007215bc2b707d60e5a255c8c701cd0e5e23a80c51546283c56985e306fe01d433d88b70c5a0b1428b872b0f924fdc539856b0aaa0e5c55d42b787d6283c1f584751546) (ReplayFast.packedGroup 6 0x11d454782070bde29cc30794632b15003e05d804106c202e4068809d0a72307c00783a514ca035401292cb27ee1ddc3bd85650e6e1c3c024828f0b8e036e02880bd04fa06c206ac04105a60122007c0bb00820d8405c80d10a7200fc60f8619001e00940248cab0fb20b4c5928077023e10dca0889070e4204c409e8565041631bc1f6400f817602e406881d1058a010429c8cab073e1ddc39b85c700a213a40d88097030a003c10240bb840e02e604e80e7029202e429c8717160e171c53282ef0ada01440a888c5017a4c9c5bb87090d221b2460d80bb0f7e171c0a880ff08b60b3c1ff8433235e302a05cc53906c2307c0a48471007e1c5c58385c714ca15b40a893270d92306c1718a6f004a2e641668048813b14e41b08c1f013a039c0a48a6501aa02e417185c702a22c1c08c8c1a81ab14e40a483610e2e2c1c2e3856d00a2054499380bd25621a44364870b0e12306c3cb92070f7e0db491084d3066e0f0468987e123364f143e980bb822a304a05cc0250292299401f8471021e044438b8b070b8e4ac405d80510cc21c2c3848c1b0f2e481c346836b03ea0ce40c280d4813b052406880b9013a081c29c8cab008102e61b080d10a7202e40fb8c1f039e55d2068c207008205542e340b9983e081c0fb81fb03f214e40208199118e1b4418387211eea2e6401287770ef6171c2b382cb058e1cdc387805103664b54026409d8a720274103811a813b1b44183886d0eee171c5ff873700a24cc47364085871e431a038c03f04ad013602880b8808f00fc24184d68083046c020803f02be12bc0cd82130f4a02745d3810300a22f1436487fb2b2e2ec45798047009a0e5434a848308262e0c09d889303a2074c06181bf077d0136257819b0f4a2f14364959715e61fec5d880511236245c5de957901fe18dc068845d2a3e0e14347833906d61e643cb87110fe2013405c858b230e021464985470a8a15a403887a3080a1c8a068c6c90ff601443e187c50f2e1edc38687f306d60db402680bd0172162c8c3812b0a8e48dc2b487810f1a3ccc0dc8346808f010408d84af013a2e9c0818bc50426057c3d2819b0d921fec5d8959715e6011c5ad83d103020892023c041023612bc04e8ba702062f141098cfb02be1e940cd86c90ff62ec4acb8af3015a014406182e50ae21a54abc81e301a20f34023855681a310740448414813b010408d827700920f6c109804102be036c0688b5f050a0272068c0db01a2084c02083db1762046c2fe92e5250617f4972818525ee085c0cd86c90ad61e94257803f020a461c1c287f70fda1c3c903876523d635e49b6804b15e62e04240883104560a2206dc11b008212bc0cd83db176222e419c82ea81a301040cd83db1762084c257811b02be0a0414d809d0bf6572c45c83ff067250b43d487c12a3e4c1c5de409d96be0bb4257819b0d922ec404e856b0f4a2edc1a880db01a22e0414592230ebd0a2e176819b0d922ec42b584b7267e2bcc10b833f0776253a13bc7411789084e0208a448237010408d8bc2802f005c0a0411b842601041a6848f023609dc020803f095e01dc45983db070a04145d8421380820d3413b811b007e12bc062828b08e20f6c19a8bb1013a345c08287f7070a1c3c109428b80822f1413b815f00920a4c0248cf9021909de020819a83930a4c024411b983e01040af811b009207241a682930336245c48d8a45174e1e9402895970ff62bcc5d88225030a06c439c8737101e1fc40e6c1cd0b15089602085710932083e6758024839b0a4c2c7883b0d3e159c2b485210c2107260208bc2829b00e4136825e823712bc020c11b07d64e5c0a684712b86498c36280410b5613745218bab08e62e941ee88bf17422e8c2b581051a2e17b41c287ed0b220b445be4041829a11c4ae1804102364e5c0af80510392121445f84cb087e13da0a6d4c90082057c0a683eb183e012c244829904ee0f741b495bb227e1e3cab2414d82360fac9cb815f09ba53245d580491daa333c0864041a992010452483eb00822eac08d8485272e2f2c364815f02a21fec1ee8bb480830fac020811b02be03cc8de83dd00920734149803c8083053419483eb183e4e5c76c80411cce4a84771860d008646241ee8973053e12c441682bb29260d5cadd8e330cca0662020c3eb0236307c0a6815f00820f740e640418052136c0b98329272e20b48e783dd2b7600fc3c0955b0082465c07382a1038207b4af28e8a829b0fac08d94c907ba073460f814d1db2113476083b11dc20ebc76f939708523b8c32d860d1776010c20f8faa839b16ac1128bab254e2e820e4c45707fa11cc28c41999b6a039a0a6d4c907d6056c9cb814d1a52039c24484a10d5222740e08408829b03cc1f58c1f00722d6c0a6815e8273486c82c411b87d6046c0cc847f2b86307c0e483dd0516083c0af800500a222fc09c844d06763b649ec914e82370faca648c1f03924e5c08d81cd08e6056c22a820f02be0014028936509121a9c14c8edf07ba11345ad813905b60c6c1b9938f086a0d4c25d931285d715aca1691ff230d0a2628b87ab02ba4c020afcaa307d62a8c0af8a9f08ea2a6c14483dd087e2a720afc475154619dc14483dd153a057c16dc48926f50b062e7804885570ebc1c142898a725324551425f897e039a003c00706bd096e4de80391cf9)) (q (ReplayFast.packedGroup 6 0x85c02482e504560a0c23d886d17e64cfc5b640ff801a2584359809901aa0e8c2158603294e214a07eca1d098615041cd83a325124ba2072c9610dbe1f6c0c584c31cf61502070c6f301ce03840fb85110a2e28740728099001a258406a81df074e0edc12185412995039637980e101ce287494084be81c300344b086f301ce01d41c08a1d0e8a0adc1f683e505ea30ca06ec0e7033204f49a940d586f6035206dc14105f61f7206ac1c3183d03468f188c90856130405fc1c3001d02ee10386b48027004ca9c40b9855a013204bd041119a3d5a047d37711924f24254404f983e015c09a404d89e608b200dc3bd04b20d9400d85db09f500f606e8458803732cca3482391ee1003e0079485003600f400780b928b20d8460f804f1f56107ca74401b801e00f405c9459003614e40ad9397058a01340738041012e01440c784ef07ba023a05cc361001e00f405c804d01ce012c00d815b272e025c1c9831a812f010422582c50a7232ac18087770e6e0b9414f80bb012e239a05dc5392662362a026c309009902e61b08c1f0b02013e00d800f272e52143ec403d803614e41b0804f008202e405d8b5b003a32ac01e40bb81720d84027804101ce006c29c8c1f0176224c05f83b31956116205fc361183e013c073801b0a7202e405d8893001e01040ad8cab08b20e8435e80f68177073c0fb954a8173013c073801b001e4e5c1b08c1f017202ec0e881c1170a009205dc0f306a60d840ad9397183e224c41684290f1e07ac02482e5053e111c41340b9809e006c007939706c2307c0f187d90049025e04b80ad26de063c277808f924a186a027d485001d006e007948500350136902837705b5006e0078361183e039c020804d011e006c02786872b5e0f74504404f80360d8460f800f01ce013404780410d9e4e5c14a804f004a117c3bb877b0ef21cdc38787f30176345c0c2857108fa055405c404f8082039c047804f05aa0122027c041052a1b3c073939708da0554ad788e1146a3dd452e81850102150c02782f480370354020815306c2307c00780e7009a023c3678025124a0c143bb87790e6e202c3f9801b030a02ec2c7869f013a02fc5c38048817f4e5c1ee8abe81770a540d8401b8082054c36783050ef21fcc3bd870f124a4e5c2b880b90c4a195c14a84eb003502e62c780bd0aca025c463408f80821b3c9cb847502da0a5418388e10eee1dec0c287370e1e06cc0b9808f0efa02ec0b180e505ae02e427588bf043502ee02088250ae20d7401240b985ae00942b882b501fe11cc0d1408f852a05b49cb8361031a079c16b80250ae202e42758219011e22fc1ff816101c102e664b80b9089a0862026c041001e4e5c026847502da014414a818d03ce0b5c05c84eb043102e60f39397031a22fc07092ed00910136020800f272e013414080bb017211341b383dd017e034423e8cb10037006c31088bf0be9034668b856b10da1fdc091913a817f11b4299862481730a04020939715da02e205dc04102aa01448ce80d107ba4e5c1608abe809b012c020800f28b20134028809d233a22942268794813b01041968048809b01049cb804d052a027405cc7b927f10276a2c87770ef2202c3f986171a2e0f74310404d80824e5c3e38687124a0f7432b400f801e027406280e7017202ec2e48041052a332c3bd87710eee202c01f8361183e036c0268215017e21b430b85ff025a20946f583ff081e049ca8f832108cd01360e08041018a0a54665877b0e1e1ddc39b834d007e01443be804d10fa06cc4708081012e05cc0c281eb104a0814162827f18f2296206dc041018a0a5466587790fe61dec38780e703da03f43be80db0aca160ca7d827e81fb0a5466587790fe61dcc3b2877b0e36085405f87150ce622a47ba8847059203f42b484d105520a9c2d6917d0225036e02080c5052a332c3bd870f0eee1cdc06d820e8177010414a8ccb0ef61c3c1a6861504f609842f5869f017622a40208361042a0e94028877d0c32238413f8185104a349205dc8a9043d02e604e8041018a003c23a80b901760346278827a8173215c04e8041018a003c05c80bb8522012205cc4751eea1c842b385691136227c2688651090e012204ec09d06c2034405d815905c60b7408191e9171102761b08c1f01a2009405c829715ba0124189803f013a172411e84310d1a18ec20d890524724fbc850409d86c2307c00780d10772009405c829715ba012401f8a0f013a0b349f78a97084648e463a841914dd03461b080d1020a043e0798190820b0d8406880bb02b2040e18481e305ba012c0eb8329008f011c11140d181760d8460f80d106123aa4028820703a207740f1904b2a960cdc7c68f2324220f042af845907424362068c361183e003c0128049017603440288043052e040c518825d040e568c50c410381760d840078049183e0094068805100860a5c189815905b2040c10f80ed040e3d3ca5e816a82070d8400780bb0092307c01280d102a20b6436695970206081c5844103983e009402482cd040e04bc57840d1807e085405f82070d9a0b64166865908ce19cc63a83250b9215342f7868b100d02ee00781c906c20a040c88361017607741408159183e480c8f493ef0a1a3f3c1168049046e428205dc159001e0d845ad849d030204f40e481c7050d02e61b08190813b) (q (ReplayFast.packedGroup 6 0xe2c2e48049007e05cc2f080e703da01040f1875103a20b1410b8893105a001426e86d101fe07f40ff8273029e0c143bb8757049a0a3c78282b3155d03fe00481732a9605f4a948a07155a1c9c3ea874681eb039c00481d1007e05cc31784ed01fe0e0c08281fd03fe064c063827501ea0ab4170810d84e6127c19941059cca07143e840ff80120124020862f065a000c07380ff03fe031c13a810505c2102c1994105a3a60b94381842a81ff00240b9954b2916102c9f740f5a3a62604172842b24861c0a077c049001227fc1228d6a817318bc0db8421235e46e2042c00902e631a47d78ed0809b395476194571d0d00ee0048084804303bc00e8965007602e2004c0f30042012c0f980490012013401080090137026c15b404d80f20cb41038040804300846948049009603a421480f301de018412085db037e013415685bc804303cc07a802101fb03cc0f1819103a634a40738125113903d60798009008e008206bc84d040e1434036800f186d011e0608d2901de03cc45b8e0b247a12b43179177008e035c46d8a1501ba0d04151404781de03cc2869485008d035e42982e5012b04f40cc405daa122aba01bc0c509150086004804b001e54a40eb8ef101ae3c12004c0c100422d6c02e80e701e600240b98095272e00fc17a803703a203960c0889d09121f3204ac03f00422d6c02e80e701e600240b9831d03020bd46408571066d00de25f8c808043017407380f300820084004804b06c207cc50e828f018255340f68173006e05c202ec0f300ba2d6c0248159093a060446d8191027a071ca6880c1012a069407a40958096075c001907521a208fc0ec90f30842437a02ec1730012008402480f3009607cc0d2824101ca08dc02e803f01d2025407a804d02de0e04150817120663c2c3758fea81eb08dc2ed800d1ffd02561878361007e18f40e880f50ab21f2c81d908b1e2a42a40f6809481eb081c0a540e58182009201bc1f7228204e479640218092039401b804b0042035419481730612075c12284290a79039601b83b101aa0ca4004804b00820df469480e703a207b407280f303ad03960b98281051e25c412d921b01c900de01b837d021d00de0df8373076200240b980e703d6070401b80f5001e0df40449397167d00de0208329009603f40eb4009806e03fc02581f3125a0022081c2ff27f205b201bc0f303c6064429a803704da039c1f286a90b060cdc1db926281ff03040f180250482012207ec28f0091035e103806c819f46648ca40bd840e006a04dc2070001009e07e80cf06fa1b7c06786310bd60d8401c81e3058a081c07f80d703a20394033803f0af614ac00d804b0bc205c401388630a1e31b46ab914502a2026c05e87810ada1b24384919708f1033e01c81e3058a081c07f80d703a20394033801b061a012ca42803f0dbe04dc07d806d0bc205c4067800510c6143c0a888c516cd03fe36f803b126103f636f820703ba552c252888b037a067206bc2b115f901e6073800187d601e400d8001052e01b2000ca8f0a9e11d45698a0f013615b40248add01ae0b743c98539000218dc56484831b9900062f7847515a61b242a7856d05de00040ed8749102e488492681b527820f2a06bc049151e11d456986c90a9e054454b8a871712035c9a080fb158101e61f5801b109a0a5c5078079022a2b2203cc8450a722a3c2f78049077211d42b6803f00f22a5c537842718e9024601f842908dd01de68280488037039c00d83090122009400d80e7010e0c240078049012203fc1f5803f00ee4a8443380fc80ef006c07380870612003c024809101fe0fac03b80fc802750fc213801280ef0cd401f8077091e045467b847681ff285c01282cd05b22bbc09784dc81fb2c2416c8a188123006c079801b01ce0fe404380490612003406a803f07d60a044338091085611c45848a1902d62c1c16c810c8123039c01f801b0612003443380910d5e0fe404383f326860dc414b823107d64a246d98cdc8123006c043837101ce0a5c118804906120034940808d001e035401f832f14021fd43c387bd15320fe417d831308a202440f8860901c310b4227409187b60f7a00dc0910182039c03680490122003406a8159240a48c494080e10dbe521404c805511ba1d3c00d8af481c30354073803f001a4a04197925301c239a4024800f01fe0dc442f8c691dce08c419881d103c613243c094891dfd02460738159012203f49c692310d6903f6070804901fa03fc00780e7109a056408181050a1a2b9c57d812915dd0416031954b01ee1e3c0ef81cf008a28dc35e4103801e039c42680e114362c2c57c82d900c6552c0ee90ba81ff0a4c1428aea81fb039c0ac803f01c21b7c37980fb07ea04dc91e81d103ba317457e81710af6033c6368781232e515c072d04b1ece06947f540cf919604dc0b8836106c6139481190d1034a3ee2048c0e700db037c0ac91e909f216c403692e509e61a9c16e831480db00e40ac8d2903aa060404880cf00da1682070c9fd01c20104a428a7281c311d4539939714ea1b2459e83dd286229c202ac0e1001a144428b8a1d01aa02644b081d106ea039407380552b3637d40a188c680ab035450e8517001a038404c81d107d60394062804103c62584162851107b603f43d580550d661b1418287770eba03fc1df86990082) (ReplayFast.packedGroup 6 0x5cc23b804901de0064004817300b501c60b981d108ee0224077810103a205cc23b808911260c24020828100320a7c15d91af1b16181c2c183ff083e0f7403883ad0e060834172864d1b5904060e8817308ee0224077800e81ef106c03840ef9126006493385b316c207a2044c281061205cc0e884770112002441680ef10720104162800527f21de43f987750ffe1dec3b8801905ca0eec07a83dd0dba498c26e8041000a1b440b98471074603dc2e4882f256a2f3207bd4990aa503d626e841d077e293c61f8bde81df0c2402082c505020024044882d000a4fe43bc87f30eee202c368804903a20a7c07a84dd01ee0f7407740f789ba0014557883b17cd03d60b98477272e107419b83bf028a0e641cb408982e6074423b80f50722022207ac049061201041628281001e0fbc09080050eee1de440587f301124e5c1ee84dd01df036441d92b517a5036600280410afe467455540cb819608ec70440cb803241ec120906a8193006486482372119022e06a808a818f00240618241008502e682094572191027e00c800902e604cca948258811f08ec83a408b885200642ed8d6e800700640018241046e41f203fc0490032009411d908b0eaa4282030d397180e498a00ac019048e0052027c6a70d52072c132401980320ecc00c8429009e006406a817300c201fc913803f083e18bc048842510e2003c10381eb011e130203fc061009e012400c80d5012210949948297004a0344123916e80ef0c4c133843d03fe2412030c04f0612022a027c0190852012400c80d5001205cc027835300c2039c25f809100ee1c94012407781aa0d52030c04f06a6006407381d100c209ac1348267084a1c7444e942b01e213d2030c01903860a7a027c01901aa013c08280e6809f012400c80d5042e00240b982c503ca1364212841f0c5e003c073804103a207b41968003009e37ac06386c506021ddc3ab824d101a03dc0ad8061079e08a4878904b171a2d92030c06101aa4f349f7803306de4342027c62f00120eac44e85390d521ac4a15923110ca498c23583ca805347a435a401980920064006807700fe05cc014804f183e0dc405c81f7013e3b9c2d08093099902e600c8029009e0dc460f804900ee01fc0b980b901e208c4134873f1e8a1c740bc404f803201dc03f86f3009e032c00c807f00ee05cc024800d0012015404c83b5046221e49188c40809f01fc00c803f009201dc0048173017203340f5804f01261c741ba8820817300240b98221048e0872014c0490032003403f80b9001e00a404f80ee8053006405c83710202003403f8c1f00ee05cc01480cd01e208cc5a493c10e7e168434983b71a5d02e600c807700fe1bcc06480b90197164c6688cbb0c8e2dfa05cc07f0032003403a86f3142a00240618173007e0cbc06583610171032e027801881931bcc024800d001205cc15b809924620ed49a9887880330124064807700fe002410380410032482ca068075004a0b4c16a8383105a295200cc0c900ee081c065804902ea01041a9807f001205cca9c955b021a1c9416a85bb1b9e05fc2958018819701dc10380c900fe032c14f807506a9032e03f8077040e05cc06483530bc2099c14d800f019616ec6e781eb00d6285407a40cb80fe01240b983530bc20362064c07700fe00240b98207007e04148bb83c5038207ac91882f30196024c06441058092010400481730c5e0cb407f8dd7191503fe08b923107ce504450a40d9820a03d203bc0770012039c06c808706e247a411840d980ee039c21e831300920d4c03f81730bc203fc00780f501b20412086c10d034e4072086c0091d81041612380090e4a54a476285d5204103fe445814681eb00240b980c32a7202e6a9480f480ef01fc07380770de60dc4036823080ef05cc004819119520002014c049017200a40b9803f065e01dc004817d0e5e03fc12082470086403c78f85d481ff1e2437e80c328a60da480b8d4d217d03d62ea901081df54a405cc6791dee43fa056c71d0801025e1b8805500ad01fe004807f1692329c18480e7012e08c48f194d1053e12f491c8401241a02b410084b9092e1b741c18336812f01fc18480e70172025c1b880f10e3a1a5a05cc07f0502012416282170612010408187770eae09342e480e704ce09a40e88b49007e05cc27680f1113a1c740ae81af09e9025e03f8267165101fe03f808b85ba081c036822c80ff07440f18049042e0104073807f22ee08c48f184bd096a025c04580551179022e1b0803f02e60cbc004862f0bb20cb4aa5808a812f012401f8173065e0ed431780ef065a43cc042842b16c2122420e407f81ce01040e881e3009200fc162821702e602e4006832f00fe0d8402a8371065a08cca3b810305c21ddc3ab824d010a07f40ff810d018d021600480430ea205cc04580850d0239a40578efe8117002402195290baa401a03fc0b9001a039c020800903a2078c02482c500ae307c119947704c617f409282a1018a18b406586c5060a1de43f98327003a01fc04b828f0116001443692cf179d025e01f8173065e07b4004875108ea05f42c787270ace465c0dd88cd012e091482d40b981ce00240e8803f01ea0e2c21091af01fe0e0c0828193018e065405280b90665041673288c70d6e4b9207fc0f5084246bc2dd9477078a0abc213846b0012)))) (q (q (ReplayFast.packedGroup 6 0x95c4164003803200a40f181730006004c01481e3005a0cd401a8019001205cc024802f020e145c00a808d034e23b40788444805f004c01481e3005a074c19a8035009205d403a808100120e0c1f5802507b60edc19c802f040e01043dc80c505aa0b4c1ce8b2714b900d603a8361003200240b99529053a012450a8a010186041c03f402d805a00d4014809303c6004c00c800902e6012401b8107002a02340d388ed08c600744ac80e6806f00b40248175006a00a404981d303c6004c00c800907060f6c1db802f040e0a7c17e8253006500be0048173242205fcaad810d287e0e32016c0350052024c0e981e300260d84a948079040e094c00c800902e6012414f8a01020e0e0c1ed8036805300640b9802d0052000e121800d006a000a014c02d00260d8401a802900aa026c04f954d007500a6016802f0092004c1b081d1006a00f40148207003205cc1ed8071001a005c10483d904b2502407d4071803200241c1928b02f500a601480e6807b05dc0048173043a08fc1228084805f00d40e8802d00260d84a94807903da081c0208049065a032478d94a3243202e2016c281002600640048173009200b40178035007a07ac03a8071040e12fc0e080410106041c00a81130119020e004802507060b1c16a83db06722e4c3388c9901c501c6043802e80bb191c172403d80260f6c017803d002600d40e8817308ee145c30f80190e8223ac1dd8647092e0b0c246944b1d2900f60b981d108ee07b401a802f009200b40ba817700260d84004838304e200240b9817f021a556c1fd87de805f00b40248019001205cc017803d020e005404681a711da13fc25f819d23d2097a01ec173005e07ac01a8049005a05d40bb801306c2002404480250b9208ec1c183eb07b60ce4afb810d2ab61f7c1988781233600f410381c100822c941ad80c500b71b343ce403d836a006400d8d310dc6324c84c402f803205cc0e8830908ee0a7c01780db096203c401e801703261f94026c80505c900f60e8817308ee0c2414f80df00321c748f94037872e00ce8f980a9082100be1848009002600d41f5829f01be05cc0e8847703da00b4078838307b600bc0fe81ff032a09bc0f787e500660c2c5bd403385c21c0c09f402f801205cc0bf810d2ab615dc3ef402d8092004c1b08019001205cca94802d010e499c14e81ed066a1d4401785e107d60e0c0be83db16c21c9c8458f2d232e08ec01b8a0f21fa1bec2ea808303a23f94a2a901e805b004c1b09529009205cc03c8207008200d4017802d03d607041f090fc805f0d8400c800902e6041c1978a67279a00cc1ba9444805b004c03c8207008211d429c86cd05020b14180877303a2002401a8751053e037c17481ed06c254a400c81730bc205f43939197009a4f3437d802b005a00bc0aa82cf01f210041c183db03fa104201ac335002700640b9803d03c6004c121800d0852000e00c81730012012406380030195004e01e8013053a078c03a804900b6024c0e98019001205cc073805d199e00940618107034e23b417e8187006901760248105003200240b980f501ce0124082800901de20b2009c03d03c6016c0e98019183e003c01280f100ba0c4c1038019183e009402e8049020a02240ba800902e60a5c0388d7109ba06740094071801205cc3288f4f02fe0434a7b955a80bb0124667927902ad016e14081d303c6016c03a86f3142a017406c83dd155d0176043800900ba0354077825480bb0ecca74405b8092003c02e800f140e307c0f1804105a6009201ec05b003200240b9804900e200f412180c701960034001c0030eaa322c0d5808e807b0024038804900b600640b9803d011603dc305809f001a176c10482590cd6089c3c387bd08a503ee00c85db209e08fc81c409f82ee0744004875102e600ec1e78027066201040738781051e07b48cb809e81ef01240bb81d100121d440b98c1f0076552c1e783310f02465c07b8207005300249188159005103de60f80e71e0a07b404fcb7921e1022e01e80710092016c00c800902e654a412c800d2462022c2f1923d10a65214557408b8012016c0248071007a54a491881730032096421380d700c22aba01ec0710092016c00c800902e6003c04581330b92003410e803d09222d82045c0710092016c045800d013d022e0078049003200240b9803d0116056418780fb09c9022e0048049003205cc01e800f03a2039c449872901ee572a038c05b0116012202dc07100b60064004817300920404087810707f20054500808d04be54a4089c1a711d9043e038805b021e01d426e817303d6021c10381c1270a0092087c101009201c40b9805b03d6307c2f0810f040e0704088c1570049043e0738049183e022400c8009052e009411d810f1d2e00642ea8ffe821f039c6a18d710339041606a802508520052080c42900b6012406a8089802a0092038c00f02e6016c00c8009009202fc0388207011203d60838a01011a0da47b1408980ea00240b982f529d101c6043800e80b707440388c1f02e611dc0778071183e074402d800506120104162828127f21de43f986d100321dec2c78565092e15ac38d8089272e0f7442e8a4d00c211c423f8849179902261848041058a0a040e8807100b600149fc877b0ee203540b9847708260cdc07a83a90289016e60f810701aa) (q (ReplayFast.packedGroup 6 0x200413c80650cb61034034845c802f001c02285170a22004c9408a1d04be124c24b80930c8e191407880170341011600384e7002603c414f928101d602e400b8029803a02940bc401789ce016400e40138026078c003861f058a0a04024804102061ddc3ab807d042e145c9408017091a139c0478a1d0802016c04580d50b2a106c30183be802f145c288861f0786017424b4013858a0a0402480070082040c3bb875700fa085c27381d1282603c406d80eb0962004c05280a08027139c00b80c700b20132003ca1d002600a400386f3004e026a014c0450052004c0318049017a01b40008293050a0fac5bb4045805202ec0098159246202f4000954b03be1e3c0e7804506960e0a05dc0290026056491891e9017500a650e80068027004c50e80090c5e4a840098a1d0051006e10b807c8027287400940198032006a001c0030929033e00180ce800307b4000406d83da01b203cc1ed00f10346072801a81974d4c00d40c98006034a063c7e5003502e639f801a816b0bd400d40b38ae2006a058c1ed07ad02b644e801a8157000c4af40a983da2b82053c1ed0d69029638e801a814347cc00d409f800651aa04ec81300350256102801a812307ec00d408f8402006a045c57d003502260018f80810f000c7c6408580063baa041c0031efd02060018f8e80ff000c7ab407d8006092203dc0031f8901de0018f3c80e7000c7cb407180063d02037c0031e8501ae0018f9080c3070400d405b8b06006a02cc1930035013e0018f98807b000c7b6403b80063e8a01ac0031f3500be0018fa08017000c0054013813a039c02080090026018c01a802f23124a8425880ff07c603141cf87770ef2202c3f9802500920b54169886708961f641ce888310fe073201ac0030012004c3c78f7f012210a40c187d8805f000c0048f8c805b0cb4020401383ba004c014c04900060024020809b051e3e3200ac0030082039c19681ed1f1e3d5c7758f8128ae1cf427140138092000c0048041065a3e32004c0f30026002414e800e80270024014830900fa002402480070612004c00a84e0805300240098029091e0c441848007244a0b7c346883d0c8210a419b85a90802042c0378257014100a600482970026001c18484e10052109c01640298006009448c8dcd10d63f5200ac3430049004ea428009800e004c00a81df0f1e073c950918901ce12cc0568029005e20b4004800f0b36224a017c00700fa0e1a014c48908560efc1ee84611c7500560018015017e125200ac013000e01241c3811101ce01ac15c401380060774162800700920a0402080e703c6040c0e887770e6e1d5c0758251049202b438e85c9042e005401a801310d20a7c0148003092a00bc557401381ce1224ae18013053d00d600e880500f62544172401581d6074407381c3083e109414f8fab002a004c44984930161001e07980068067000c1084029806a039a003c033000e0124103801b231212d425881cf25421e3c1898309052e08c401480ab06c20fac0c48667181e0cac3c387bd1442114c22782bd11a617b431a86a101da0b6412e402986120092003c007084e00cc14b83130612001c0148049040e01e47f38231120a10942618203070500ce01480e70076073c95080332932227201dc0e7000e00a40248281006600ec03a8025076e0bd201dc00301ce010416281030eee1d5c1248251042e1724a4c8d39118e04f442986d30cfa255c155403381ce0104003802900920a0414f80eb006600942138281009200a4073803d272e001c020829f01d600cc31d8ceb0c860372019c003058a07442b881030eee1d5c124821700660aaa01ac94d118d001e01a830906220c4c01d81df0f1e0e0c9509189040e073c34684b1096612d4101842b052e0a74118844103e2001c3278d2f069e01ca003c8ff0dae0d2c003403b806a4ca41888309052e03ac10380790076489416f863f07ae01ac23b403b800600a4a1f955b06c2012401d842922ee17847d694610f0a1f8c8d28d131f8605fc51b8d30807755940688fe6806b00d40148049004a00ecae181088077039c140803d272e1a34992883d0b920fdc01d8095078900f602082d505a60e7438c8a41104a467452e403b80060a0402080c5073e1ddc3ab932528220fdc10b824b06b22c9402d83e6806b000c07380410052012414082c503a2040c3bb875704a209242e48217006a03ac00a403586fe526469c84d5040900560e880e7053e0fdc9388014805300a401a878f2312067c103928b03ba0bc4039841b1bd60294107403580520edc01a8309084a197c1c1403580520edc12f803501ce07f4249829f01e2029c13781930e06013201bc0031ed23d640678f64805300a43c78383098a077c078834505fa01ec1df4029807600a40f18036807700a401d829b16c20ecc1c1403b81ce00a414f8193060500a6014825f006f012403b91e916c20e0c214800312cd00a6014803583860a32014c00305020b14184804102061ddc3ab87370ef6039c0fe82e906c20124a06829f01be09bc200824f01f2172444b83350026031401780291df23eb402c93c7016608ba017c003030a06b2016c0031fb202d47ed40299cce000e01f80028033189c30f830903fa124c24b8b7b0f4e0ea200ac2e523e625b426a4013a72e0b949318061009e064c402400986c2) (ReplayFast.packedGroup 5 0x139c26a8094802300040018009000e004455780c1004d004627381d100022d6c00480070182060470580ac80070024003800100061b740ad811d09ca04dc0558197013d000e00480130de6139c0088049000e000404c92310196000c02b800d10f1004e0f180110012000401f8007013248c43a281c30192027c12b833707a622ec05184aa8017000401f80090de605342738075000e03f400580c1016a3202008c0090002070c06088db0155002e0048001038603f4023400980165214000800916b6002c9cb800f0092001c78284e71b72020c0e880d08017003c0008c1f000e00440c8800a802307440f1800100122d6c007804b0092001c074831d0302008493a80110a1a2572008c03f1e0a0b9404081d7010a391c03f40098012000460f4009801e0004003800900173c140434009800e48c400091e901ae02f40ac80a72a95000e05f8002800f03cc1a9800925020d4c0048001183e0a6c1fc804900820ba4305800d00ae0354140832f000e01d454c8231011a280418c8369004600146dc84dd27f21b44017803b007a194c2e687730a8a131c0b4805f0f023ccc3eb85f303b5001e00383530012000460f83f909ce03ac078801901660cda003c00106a60024a648c1e8003001c1c08007001a012400580072502025c00980bd000201b47734001802602f4024800b000e4a0404b80d505ba07440f1823309920ef412c800701aa129c0248013001628741b080a9000208747348011035208e405780768027004c1c080068027001c94080490026002c003800d0486015406a8a1d06c20104016809709ce0204041808904660b545eb8061228a14ac03f4011894e0cbc1b081f301020224035808500fe138c038831902ce1bac05780670f1600c4008401383ba0124003800b00aa035450e8361005a020400681d103c62c8400a400b800e0e04005843b000e4a0400981d30092001c00583710612041c14b8a990462035450e83b706c22804046832f0fea1e143f187870f7a1e048cd82a5074e0cbc01b8017275211540708d2e802f01ec06780728027001c06a8a1d020e0cbc1b0804900160c241888371052e08c40468a010fea1e1c3de8023153202f403c846301d60fac17d81eb0ffa02c463a8db319ee106c00e802b00a60dd40bc8033027a0afc31a801314ca28c4ad1825c8027054422782e70bda234c3508a8125da08d2005c0070702001c00b800b0126139c07580288017005c0248007020e004c02284390c16010427392810502035450e836103d6129c05a80cd0122030c017803b001601bc0818f11007a00d4221849728a60594018877b0b5a013c31a87810ee2))) (q (ReplayFast.packedGroup 3 0x213405e806d004a3bc414985c0800b01d43798041051e2854a748aaf05662d8a001c007000201240048003001600149cb86dd02b6098ca428099246236e427386bb11ba214c04e8c33016d0016005800100060014004803f000e0044379884d09c202f455786c905de01b42b68027001a38b4734821d11d2194c2f5833e8023000c0048049000e0004020801100ea36e4557828f010500460058003001201240e882c509ce01040008005000e02649188745018a4b2c3bb87570022178c45b896107520252008c2c500822abc429828f0035002e00480070002002c0e880110f764e5c36e8263290a382c04c88dd0936) (q (ReplayFast.packedGroup 2 0x3c60f84e7004a43c479180092095002e00181dd000201d4379800d09ba002c024400d80060774379804100ea00e4003800500861e3c94094e9142a014438c400b80820b549408024801300e4021801f28ae1d0c382878918da431c1d792f521d5001600181dd0072001c00080490f1e4a04002800f005a) (ReplayFast.packedGroup 0 0x1000e000c0ee81e103be073c002800b0322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35057 : (runProg 6 (evenMask 217) (s35057,get4 s35057 0) p35057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h48 h52 h74 h76 h84 h86 h88 h102 h104 h106 h108
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,Z7330,(R u1 Z3 1)⟩,⟨(R u88 Z1165 88),(R (R Z5060 u78 78) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2095,(R Z5834 u48 48),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z6620 u52 52),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,(R Z4186 u78 78),(R Z7585 u52 52),Z247⟩,⟨Z1394,(R (R Z5230 u84 84) u90 90),Z1394,Z1394⟩,⟨Z2377,Z6068,Z2377,Z2377⟩,⟨Z3222,Z6780,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z631 15),(R Z4500 u48 48),(R Z7700 u108 108),(R u15 Z631 15)⟩,⟨(R Z1628 u24 24),Z5487,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),Z6254,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨(R Z889 u22 22),(R Z4763 u78 78),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z1863 104),(R Z5659 u48 48),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2850 127),Z6486,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,Z7228,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7361,(R u1 Z38 1)⟩,⟨Z1254,(R (R Z5103 u78 78) u90 90),Z1254,Z1254⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5942 u52 52),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3108,(R (R Z6680 u52 52) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4240 u48 48) u84 84),(R (R Z7624 u52 52) u108 108),(R u79 Z328 79)⟩,⟨Z1447,(R Z5263 u84 84),Z1447,Z1447⟩,⟨(R Z2503 u108 108),Z6095,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3244 63),Z6821,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4544,(R Z7730 u52 52),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5522 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2697 u84 84),Z6291,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3464,(R Z6977 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R Z967 u84 84),Z4808,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5709,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u88 Z2903 88),Z6527,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3666,Z7246,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,Z7424,(R u65 Z127 65)⟩,⟨Z1299,(R Z5137 u78 78),Z1299,Z1299⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R Z6704 u52 52),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4366,Z7643,(R u104 Z386 104)⟩,⟨Z1497,(R (R Z5299 u48 48) u84 84),Z1497,Z1497⟩,⟨(R u113 Z2533 113),Z6194,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),(R Z6845 u52 52),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4588,(R Z7766 u52 52),(R u79 Z750 79)⟩,⟨Z1787,(R (R Z5562 u48 48) u90 90),Z1787,Z1787⟩,⟨Z2750,Z6347,Z2750,Z2750⟩,⟨Z3522,Z7176,Z3522,Z3522⟩⟩,⟨⟨(R u86 Z1051 86),(R Z4845 u48 48),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1977,(R Z5747 u48 48),Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z6556,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3735,(R Z7267 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4136 u78 78) u90 90),Z7478,(R (R Z190 u66 66) u84 84)⟩,⟨Z1363,(R (R Z5183 u48 48) u78 78),Z1363,Z1363⟩,⟨Z2339,Z6035,Z2339,Z2339⟩,⟨Z3197,Z6754,Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4428,Z7676,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1535 86),(R Z5429 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2570 113),Z6220,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3298 127),(R Z6881 u52 52),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z811,Z4704,(R Z7836 u108 108),Z811⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6440 u52 52),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3578,Z7196,Z3578,Z3578⟩⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),(R Z4879 u48 48),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5780,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3002,Z6588,Z3002,Z3002⟩,⟨Z3810,Z7295,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R Z7338 u108 108),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5065 u78 78) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2105 u42 42),(R Z5857 u48 48),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,Z6628,Z3068,Z3068⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4198 u84 84) u90 90),(R Z7592 u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨Z1399,(R (R Z5234 u84 84) u90 90),Z1399,Z1399⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6079,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3226,(R Z6788 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z660 79),Z4516,Z7704,(R u79 Z660 79)⟩,⟨(R u88 Z1643 88),(R Z5505 u48 48),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2636 113),Z6263,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,Z6928,Z3392,Z3392⟩⟩,⟨⟨Z923,(R Z4767 u78 78),Z923,Z923⟩,⟨Z1886,(R Z5668 u48 48),Z1886,Z1886⟩,⟨(R (R Z2881 u24 24) u52 52),Z6492,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3639,(R Z7233 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R Z7390 u108 108),(R u1 Z45 1)⟩,⟨Z1260,(R (R (R Z5111 u48 48) u78 78) u90 90),Z1260,Z1260⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5962,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z3118 u108 108),(R Z6686 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4316 u90 90),(R Z7630 u52 52),(R u79 Z343 79)⟩,⟨Z1471,(R Z5267 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z6171,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R Z6826 u52 52),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4552,(R Z7738 u52 52),(R u15 Z731 15)⟩,⟨Z1712,(R Z5531 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6310,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,(R Z6989 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z978,(R Z4815 u90 90),Z978,Z978⟩,⟨(R u102 Z1958 102),Z5714,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2914 49),Z6532,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3682,Z7251,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,Z4028,(R Z7429 u108 108),Z139⟩,⟨(R Z1309 u10 10),(R Z5146 u78 78),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R Z2240 u108 108),(R Z6011 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),Z6711,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4378 u90 90),Z7650,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1503,(R (R Z5303 u48 48) u84 84),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6200,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),Z6852,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4642,Z7775,(R u79 Z754 79)⟩,⟨Z1796,(R (R Z5573 u48 48) u90 90),Z1796,Z1796⟩,⟨(R (R Z2776 u22 22) u38 38),Z6406,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3540,Z7180,Z3540,Z3540⟩⟩,⟨⟨(R u86 Z1058 86),Z4853,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2001 u40 40),Z5751,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,Z6562,Z2965,Z2965⟩,⟨Z3741,Z7281,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4146 u78 78),Z7567,(R u1 Z201 1)⟩,⟨Z1370,(R Z5190 u78 78),Z1370,Z1370⟩,⟨Z2343,Z6040,Z2343,Z2343⟩,⟨Z3201,Z6762,Z3201,Z3201⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4450,(R Z7681 u108 108),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5439 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2576 113),Z6227,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4714 u48 48),(R (R Z7846 u52 52) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1833,Z5615,Z1833,Z1833⟩,⟨(R u63 Z2811 63),Z6452,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3593,Z7200,Z3593,Z3593⟩⟩,⟨⟨(R u86 Z1120 86),(R Z4890 u48 48),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u104 Z2065 104),(R Z5785 u48 48),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z3013 u90 90),Z6595,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3817,Z7303,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,Z7343,(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5070 u78 78) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2112 106),(R Z5863 u48 48),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3093 u52 52),(R Z6663 u52 52),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4212 u84 84),Z7599,(R u102 Z277 102)⟩,⟨Z1407,(R Z5245 u84 84),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6084 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6808,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,Z4532,(R Z7720 u52 52),Z691⟩,⟨(R u88 Z1649 88),(R Z5511 u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2681,(R Z6276 u108 108),Z2681,Z2681⟩,⟨Z3399,Z6960,Z3399,Z3399⟩⟩,⟨⟨Z940,(R Z4776 u84 84),Z940,Z940⟩,⟨(R Z1896 u38 38),(R Z5683 u48 48),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6503,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3645,Z7237,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3923,Z7394,(R u1 Z91 1)⟩,⟨(R (R Z1285 u73 73) u90 90),(R (R Z5123 u48 48) u78 78),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2192,Z5968,Z2192,Z2192⟩,⟨(R Z3122 u108 108),(R Z6691 u52 52),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z353,Z4328,Z7634,Z353⟩,⟨Z1483,(R Z5274 u84 84),Z1483,Z1483⟩,⟨(R u113 Z2525 113),Z6176,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6830,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4576 u48 48),(R Z7745 u52 52),(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),(R Z5539 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2727 113),Z6328,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3496,Z7008,Z3496,Z3496⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R (R Z4822 u48 48) u90 90),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5728 u48 48),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2930 49),Z6539,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3699,Z7256,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z160,(R Z4035 u48 48),Z7436,Z160⟩,⟨(R Z1314 u10 10),(R Z5154 u78 78),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6019 u52 52),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3177,Z6719,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z423 1),(R Z4404 u90 90),(R Z7657 u52 52),(R u1 Z423 1)⟩,⟨Z1510,(R (R Z5308 u48 48) u84 84),Z1510,Z1510⟩,⟨(R u49 Z2546 49),Z6210,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z6858 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4678 u48 48),(R Z7789 u108 108),(R u15 Z760 15)⟩,⟨Z1809,(R (R Z5582 u48 48) u90 90),Z1809,Z1809⟩,⟨Z2781,Z6412,Z2781,Z2781⟩,⟨Z3557,(R Z7185 u52 52),Z3557,Z3557⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z4857,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u104 Z2007 104),Z5765,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2980,Z6567,Z2980,Z2980⟩,⟨Z3749,(R Z7285 u108 108),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4168 u78 78),(R Z7573 u108 108),(R u65 Z226 65)⟩,⟨Z1377,(R Z5214 u84 84),Z1377,Z1377⟩,⟨Z2348,Z6055,Z2348,Z2348⟩,⟨Z3213,Z6767,Z3213,Z3213⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4458,(R Z7685 u52 52),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5450 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2606 49),Z6232,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3323,Z6908,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4722,(R Z7852 u52 52),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1847,Z5640,Z1847,Z1847⟩,⟨(R u63 Z2821 63),Z6460,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3613,Z7218,Z3613,Z3613⟩⟩,⟨⟨Z1142,Z4896,Z1142,Z1142⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5823,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z3030 63),Z6607,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3828,Z7320,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,Z7353,(R u65 Z29 65)⟩,⟨Z1236,(R (R Z5098 u48 48) u78 78),Z1236,Z1236⟩,⟨(R u106 Z2168 106),(R Z5870 u48 48),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3097 u52 52),Z6672,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4234 u84 84),(R Z7609 u52 52),(R u15 Z305 15)⟩,⟨Z1427,(R Z5257 u84 84),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6090 u52 52),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),Z6817,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R Z4538 u48 48),(R Z7725 u108 108),Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5518 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2690,Z6286,Z2690,Z2690⟩,⟨Z3455,Z6971,Z3455,Z3455⟩⟩,⟨⟨Z963,(R Z4781 u84 84),Z963,Z963⟩,⟨(R u102 Z1901 102),(R Z5703 u48 48),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6519,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3660,Z7242,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3982 u84 84),Z7411,(R u65 Z116 65)⟩,⟨Z1292,(R Z5133 u78 78),Z1292,Z1292⟩,⟨Z2203,Z5988,Z2203,Z2203⟩,⟨(R u63 Z3128 63),Z6699,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4354 u48 48),Z7639,(R (R Z376 u24 24) u40 40)⟩,⟨Z1493,(R Z5287 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2529 113),Z6188,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R Z6836 u52 52),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4580,(R (R Z7760 u52 52) u108 108),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5547 u48 48) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6336,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3512,(R Z7031 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z1044 u22 22),Z4833,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5740,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2946 113),Z6548,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3725,(R Z7262 u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4046,(R Z7450 u52 52),(R Z167 u12 12)⟩,⟨Z1345,(R (R Z5168 u48 48) u78 78),Z1345,Z1345⟩,⟨Z2315,Z6026,Z2315,Z2315⟩,⟨Z3191,Z6748,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z525 15),(R Z4418 u90 90),(R Z7664 u52 52),(R u15 Z525 15)⟩,⟨Z1519,(R Z5312 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2550 49),(R Z6215 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),(R (R Z6875 u52 52) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4692,Z7807,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1813,(R Z5586 u90 90),Z1813,Z1813⟩,⟨(R u86 Z2794 86),(R Z6430 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3572,Z7191,Z3572,Z3572⟩⟩,⟨⟨(R u86 Z1108 86),Z4866,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2029,(R Z5775 u48 48),Z2029,Z2029⟩,⟨(R Z2990 u42 42),Z6579,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3769,(R Z7290 u52 52),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4176 u48 48) u78 78),Z7577,(R u65 Z237 65)⟩,⟨Z1389,(R (R Z5223 u84 84) u90 90),Z1389,Z1389⟩,⟨(R (R Z2372 u38 38) u48 48),Z6062,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3217,(R Z6774 u108 108),Z3217,Z3217⟩⟩,⟨⟨Z618,Z4472,(R Z7692 u108 108),Z618⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨(R u113 Z2621 113),Z6246,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,(R Z6914 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4754 u78 78) u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1854,(R Z5649 u48 48),Z1854,Z1854⟩,⟨(R u127 Z2840 127),(R Z6476 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,(R Z7224 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u88 Z1158 88),Z4901,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2074 104),(R Z5828 u48 48),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3049 127),(R Z6612 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3832,Z7326,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,Z7331,(R u1 Z4 1)⟩,⟨Z1168,(R (R Z5061 u78 78) u84 84),Z1168,Z1168⟩,⟨Z2096,Z5836,Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z6623,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z249,(R Z4187 u78 78),Z7587,Z249⟩,⟨Z1395,(R (R (R Z5231 u48 48) u84 84) u90 90),Z1395,Z1395⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6070,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3223,Z6781,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z634 15),Z4502,Z7701,(R u15 Z634 15)⟩,⟨Z1629,(R Z5495 u48 48),Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6255,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,Z6922,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z4764 u48 48) u78 78),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R Z1868 u108 108),Z5660,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2852 127),Z6487,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,Z7229,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z7367 u52 52),(R u1 Z39 1)⟩,⟨Z1256,(R (R Z5104 u78 78) u90 90),Z1256,Z1256⟩,⟨(R u106 Z2179 106),Z5954,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3110,(R Z6682 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z331 79),(R Z4242 u84 84),(R Z7626 u108 108),(R u79 Z331 79)⟩,⟨Z1452,(R (R Z5264 u48 48) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6099,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z6823,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4546,(R Z7731 u52 52),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5528 u48 48) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u84 84),Z6292,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3465,(R Z6979 u52 52),Z3465,Z3465⟩⟩,⟨⟨Z969,(R Z4809 u48 48),Z969,Z969⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5711,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6528,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3668,Z7247,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,Z7425,(R u65 Z128 65)⟩,⟨Z1301,(R Z5138 u78 78),Z1301,Z1301⟩,⟨(R Z2236 u108 108),Z5999,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6706 u52 52),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4370 u90 90),Z7646,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1499,(R Z5300 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6195,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z6846,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4634 u48 48),(R Z7767 u52 52),(R u79 Z751 79)⟩,⟨Z1788,(R Z5563 u90 90),Z1788,Z1788⟩,⟨Z2753,Z6348,Z2753,Z2753⟩,⟨Z3524,Z7177,Z3524,Z3524⟩⟩,⟨⟨(R u86 Z1052 86),Z4848,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1989,(R Z5748 u48 48),Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R Z6558 u52 52),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3737,(R Z7269 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,(R Z4138 u78 78),(R (R Z7480 u52 52) u108 108),Z194⟩,⟨Z1364,(R (R Z5187 u48 48) u78 78),Z1364,Z1364⟩,⟨Z2340,Z6036,Z2340,Z2340⟩,⟨Z3198,Z6755,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),Z4432,(R Z7678 u108 108),(R u79 Z555 79)⟩,⟨(R u86 Z1541 86),(R Z5430 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2571 113),(R Z6222 u52 52),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3299 127),(R Z6882 u52 52),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4708,(R (R Z7843 u52 52) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1820,Z5607,Z1820,Z1820⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6444,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3579,(R Z7197 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z4881,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 Z2061 104),Z5782,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3003 106),(R Z6590 u52 52),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3813,Z7296,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R Z7340 u52 52),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5067 u78 78) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2107 u42 42),(R Z5858 u48 48),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,(R Z6654 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4199 u84 84) u90 90),(R Z7594 u52 52),(R (R Z272 u22 22) u38 38)⟩,⟨Z1401,(R Z5236 u84 84),Z1401,Z1401⟩,⟨(R u106 Z2386 106),Z6080,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3227,(R Z6790 u52 52),Z3227,Z3227⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4522,(R Z7707 u108 108),(R (R Z669 u73 73) u78 78)⟩,⟨Z1645,Z5508,Z1645,Z1645⟩,⟨Z2645,Z6264,Z2645,Z2645⟩,⟨Z3394,(R Z6929 u52 52),Z3394,Z3394⟩⟩,⟨⟨Z924,(R (R Z4770 u84 84) u90 90),Z924,Z924⟩,⟨(R Z1892 u38 38),Z5669,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6494,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3641,Z7234,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7391 u108 108),Z88⟩,⟨Z1274,(R (R Z5112 u78 78) u90 90),Z1274,Z1274⟩,⟨(R (R u106 Z2183 106) u108 108),Z5963,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3119,(R Z6687 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z344 79),Z4318,(R Z7631 u52 52),(R u79 Z344 79)⟩,⟨Z1478,(R Z5269 u84 84),Z1478,Z1478⟩,⟨(R u49 Z2515 49),Z6172,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z6827,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4568,Z7739,(R u15 Z735 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5532 u90 90),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2707 49),Z6311,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,Z6991,Z3491,Z3491⟩⟩,⟨⟨Z984,(R Z4816 u90 90),Z984,Z984⟩,⟨(R u102 Z1959 102),Z5715,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2920 49),Z6535,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,(R Z7252 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,Z4030,(R Z7431 u52 52),Z141⟩,⟨Z1310,(R Z5147 u78 78),Z1310,Z1310⟩,⟨Z2241,(R Z6012 u108 108),Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z6712,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4384 u90 90),Z7651,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1504,(R Z5304 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2539 113),Z6202,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3268 63),(R Z6853 u52 52),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4646,(R Z7782 u108 108),(R u79 Z755 79)⟩,⟨Z1798,(R Z5575 u90 90),Z1798,Z1798⟩,⟨(R (R Z2777 u22 22) u38 38),Z6408,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3542,Z7182,Z3542,Z3542⟩⟩,⟨⟨Z1063,Z4854,Z1063,Z1063⟩,⟨(R Z2002 u40 40),Z5752,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2969,Z6563,Z2969,Z2969⟩,⟨Z3742,Z7282,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4148 u78 78),Z7568,(R u1 Z213 1)⟩,⟨Z1371,(R Z5191 u78 78),Z1371,Z1371⟩,⟨Z2344,Z6042,Z2344,Z2344⟩,⟨Z3208,Z6763,Z3208,Z3208⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4452,(R Z7682 u52 52),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5441,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),Z6228,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3318,Z6905,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4716 u48 48),(R (R Z7847 u52 52) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5616,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u63 Z2814 63),Z6454,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,Z7215,Z3595,Z3595⟩⟩,⟨⟨(R u86 Z1127 86),Z4891,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5786,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3018,Z6596,Z3018,Z3018⟩,⟨Z3823,(R Z7304 u52 52),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7350 u52 52),(R u65 Z24 65)⟩,⟨(R u88 Z1228 88),(R (R Z5071 u78 78) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2115 106),(R Z5864 u48 48),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3094,(R Z6664 u52 52),Z3094,Z3094⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4214 u84 84),(R Z7600 u108 108),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1409,(R Z5247 u84 84),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6086,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),Z6809,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z692 u10 10),Z4534,Z7722,(R Z692 u10 10)⟩,⟨(R u88 Z1650 88),(R Z5513 u90 90),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2684,Z6280,Z2684,Z2684⟩,⟨Z3451,Z6962,Z3451,Z3451⟩⟩,⟨⟨Z960,(R Z4778 u84 84),Z960,Z960⟩,⟨Z1897,Z5686,Z1897,Z1897⟩,⟨Z2886,Z6512,Z2886,Z2886⟩,⟨Z3647,Z7238,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3934,(R Z7395 u52 52),(R u1 Z92 1)⟩,⟨(R (R Z1286 u73 73) u90 90),(R Z5126 u78 78),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2193,Z5978,Z2193,Z2193⟩,⟨(R Z3123 u108 108),(R Z6692 u52 52),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z354,Z4338,Z7635,Z354⟩,⟨Z1490,(R Z5275 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6182,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),Z6831,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4577,(R Z7754 u108 108),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5540 u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),(R Z6330 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,Z7026,Z3498,Z3498⟩⟩,⟨⟨(R (R Z996 u24 24) u52 52),(R Z4823 u90 90),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5729,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2932 49),Z6540,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3701,Z7257,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4036 u48 48),(R Z7441 u52 52),(R Z163 u12 12)⟩,⟨Z1341,(R Z5155 u78 78),Z1341,Z1341⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),(R Z6020 u52 52),(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨Z3182,Z6720,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4406 u48 48) u90 90),Z7659,(R u1 Z424 1)⟩,⟨Z1512,(R (R Z5309 u48 48) u84 84),Z1512,Z1512⟩,⟨(R u49 Z2547 49),Z6211,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R Z6860 u52 52),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4680 u48 48),(R Z7790 u108 108),(R u15 Z761 15)⟩,⟨Z1810,(R (R Z5583 u48 48) u90 90),Z1810,Z1810⟩,⟨(R u102 Z2787 102),Z6416,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3559,Z7186,Z3559,Z3559⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z4858,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2009 104),Z5766,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2983,Z6568,Z2983,Z2983⟩,⟨Z3756,(R Z7286 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4170 u78 78),Z7574,(R u65 Z227 65)⟩,⟨Z1381,(R (R Z5218 u48 48) u84 84),Z1381,Z1381⟩,⟨Z2358,Z6056,Z2358,Z2358⟩,⟨Z3214,Z6768,Z3214,Z3214⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4462,(R Z7686 u52 52),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5460 u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),Z6234,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3324,Z6909,Z3324,Z3324⟩⟩,⟨⟨Z864,Z4726,Z864,Z864⟩,⟨Z1848,(R Z5643 u48 48),Z1848,Z1848⟩,⟨(R u63 Z2826 63),Z6472,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,Z7221,Z3614,Z3614⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4898 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5824 u48 48),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z3035 63),Z6608,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3829,Z7321,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,Z7358,(R u65 Z30 65)⟩,⟨Z1241,(R Z5100 u78 78),Z1241,Z1241⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5871 u48 48),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3099,(R Z6674 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4237 u48 48) u84 84),Z7611,(R u15 Z308 15)⟩,⟨(R u76 Z1430 76),(R Z5258 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6091 u52 52),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),Z6818,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4539 u48 48),(R Z7726 u108 108),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5519 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2694,Z6287,Z2694,Z2694⟩,⟨Z3456,Z6972,Z3456,Z3456⟩⟩,⟨⟨(R Z964 u84 84),(R Z4782 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1905 102),(R Z5704 u48 48),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u104 Z2897 104),Z6520,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3661,(R Z7243 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3994 u90 90),(R Z7420 u52 52),(R u65 Z117 65)⟩,⟨Z1293,(R (R Z5134 u48 48) u78 78),Z1293,Z1293⟩,⟨Z2204,Z5990,Z2204,Z2204⟩,⟨(R u63 Z3140 63),Z6700,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4356 u48 48),(R Z7640 u52 52),(R (R Z377 u24 24) u40 40)⟩,⟨Z1494,(R (R Z5288 u48 48) u84 84),Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z6190,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6837,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4584,(R Z7761 u108 108),(R u79 Z747 79)⟩,⟨Z1770,(R Z5548 u90 90),Z1770,Z1770⟩,⟨(R u113 Z2743 113),(R Z6338 u52 52),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3514,(R Z7035 u52 52),Z3514,Z3514⟩⟩,⟨⟨(R Z1045 u22 22),(R Z4834 u48 48),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u102 Z1967 102),Z5742,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2947 113),(R Z6551 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3726,Z7263,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4122 u78 78) u84 84),Z7452,(R u76 Z172 76)⟩,⟨Z1349,(R Z5169 u78 78),Z1349,Z1349⟩,⟨Z2318,Z6027,Z2318,Z2318⟩,⟨Z3194,Z6751,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4422,Z7665,(R u15 Z531 15)⟩,⟨(R Z1526 u22 22),(R Z5418 u90 90),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2551 49),(R Z6216 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),(R Z6876 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4694 u48 48),(R Z7808 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1814,Z5587,Z1814,Z1814⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6432 u108 108),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3574,Z7192,Z3574,Z3574⟩⟩,⟨⟨(R u86 Z1110 86),Z4867,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5776,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2992,Z6580,Z2992,Z2992⟩,⟨Z3771,(R Z7291 u52 52),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4178 u78 78),Z7578,(R u65 Z238 65)⟩,⟨Z1390,(R (R Z5224 u84 84) u90 90),Z1390,Z1390⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z6063,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨Z3219,(R Z6776 u52 52),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z619 15),Z4476,Z7693,(R u15 Z619 15)⟩,⟨Z1618,Z5472,Z1618,Z1618⟩,⟨(R u113 Z2622 113),Z6248,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,Z6916,Z3352,Z3352⟩⟩,⟨⟨(R Z886 u22 22),(R Z4756 u78 78),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 Z1856 104),Z5650,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2846 127),Z6480,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,Z7225,Z3618,Z3618⟩⟩,⟨⟨(R u88 Z1159 88),Z4902,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2076 104),Z5829,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3050 127),Z6615,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3842,(R Z7327 u108 108),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7332,(R u1 Z5 1)⟩,⟨Z1181,(R (R Z5062 u78 78) u84 84),Z1181,Z1181⟩,⟨Z2102,(R Z5853 u48 48),Z2102,Z2102⟩,⟨(R u127 Z3062 127),Z6624,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z258,(R Z4188 u78 78),Z7588,Z258⟩,⟨Z1396,(R (R Z5232 u84 84) u90 90),Z1396,Z1396⟩,⟨(R u106 Z2380 106),Z6071,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3224,Z6782,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z658 79),Z4508,(R Z7702 u52 52),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R Z5503 u48 48),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6256,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,Z6924,Z3378,Z3378⟩⟩,⟨⟨Z917,(R Z4765 u78 78),Z917,Z917⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨Z2855,Z6488,Z2855,Z2855⟩,⟨Z3635,Z7230,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z7375,(R u1 Z41 1)⟩,⟨Z1257,(R (R Z5105 u78 78) u90 90),Z1257,Z1257⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5955,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3112,(R Z6683 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z340 79),(R Z4250 u84 84),(R Z7627 u52 52),(R u79 Z340 79)⟩,⟨Z1468,(R Z5265 u84 84),Z1468,Z1468⟩,⟨(R u49 Z2510 49),Z6100,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R Z6824 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4548,Z7735,(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5529 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2699 u84 84),Z6300,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3467,Z6980,Z3467,Z3467⟩⟩,⟨⟨Z972,(R Z4813 u90 90),Z972,Z972⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5712,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6530,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3670,Z7248,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,Z7426,(R u65 Z129 65)⟩,⟨Z1303,(R (R Z5144 u48 48) u78 78),Z1303,Z1303⟩,⟨(R Z2237 u108 108),Z6007,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6707 u52 52),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4371 u90 90),(R Z7647 u108 108),(R u88 Z391 88)⟩,⟨Z1500,(R Z5301 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6196,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3264,Z6847,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),(R Z4636 u48 48),Z7768,(R u79 Z752 79)⟩,⟨Z1789,(R Z5564 u90 90),Z1789,Z1789⟩,⟨Z2755,Z6402,Z2755,Z2755⟩,⟨Z3525,Z7178,Z3525,Z3525⟩⟩,⟨⟨(R u86 Z1053 86),Z4849,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1990,(R Z5749 u48 48),Z1990,Z1990⟩,⟨(R u113 Z2958 113),(R Z6559 u52 52),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3738,Z7270,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4140 u78 78),(R Z7482 u108 108),(R u1 Z199 1)⟩,⟨Z1366,(R (R Z5188 u48 48) u78 78),Z1366,Z1366⟩,⟨Z2341,Z6038,Z2341,Z2341⟩,⟨Z3199,(R Z6759 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z556 79),Z4446,(R (R Z7679 u52 52) u108 108),(R u79 Z556 79)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5431,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2572 113),(R Z6223 u52 52),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3300 127),Z6901,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4710 u48 48),(R Z7844 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨Z2806,Z6448,Z2806,Z2806⟩,⟨Z3589,Z7198,Z3589,Z3589⟩⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z4882,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 Z2063 104),(R Z5783 u48 48),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z3005 106),(R Z6591 u52 52),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3814,Z7297,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z7341,(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5068 u78 78) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2108 u42 42),(R Z5859 u48 48),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,Z6659,Z3087,Z3087⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4206 u84 84),Z7595,(R (R Z273 u22 22) u38 38)⟩,⟨Z1403,(R Z5237 u84 84),Z1403,Z1403⟩,⟨(R u102 Z2388 102),(R Z6082 u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3228,Z6806,Z3228,Z3228⟩⟩,⟨⟨Z685,Z4524,(R Z7709 u52 52),Z685⟩,⟨(R u88 Z1646 88),(R Z5509 u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2678,Z6272,Z2678,Z2678⟩,⟨Z3395,Z6931,Z3395,Z3395⟩⟩,⟨⟨Z934,(R Z4773 u84 84),Z934,Z934⟩,⟨(R Z1893 u38 38),Z5671,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6495,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3642,(R Z7235 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R Z7392 u52 52),(R u1 Z89 1)⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R Z5113 u78 78) u90 90),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2189,Z5964,Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R Z6688 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z346 79),Z4322,Z7632,(R u79 Z346 79)⟩,⟨Z1479,(R Z5272 u84 84),Z1479,Z1479⟩,⟨(R u49 Z2518 49),Z6174,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z6828,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4572,Z7740,(R u15 Z739 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5534 u90 90),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2718 49),Z6312,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3493,(R Z6998 u52 52),Z3493,Z3493⟩⟩,⟨⟨(R (R Z992 u24 24) u52 52),(R Z4820 u90 90),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u102 Z1960 102),Z5716,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2921 49),Z6536,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,(R Z7254 u52 52),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z147,Z4032,Z7432,Z147⟩,⟨(R Z1311 u10 10),(R Z5149 u78 78),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2250,Z6016,Z2250,Z2250⟩,⟨(R u127 Z3166 127),Z6714,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4392 u90 90),Z7652,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1506,(R Z5306 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2540 113),Z6203,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z6854,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4674,(R Z7787 u108 108),(R u79 Z757 79)⟩,⟨Z1799,(R (R Z5577 u48 48) u90 90),Z1799,Z1799⟩,⟨(R (R Z2778 u22 22) u38 38),Z6410,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3543,(R Z7183 u108 108),Z3543,Z3543⟩⟩,⟨⟨Z1075,(R Z4855 u48 48),Z1075,Z1075⟩,⟨(R u104 Z2004 104),Z5763,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2972,Z6564,Z2972,Z2972⟩,⟨Z3745,(R Z7283 u108 108),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4150 u78 78),Z7569,(R u65 Z221 65)⟩,⟨Z1375,(R Z5192 u78 78),Z1375,Z1375⟩,⟨Z2345,Z6050,Z2345,Z2345⟩,⟨Z3209,Z6764,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z599 76),(R Z4454 u48 48),Z7683,(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5443,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2593,Z6230,Z2593,Z2593⟩,⟨Z3320,Z6906,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4718 u48 48),(R Z7849 u52 52),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5628 u48 48),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u63 Z2815 63),Z6455,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3596,Z7216,Z3596,Z3596⟩⟩,⟨⟨Z1129,(R Z4894 u48 48),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5787,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3024 63),Z6599,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3826,Z7305,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,Z7351,(R u65 Z26 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5072 u78 78) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2135 u73 73),(R Z5865 u48 48),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z3095 u52 52),Z6667,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4216 u84 84),(R Z7602 u52 52),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1412,(R Z5248 u84 84),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6087,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6813 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z693 u10 10),Z4536,(R Z7723 u108 108),(R Z693 u10 10)⟩,⟨Z1655,(R Z5515 u90 90),Z1655,Z1655⟩,⟨Z2685,(R Z6282 u52 52),Z2685,Z2685⟩,⟨Z3452,(R Z6968 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z961,(R Z4779 u84 84),Z961,Z961⟩,⟨(R u102 Z1899 102),(R Z5694 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u104 Z2891 104),(R Z6514 u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3651,Z7239,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3963,(R Z7396 u52 52),(R u1 Z104 1)⟩,⟨Z1289,(R Z5127 u78 78),Z1289,Z1289⟩,⟨Z2197,Z5980,Z2197,Z2197⟩,⟨Z3124,Z6695,Z3124,Z3124⟩⟩,⟨⟨Z364,Z4346,Z7637,Z364⟩,⟨Z1491,(R Z5276 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6184,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),(R Z6834 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4578,Z7758,(R u79 Z744 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5541 u90 90),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2733 113),(R Z6332 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3508,(R Z7027 u108 108),Z3508,Z3508⟩⟩,⟨⟨Z1023,(R Z4824 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5730,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2940 113),Z6546,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3703,Z7259,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z164,Z4038,Z7444,Z164⟩,⟨Z1343,(R Z5156 u78 78),Z1343,Z1343⟩,⟨Z2295,Z6023,Z2295,Z2295⟩,⟨Z3186,Z6721,Z3186,Z3186⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4408 u48 48) u90 90),Z7661,(R u1 Z426 1)⟩,⟨Z1513,(R Z5310 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2548 49),Z6212,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R Z6869 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4688,(R Z7791 u52 52),(R u15 Z766 15)⟩,⟨Z1811,(R Z5584 u90 90),Z1811,Z1811⟩,⟨(R u86 Z2788 86),Z6420,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3563,Z7187,Z3563,Z3563⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z4864 u48 48),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2010 104),Z5767,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2986 u42 42),Z6571,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3763,(R Z7287 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4172 u78 78),(R Z7575 u52 52),(R u65 Z232 65)⟩,⟨Z1382,(R Z5221 u84 84),Z1382,Z1382⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z6058,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨Z3215,Z6769,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z608 76),Z4466,Z7687,(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5469 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),Z6242,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3325,Z6911,Z3325,Z3325⟩⟩,⟨⟨Z878,Z4732,Z878,Z878⟩,⟨(R u104 Z1850 104),(R Z5647 u48 48),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2834 127),(R Z6473 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,(R Z7222 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z1154 u24 24),(R Z4899 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5825,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3037 63),(R Z6610 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3830,Z7322,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3878,(R Z7359 u52 52),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1242,(R Z5101 u78 78),Z1242,Z1242⟩,⟨(R u106 Z2170 106),Z5872,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3101,(R (R Z6678 u52 52) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4238 u48 48) u84 84),Z7622,(R u15 Z309 15)⟩,⟨(R u76 Z1439 76),(R Z5260 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6092 u52 52),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3240 63),Z6819,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4540 u48 48),(R Z7727 u52 52),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5520 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),Z6288,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3458,Z6973,Z3458,Z3458⟩⟩,⟨⟨(R Z965 u84 84),(R Z4783 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1906 102),Z5706,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u88 Z2898 88),(R Z6522 u52 52),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3663,Z7244,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u90 90),Z7422,(R u65 Z118 65)⟩,⟨Z1295,(R Z5135 u78 78),Z1295,Z1295⟩,⟨Z2212,Z5991,Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z6702 u52 52),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4358,Z7641,(R (R Z378 u24 24) u40 40)⟩,⟨Z1495,(R Z5290 u84 84),Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z6191,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6838,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4585,(R Z7762 u108 108),(R u79 Z748 79)⟩,⟨Z1783,(R Z5549 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R Z6340 u52 52),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,Z7173,Z3517,Z3517⟩⟩,⟨⟨(R Z1046 u22 22),Z4838,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z1969 102),(R Z5743 u48 48),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2952 113),(R Z6552 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3729,Z7264,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4130 u78 78),(R Z7458 u52 52),(R u76 Z176 76)⟩,⟨Z1350,(R Z5171 u78 78),Z1350,Z1350⟩,⟨Z2319,Z6028,Z2319,Z2319⟩,⟨Z3195,Z6752,Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4424,(R Z7673 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1528 86),(R Z5419 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2568 113),Z6218,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),(R Z6877 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4696 u48 48),(R Z7811 u108 108),(R u79 Z793 79)⟩,⟨Z1815,Z5598,Z1815,Z1815⟩,⟨(R u102 Z2796 102),Z6435,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3575,Z7193,Z3575,Z3575⟩⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),Z4877,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5778,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u106 Z2994 106),(R Z6583 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3773,Z7292,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4184 u78 78),(R Z7583 u108 108),(R u65 Z239 65)⟩,⟨Z1392,(R (R Z5225 u84 84) u90 90),Z1392,Z1392⟩,⟨(R u106 Z2375 106),Z6064,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3220,Z6777,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R Z7694 u52 52),(R u15 Z621 15)⟩,⟨Z1619,Z5482,Z1619,Z1619⟩,⟨(R u113 Z2623 113),Z6250,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,Z6917,Z3357,Z3357⟩⟩,⟨⟨(R Z887 u22 22),(R Z4757 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z1857 104),Z5653,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2847 127),(R Z6482 u52 52),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,Z7226,Z3619,Z3619⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z5058 u78 78) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2081 104),(R Z5832 u48 48),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3051 127),Z6616,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3845,Z7328,Z3845,Z3845⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,Z7333,(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5063 u78 78) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2104 u42 42),Z5856,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),Z6627,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4194 u84 84),Z7591,(R (R Z270 u22 22) u38 38)⟩,⟨Z1398,(R (R Z5233 u84 84) u90 90),Z1398,Z1398⟩,⟨(R u102 Z2382 102),Z6078,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3225,Z6783,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z659 79),Z4510,Z7703,(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z5504 u48 48),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z6260,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,(R Z6927 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z922,(R Z4766 u78 78),Z922,Z922⟩,⟨Z1885,Z5662,Z1885,Z1885⟩,⟨Z2859,Z6491,Z2859,Z2859⟩,⟨Z3637,Z7232,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R (R Z7389 u52 52) u108 108),(R u1 Z42 1)⟩,⟨Z1259,(R (R Z5107 u78 78) u90 90),Z1259,Z1259⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5956,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3115,(R Z6684 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z341 79),(R Z4314 u90 90),Z7629,(R u79 Z341 79)⟩,⟨Z1470,(R Z5266 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6170,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z6825,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4550,(R Z7736 u108 108),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5530 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6304,Z2700,Z2700⟩,⟨Z3488,Z6981,Z3488,Z3488⟩⟩,⟨⟨Z973,(R Z4814 u90 90),Z973,Z973⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5713 u48 48),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2912,Z6531,Z2912,Z2912⟩,⟨Z3680,Z7249,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,Z7428,(R u65 Z130 65)⟩,⟨Z1306,(R Z5145 u78 78),Z1306,Z1306⟩,⟨(R Z2238 u108 108),Z6008,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6708 u52 52),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4374 u90 90),(R Z7649 u52 52),(R u104 Z392 104)⟩,⟨Z1501,(R Z5302 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2537 113),Z6199,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R Z6851 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4638,(R Z7771 u108 108),(R u79 Z753 79)⟩,⟨Z1791,(R Z5565 u90 90),Z1791,Z1791⟩,⟨Z2764,Z6404,Z2764,Z2764⟩,⟨Z3536,Z7179,Z3536,Z3536⟩⟩,⟨⟨(R u86 Z1057 86),Z4851,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z1999 u40 40),Z5750,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2961,(R Z6560 u52 52),Z2961,Z2961⟩,⟨Z3739,(R Z7278 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4142 u78 78),(R Z7487 u52 52),(R u1 Z200 1)⟩,⟨Z1369,(R (R Z5189 u48 48) u78 78),Z1369,Z1369⟩,⟨Z2342,Z6039,Z2342,Z2342⟩,⟨Z3200,(R Z6761 u52 52),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),Z4448,(R Z7680 u108 108),(R u79 Z557 79)⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R u113 Z2575 113),(R Z6224 u52 52),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3316,Z6902,Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4712 u48 48),(R Z7845 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1827,(R Z5613 u48 48),Z1827,Z1827⟩,⟨(R u63 Z2808 63),Z6450,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,(R Z7199 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z4889,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2064 104),(R Z5784 u48 48),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z3008 106),(R Z6592 u52 52),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3816,Z7299,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,Z7342,(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5069 u48 48) u78 78) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2110 106),Z5860,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3092 u52 52),(R Z6662 u52 52),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4210 u84 84),Z7596,(R u86 Z276 86)⟩,⟨Z1405,(R (R Z5243 u48 48) u84 84),Z1405,Z1405⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6083 u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3229,Z6807,Z3229,Z3229⟩⟩,⟨⟨Z687,Z4530,(R Z7718 u108 108),Z687⟩,⟨(R u88 Z1647 88),(R Z5510 u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2679,(R Z6275 u108 108),Z2679,Z2679⟩,⟨Z3397,Z6959,Z3397,Z3397⟩⟩,⟨⟨Z936,(R Z4774 u84 84),Z936,Z936⟩,⟨(R Z1894 u38 38),Z5681,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6496,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3644,Z7236,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3918 u90 90),Z7393,(R u1 Z90 1)⟩,⟨(R Z1283 u90 90),(R (R Z5114 u78 78) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2191,Z5966,Z2191,Z2191⟩,⟨(R Z3121 u108 108),(R Z6690 u52 52),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z349,Z4326,Z7633,Z349⟩,⟨Z1480,(R (R Z5273 u48 48) u84 84),Z1480,Z1480⟩,⟨(R u49 Z2524 49),Z6175,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),Z6829,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4574 u48 48),(R Z7743 u108 108),(R u15 Z741 15)⟩,⟨(R Z1735 u38 38),(R (R Z5538 u48 48) u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2719 49),Z6316,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3495,(R Z7006 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R (R Z993 u24 24) u52 52),(R Z4821 u90 90),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5726,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2927 49),Z6538,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,Z7255,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z153,(R Z4034 u48 48),Z7433,Z153⟩,⟨(R Z1313 u10 10),(R (R Z5153 u48 48) u78 78),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z6018 u52 52),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3175,Z6715,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z420 1),(R Z4400 u90 90),(R Z7655 u108 108),(R u1 Z420 1)⟩,⟨Z1507,(R (R Z5307 u48 48) u84 84),Z1507,Z1507⟩,⟨Z2541,Z6204,Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z6855,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,Z4676,(R (R Z7788 u52 52) u108 108),Z758⟩,⟨Z1800,(R (R Z5581 u48 48) u90 90),Z1800,Z1800⟩,⟨(R (R Z2779 u22 22) u38 38),Z6411,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3553,Z7184,Z3553,Z3553⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z4856,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 Z2006 104),(R Z5764 u48 48),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2978,Z6566,Z2978,Z2978⟩,⟨Z3746,(R (R Z7284 u52 52) u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4152 u78 78),Z7572,(R u65 Z225 65)⟩,⟨Z1376,(R Z5210 u84 84),Z1376,Z1376⟩,⟨Z2347,Z6054,Z2347,Z2347⟩,⟨Z3210,Z6766,Z3210,Z3210⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4456 u48 48),Z7684,(R u76 (R u74 Z602 74) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5444,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6231,Z2594,Z2594⟩,⟨Z3321,Z6907,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4720 u48 48),(R Z7850 u52 52),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1845 104),(R Z5639 u48 48),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2820 63),Z6456,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3602,Z7217,Z3602,Z3602⟩⟩,⟨⟨Z1141,Z4895,Z1141,Z1141⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5788,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3025 63),Z6600,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3827,Z7306,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,Z7352,(R u65 Z27 65)⟩,⟨Z1235,(R Z5092 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2167 106),(R Z5869 u48 48),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3096 u52 52),Z6668,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z300,(R Z4222 u84 84),Z7604,Z300⟩,⟨(R u76 Z1426 76),(R (R Z5254 u48 48) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6088,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6815 u52 52),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4537 u48 48),(R (R Z7724 u52 52) u108 108),(R Z694 u10 10)⟩,⟨Z1659,(R (R Z5517 u48 48) u90 90),Z1659,Z1659⟩,⟨Z2687,(R Z6284 u52 52),Z2687,Z2687⟩,⟨Z3454,Z6970,Z3454,Z3454⟩⟩,⟨⟨Z962,(R (R Z4780 u48 48) u84 84),Z962,Z962⟩,⟨(R u102 Z1900 102),(R Z5702 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u88 Z2892 88),(R Z6516 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3654,Z7240,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u78 78),Z7397,(R u65 Z115 65)⟩,⟨Z1290,(R Z5128 u78 78),Z1290,Z1290⟩,⟨Z2198,Z5986,Z2198,Z2198⟩,⟨(R u63 Z3127 63),Z6696,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4350,(R Z7638 u108 108),(R Z374 u24 24)⟩,⟨Z1492,(R Z5286 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z6186,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6835,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4579,(R Z7759 u108 108),(R u79 Z745 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5543 u90 90),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2738 113),Z6335,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3510,(R (R Z7028 u52 52) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z1038,(R Z4825 u90 90),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5739 u48 48),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2943 113),Z6547,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3719,(R Z7260 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4042,Z7445,(R Z165 u12 12)⟩,⟨Z1344,(R Z5166 u78 78),Z1344,Z1344⟩,⟨Z2300,Z6024,Z2300,Z2300⟩,⟨Z3188,(R Z6728 u52 52),Z3188,Z3188⟩⟩,⟨⟨Z512,(R Z4410 u90 90),(R Z7662 u108 108),Z512⟩,⟨Z1516,(R Z5311 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z6214 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),(R Z6874 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4690,(R Z7795 u52 52),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1812,(R Z5585 u90 90),Z1812,Z1812⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6428,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3566,Z7190,Z3566,Z3566⟩⟩,⟨⟨(R u86 Z1107 86),Z4865,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 Z2013 104),Z5774,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2989 u42 42),Z6572,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3765,Z7289,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4174 u48 48) u78 78),Z7576,(R u65 Z233 65)⟩,⟨Z1388,(R (R Z5222 u84 84) u90 90),Z1388,Z1388⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),Z6059,(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨Z3216,Z6770,Z3216,Z3216⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4470,Z7688,(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5470,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6244,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,(R Z6912 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z879,(R (R Z4751 u78 78) u84 84),Z879,Z879⟩,⟨(R u104 Z1851 104),(R Z5648 u48 48),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2837 127),(R Z6474 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,Z7223,Z3616,Z3616⟩⟩,⟨⟨(R u88 Z1156 88),(R Z4900 u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2073 104),Z5827,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3045 127),(R Z6611 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3831,Z7324,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3879,Z7360,(R u1 Z36 1)⟩,⟨Z1247,(R (R Z5102 u78 78) u90 90),Z1247,Z1247⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5915,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3106,(R (R Z6679 u52 52) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4239 u48 48) u84 84),(R Z7623 u108 108),(R u15 Z320 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5262 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u104 Z2500 104),Z6094,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3241 63),Z6820,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4542,Z7729,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5521 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u84 84),Z6290,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3460,Z6976,Z3460,Z3460⟩⟩,⟨⟨(R Z966 u84 84),(R Z4799 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,Z5707,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6524 u52 52),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3665,(R Z7245 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,Z7423,(R u65 Z126 65)⟩,⟨Z1297,(R Z5136 u78 78),Z1297,Z1297⟩,⟨Z2214,Z5992,Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R Z6703 u52 52),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4362,Z7642,(R (R Z379 u24 24) u40 40)⟩,⟨Z1496,(R Z5291 u84 84),Z1496,Z1496⟩,⟨(R u113 Z2532 113),Z6192,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6844,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4586,(R Z7763 u52 52),(R u79 Z749 79)⟩,⟨Z1786,(R Z5550 u90 90),Z1786,Z1786⟩,⟨(R u113 Z2745 113),Z6343,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,Z7175,Z3521,Z3521⟩⟩,⟨⟨(R Z1048 u22 22),Z4844,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 Z1975 102),Z5744,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3733,Z7266,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4134 u78 78) u90 90),Z7460,(R u76 Z185 76)⟩,⟨Z1351,(R (R Z5179 u48 48) u78 78),Z1351,Z1351⟩,⟨Z2338,Z6034,Z2338,Z2338⟩,⟨Z3196,Z6753,Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4426,(R Z7675 u52 52),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1530,(R (R Z5427 u48 48) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2569 113),Z6219,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R Z6878 u52 52),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4698,(R Z7812 u52 52),(R u79 Z794 79)⟩,⟨Z1817,(R Z5604 u48 48),Z1817,Z1817⟩,⟨(R u86 Z2797 86),(R Z6438 u52 52),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3577,Z7194,Z3577,Z3577⟩⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z4878,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5779 u48 48),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u106 Z2997 106),(R Z6584 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3774,Z7294,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z244,(R Z4185 u78 78),Z7584,Z244⟩,⟨Z1393,(R (R Z5227 u84 84) u90 90),Z1393,Z1393⟩,⟨(R u102 Z2376 102),Z6067,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3221,Z6778,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z622 15),(R Z4498 u48 48),Z7696,(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),(R Z5484 u48 48),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),Z6252,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,Z6919,Z3359,Z3359⟩⟩,⟨⟨Z888,(R Z4760 u78 78),Z888,Z888⟩,⟨Z1860,Z5658,Z1860,Z1860⟩,⟨(R u127 Z2849 127),(R Z6484 u52 52),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,Z7227,Z3620,Z3620⟩⟩,⟨⟨(R u88 Z1162 88),(R (R (R Z5059 u78 78) u84 84) u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R Z5833 u48 48),Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R Z6618 u52 52),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3847,(R Z7329 u52 52),Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35057 ok35057)
