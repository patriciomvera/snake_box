import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s35345 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506479) (lf 765688905285812236) (lf 90117)) (node (lf 6509830173) (lf 131955758227542) (lf 1062968271932588092) (lf 6509830173)) (node (lf 58829174317131) (lf 8264961099116549947444) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960523) (lf 1004418175557320724) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 3391835) (lf 81370840088596) (lf 13624270987)) (node (lf 1581201) (lf 8265060158517142978576) (lf 1581201) (lf 1581201)) (node (lf 15101190345) (lf 1117024661198012470) (lf 15101190345) (lf 15101190345)) (node (lf 16846315699) (lf 111063492804664) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 878285499884830736) (lf 103361072824358) (lf 12013723795)) (node (lf 11511308769138242404404) (lf 8043645190834743672856) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 135804116066455) (lf 9150512912042392404040) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255266907) (lf 1098989367538212938) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107127827) (lf 918841538447507508) (lf 8707746006181656166450) (lf 6107127827)) (node (lf 1564855) (lf 7527172387765978988572) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 107758515421192) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 846770192460890120) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597587) (lf 3440955) (lf 801717703244398604) (lf 1597587)) (node (lf 8265006124671490523280) (lf 7084234350616960499728) (lf 118760409989188) (lf 8265006124671490523280)) (node (lf 8043708269824413548682) (lf 9150449850652492824628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501029) (lf 122608163455014) (lf 8389501029) (lf 8389501029))) (node (node (lf 112710479093899) (lf 3309923) (lf 9002812830075578630164) (lf 112710479093899)) (node (lf 133603213631667) (lf 6420169582758764707864) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069697327304) (lf 1080976073237823546) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16980549875) (lf 1004410481660166204) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 801734195918815274) (lf 99516071190675)) (node (lf 7010609527555859234970) (lf 9298077831044803428376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272217) (lf 1080981572004003916) (lf 15101272217) (lf 15101272217)) (node (lf 68727329366077) (lf 14967046248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85835946946058649289785356) (lf 981891933365026870) (lf 891816085010481208) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 1080981568782778396) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 134153237331976) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 103358120001544) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1098955282677432332) (lf 1006706695)) (node (lf 7181033515) (lf 7084333429808762830864) (lf 9003074068540780544074) (lf 7181033515)) (node (lf 13758980237) (lf 9298167918430513791028) (lf 13758980237) (lf 13758980237)) (node (lf 7449960495) (lf 1004406082405629994) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956875) (lf 3252619) (lf 882786897804951572) (lf 9731956875)) (node (lf 11363716799950966136852) (lf 8264925054926368129048) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1777875) (lf 9298059838636526469184) (lf 1777875) (lf 1777875)) (node (lf 7986896983) (lf 909834883244310596) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838659603) (lf 878300893853155356) (lf 972880885014036522) (lf 5838659603)) (node (lf 4362575925) (lf 8264925057125391384604) (lf 4362575925) (lf 4362575925)) (node (lf 14698569931) (lf 9298276019115222040654) (lf 14698569931) (lf 14698569931)) (node (lf 16980484285) (lf 666609712007053320) (lf 16980484285) (lf 16980484285))) (node (node (lf 12684861589) (lf 927848738507571264) (lf 1098987168514752568) (lf 12684861589)) (node (lf 47834058006599) (lf 1080963977804431406) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 909804096918732812) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 1098981670956531720) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9739988966106397196292) (lf 3408207) (lf 972888579582279692) (lf 9739988966106397196292)) (node (lf 1351139265865924620) (lf 1080966174814453776) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 43435743043599) (lf 9298023804341949300790) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952557) (lf 882810542271004722) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 3359103) (lf 882798990016725030) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 7600878297068635340824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2007237) (lf 1080983770221985856) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259515448) (lf 945864779774967878) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759285257) (lf 878304193596047406) (lf 1062942977796407338) (lf 31337759285257)) (node (lf 106115557138589) (lf 9150404801462079504412) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843357) (lf 105012755791880) (lf 1843357) (lf 1843357)) (node (lf 2056431) (lf 81367618715656) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 963882483530252364) (lf 7748515319844572790844) (lf 1564833)) (node (lf 8486430125394151096454) (lf 8265060175009817395246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 122605478920212) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 134154915053576) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3309875) (lf 891789696731234316) (lf 155659)) (node (lf 4362346513) (lf 131956026663002) (lf 9003074060844199149628) (lf 4362346513)) (node (lf 58829979607051) (lf 7379535397975390371892) (lf 58829979607051) (lf 58829979607051)) (node (lf 15906726091) (lf 105013293416468) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 765693304271880212) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 8265069165716397735952) (lf 131954281660560) (lf 131954281660560)) (node (lf 15101190289) (lf 7527136375461634375738) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867123) (lf 14497079352) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 118760409694246) (lf 14161436819)) (node (lf 33539064487979) (lf 9298023787849274884120) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798001593970114710) (lf 9150566955237920948296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 122610043732050) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 1008913530995081268) (lf 972888582132416562) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 9298059818845317169180) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 193520556818464) (lf 122609103093768) (lf 193520556818464) (lf 193520556818464)) (node (lf 17249018049) (lf 93465468026888) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 972875385442549772) (lf 1409359877)) (node (lf 1482885) (lf 1080947483116503056) (lf 1098986069003403332) (lf 1482885)) (node (lf 1679437) (lf 9150485879449511854132) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 122609103093798) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7526974222789667537028) (lf 3260777) (lf 81370840236052) (lf 7526974222789667537028)) (node (lf 1089973376486105234) (lf 7084252369413516525592) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1080987069697294480) (lf 1080987068354265146) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104933028021) (lf 1004413780195098684) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339658901) (lf 878304192119652376) (lf 972875387455815722) (lf 99516339658901)) (node (lf 9224227823600260169882) (lf 9298086838244058185752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930377) (lf 1080987069562224716) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020088513050675347516) (lf 134154915668084) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020865789331144716) (lf 1135014320695902262) (lf 1062952873400696888) (lf 10478020865789331144716)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 666609717040283660) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 115454224302088) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 972880883000770572) (lf 4764852231)) (node (lf 102266259726474) (lf 7527082309176361648144) (lf 129756868477032) (lf 102266259726474)) (node (lf 130305886871693) (lf 7084387493895012302902) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194347) (lf 945860936517435434) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 3449251) (lf 891794097059708948) (lf 13892706443)) (node (lf 12148170901) (lf 6715425574329711493144) (lf 12148170901) (lf 12148170901)) (node (lf 1728709) (lf 8265060184905422045248) (lf 1728709) (lf 1728709)) (node (lf 16712130775) (lf 118760409915460) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282175639) (lf 900827138327379996) (lf 7748515309948968140842) (lf 12282175639)) (node (lf 8389140541) (lf 7084360458003596869660) (lf 8389140541) (lf 8389140541)) (node (lf 14698504347) (lf 1135039061855010902) (lf 14698504347) (lf 14698504347)) (node (lf 1056879) (lf 76969572139016) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 131954280759331) (lf 1062960569982206008) (lf 270359)) (node (lf 56630687948871) (lf 1080966176827719726) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 118756651819020) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 1062957271447273480) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3539279) (lf 9002956940865608237068) (lf 1138699)) (node (lf 61026049810471) (lf 7527136352371890192400) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339945998) (lf 9150485880549023481910) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913395) (lf 122607492726834) (lf 7986913395) (lf 7986913395))) (node (node (lf 1319057) (lf 3506559) (lf 846774590507466790) (lf 1319057)) (node (lf 135252682399894) (lf 9297978751853001097240) (lf 135252682399894) (lf 135252682399894)) (node (lf 1098997070428668052) (lf 9298167925027583557696) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 136905775554777) (lf 122608834904134) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119307280507029) (lf 963877534318641198) (lf 882803388063350834) (lf 119307280507029)) (node (lf 864795044787683484) (lf 8264979100320919928860) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 2072781) (lf 122605478772744) (lf 2072781) (lf 2072781)) (node (lf 2023647) (lf 909808493555515400) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 1117004865827602467) (lf 9002893916859104002108) (lf 1564827)) (node (lf 57729259987013) (lf 9298086850338686091310) (lf 57729259987013) (lf 57729259987013)) (node (lf 135255904018630) (lf 105013293023252) (lf 135255904018630) (lf 135255904018630)) (node (lf 3211559) (lf 666609713215078412) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1062926485121449996) (lf 1138821)) (node (lf 10805813393) (lf 1117015865977405536) (lf 8707755023276515573828) (lf 10805813393)) (node (lf 99740291233316286277107722) (lf 9297996781644673400884) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 1098983322371915796) (lf 16846250187) (lf 16846250187))) (node (node (lf 5167489035) (lf 3440993) (lf 972870987932844052) (lf 5167489035)) (node (lf 92487031319406406334308386) (lf 8265123208911926280208) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13758963857) (lf 9298023806540972556346) (lf 13758963857) (lf 13758963857)) (node (lf 112434676557187077582389300) (lf 12818645048) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15944596496389) (lf 918841536031588368) (lf 118760812396582) (lf 15944596496389)) (node (lf 94905178124558541550600218) (lf 8265042148516679974936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 1117024662405972040) (lf 14564384921) (lf 14564384921)) (node (lf 16846250203) (lf 1062964973599031378) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 1135014320561684532) (lf 945853785262669874) (lf 12550627475)) (node (lf 12953559201) (lf 8265060165114212745244) (lf 12953559201) (lf 12953559201)) (node (lf 1843417) (lf 14496292872) (lf 1843417) (lf 1843417)) (node (lf 9482761497348356702400) (lf 846774590507466760) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 846753699786588172) (lf 4630683653)) (node (lf 56628540137479) (lf 6715317483540607893520) (lf 1062968272603676742) (lf 56628540137479)) (node (lf 59928551661581) (lf 9150503893848021368884) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 12818645030) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918820095555379332) (lf 3211631) (lf 7453331363877431509012) (lf 918820095555379332)) (node (lf 64325255864371) (lf 1080949682676662296) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033618214931) (lf 1135039059975962682) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 118759873044540) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 927848735823216664) (lf 909820588183715882) (lf 10537312389)) (node (lf 35738222026781) (lf 1080987066072563736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794139) (lf 1135039061183922252) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 129749620686943) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361549) (lf 927848738104918074) (lf 945863679390810168) (lf 10537361549)) (node (lf 11953832472922519257092) (lf 7084360467899201519662) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 765688908842614796) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 134148203675656) (lf 3326217) (lf 3326217)))) (node (node (node (lf 108861718642823) (lf 3162443) (lf 7305793435686459179020) (lf 108861718642823)) (node (lf 1053944579064422538) (lf 7084369458605781860368) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1941709) (lf 9150422830154240180278) (lf 1941709) (lf 1941709)) (node (lf 16040943791) (lf 105014769811498) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 118757188763668) (lf 7600842263877932630150)) (node (lf 16443220149) (lf 7527082313574408159256) (lf 16443220149) (lf 16443220149)) (node (lf 14161584277) (lf 8265069192104676802624) (lf 14161584277) (lf 14161584277)) (node (lf 16577781943) (lf 122608700686404) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 9002893906963499352106) (lf 12282159239)) (node (lf 68723570810909) (lf 1080962877084827676) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101288605) (lf 1117024663613931610) (lf 15101288605) (lf 15101288605)) (node (lf 974959) (lf 909804095508938760) (lf 974959) (lf 974959))) (node (node (lf 516123) (lf 1135014321366990912) (lf 14496366648) (lf 516123)) (node (lf 98531217785703672605851654) (lf 8265006131814288850990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 76972794044428) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1062958370958917640) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885804043) (lf 3277139) (lf 1062926485121990668) (lf 2885804043)) (node (lf 11745452175) (lf 8265006115321614434320) (lf 11745452175) (lf 11745452175)) (node (lf 13893197967) (lf 9150503894947532996662) (lf 13893197967) (lf 13893197967)) (node (lf 8255332403) (lf 105015977410616) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 107212852977692) (lf 107756703383590) (lf 3422724115)) (node (lf 35737953558553) (lf 8264979098121896673304) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248672326) (lf 7600977402648716738632) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153058410315284696) (lf 945866978798223434) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 972865490711134356) (lf 1116999921649516590) (lf 1098976173398360114) (lf 972865490711134356)) (node (lf 1135012671898681500) (lf 7379562406379015110684) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1135030266031079580) (lf 122606955347976) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 2105473) (lf 93461307244552) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 963883583041880142) (lf 9002902924058358759484) (lf 1826967)) (node (lf 1477237857281687620) (lf 9150593962542034059310) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1621353597059760200) (lf 882810540257738772) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375405) (lf 7231790286609372577804) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 7231889365801174908940) (lf 1204359)) (node (lf 15100813465) (lf 1135043458626453624) (lf 8707773037675025088580) (lf 15100813465)) (node (lf 129207314800843) (lf 7896071253637961613364) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 122607492284454) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932933) (lf 3539297) (lf 7231925398996240449556) (lf 42333143932933)) (node (lf 100617462112403) (lf 9298167898639304491024) (lf 100617462112403) (lf 100617462112403)) (node (lf 16175079625) (lf 9150485882748046737466) (lf 16175079625) (lf 16175079625)) (node (lf 13724936103172250566708) (lf 134153237332024) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931263069331474) (lf 1008913528579162128) (lf 134154915053606) (lf 10182836931263069331474)) (node (lf 103916399583387) (lf 7600977376260437671960) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441666201) (lf 8043708269816829296716) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072701) (lf 1098993765584724050) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 900827140072210486) (lf 1062947375842918450) (lf 8043618171440365453450)) (node (lf 565315) (lf 8043708243428550230044) (lf 565315) (lf 565315)) (node (lf 17248821465) (lf 14966128648) (lf 17248821465) (lf 17248821465)) (node (lf 3219847) (lf 118759201587208) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220741) (lf 3178821) (lf 945832893065134092) (lf 1220741)) (node (lf 10847144912192639614982) (lf 8264843985735028801552) (lf 118760812642378) (lf 10847144912192639614982)) (node (lf 1495254455082844172) (lf 1080983769416679476) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1135037413930598604) (lf 134153237332006) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5301739535) (lf 3195253) (lf 9002857866071852417044) (lf 5301739535)) (node (lf 33538930286613) (lf 6862972505321892069400) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512453668770955282) (lf 8043681241621995257920) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147507) (lf 1099000917242314812) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 131954482806808) (lf 1062942977796014122) (lf 1237015)) (node (lf 68723570860085) (lf 1135039057694261272) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696389844703002698) (lf 9150593980134220103758) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249050861) (lf 134155384815720) (lf 17249050861) (lf 17249050861))) (node (node (lf 103914654638221) (lf 1116999922454822970) (lf 1098986069003108408) (lf 103914654638221)) (node (lf 13758963909) (lf 6863008546213539004462) (lf 13758963909) (lf 13758963909)) (node (lf 1990851) (lf 860290892316508172) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 945859281344233480) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271621) (lf 3293515) (lf 882782499758440460) (lf 13745036271621)) (node (lf 7315365901) (lf 1080963975791165456) (lf 7315365901) (lf 7315365901)) (node (lf 130305886822541) (lf 7896071254737473241142) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855513644349823500462) (lf 1098971775352168490) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 3441021) (lf 1098959680724336660) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 6863008534118911098904) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777813) (lf 8265105220901695832128) (lf 1777813) (lf 1777813)) (node (lf 66528440393833) (lf 1098986074036666436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13745439023113) (lf 1134992876326117404) (lf 972888581595545642) (lf 13745439023113)) (node (lf 139101174472891) (lf 7379517370382741323804) (lf 139101174472891) (lf 139101174472891)) (node (lf 14698520733) (lf 1135043461646352504) (lf 14698520733) (lf 14698520733)) (node (lf 2105583) (lf 1062926485121237000) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 131954818703432) (lf 134148204068920) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 7527172397661583638574) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449944167) (lf 1062926485121916940) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 1098989367538040840) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10403029131) (lf 3424599) (lf 81367618863124) (lf 10403029131)) (node (lf 1433745) (lf 7527172381168909221904) (lf 1433745) (lf 1433745)) (node (lf 13893214409) (lf 1080981570527608886) (lf 13893214409) (lf 13893214409)) (node (lf 16443662515) (lf 107758515421240) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 117660831105059) (lf 882808885621522470) (lf 5570453523)) (node (lf 66524816023605) (lf 7379562404179991855128) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748167) (lf 9150503904843137646664) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 111057654505546) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 864790088797028387) (lf 9002857882564526833714) (lf 1269787)) (node (lf 516151) (lf 8265006121918684200988) (lf 516151) (lf 516151)) (node (lf 778327) (lf 14965735432) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 129749620146184) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 1117005970372755534) (lf 9002920938456868274236) (lf 1318945)) (node (lf 14564270277) (lf 9298276001523035996206) (lf 14564270277) (lf 14564270277)) (node (lf 1925227) (lf 909808494965243924) (lf 1925227) (lf 1925227)) (node (lf 3506477) (lf 972858892767887372) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 76969572352012) (lf 155653)) (node (lf 2214797329) (lf 1117010368419266646) (lf 1098997068951617596) (lf 2214797329)) (node (lf 58829979623499) (lf 1080963978207084596) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181262891) (lf 118760074805268) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3440987) (lf 1062930883167961108) (lf 11476885643)) (node (lf 1974465) (lf 1080976070419251216) (lf 1974465) (lf 1974465)) (node (lf 16174932169) (lf 1135039059707527222) (lf 16174932169) (lf 16174932169)) (node (lf 16309182643) (lf 122609103093816) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 878287698908119056) (lf 1062952873400696870) (lf 14161207443)) (node (lf 11511308765289750364184) (lf 8265006119719660945432) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9076798002144061571270) (lf 8265105225299742343240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 1099000918181838922) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644171) (lf 927848737702264884) (lf 9002893911361545863218) (lf 3959644171)) (node (lf 1564847) (lf 8265042150715703230492) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 122608700391432) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 882798990016725000) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 873778601320824964) (lf 3473723) (lf 6936777489418304241676) (lf 873778601320824964)) (node (lf 319523) (lf 7379382255796850196496) (lf 1062968272469459012) (lf 319523)) (node (lf 8634004080183119200394) (lf 9298023803242437673012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693645) (lf 107758515421222) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479126669) (lf 3342691) (lf 846758097833099284) (lf 112710479126669)) (node (lf 837769598330101906) (lf 6641530511643681980440) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1008919579920498832) (lf 9150503897146556252218) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 139104664576181) (lf 891816086688284732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268876947) (lf 878297595049787416) (lf 6936777505910978658346) (lf 10268876947)) (node (lf 9224227824150620029098) (lf 8265069170114444247064) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 9150548943038434689100) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227619436) (lf 129756869156972) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10477894764999764770828) (lf 1008913531129298998) (lf 909830483788398648) (lf 10477894764999764770828)) (node (lf 1630403) (lf 8265123215508996046876) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 134148203995144) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 107756703383560) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 7231970430594467725324) (lf 2617319431)) (node (lf 102816082649227) (lf 1080959577744588816) (lf 118761349513298) (lf 102816082649227)) (node (lf 112713566560397) (lf 1117024661063794740) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 882810541734133802) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956871) (lf 3375481) (lf 8707745989688981749780) (lf 9731956871)) (node (lf 12685058227) (lf 1080959578281459736) (lf 12685058227) (lf 12685058227)) (node (lf 14564352197) (lf 7600977398250670227520) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 1004413780731969604) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 878301993364799516) (lf 846770195413827626) (lf 5838921751)) (node (lf 35738221977629) (lf 1080959578549895196) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846119123) (lf 8265123247394833252438) (lf 16846119123) (lf 16846119123)) (node (lf 9445872513900345131196) (lf 76968364179464) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684861581) (lf 963877535526600768) (lf 945866977925742648) (lf 12684861581)) (node (lf 56630151028807) (lf 9150404811357684154414) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258181) (lf 945860934504169484) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 909834881834975240) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205138888510980100) (lf 3440975) (lf 909804097522712588) (lf 9740205138888510980100)) (node (lf 164933992415244) (lf 9150422809263519252496) (lf 164933992415244) (lf 164933992415244)) (node (lf 61028197556239) (lf 7527172402059630149686) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974509) (lf 1004410480989077554) (lf 1974509) (lf 1974509))) (node (node (lf 1187983) (lf 3383707) (lf 891806189405683750) (lf 1187983)) (node (lf 104465887019158) (lf 8264961083723387158552) (lf 104465887019158) (lf 104465887019158)) (node (lf 1613973) (lf 9150566950839874437184) (lf 1613973) (lf 1613973)) (node (lf 13872496543863466164280) (lf 118760544919622) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31338296188937) (lf 878307492130979886) (lf 1098971775352242218) (lf 31338296188937)) (node (lf 139101174472885) (lf 7084387479601361141788) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980385997) (lf 76972189384712) (lf 16980385997) (lf 16980385997)) (node (lf 2056415) (lf 846758097832804360) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 981896882039767116) (lf 972885284268572732) (lf 1826977)) (node (lf 8486466154191170060422) (lf 1080976072432517166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 860280997248581652) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 129749620686856) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3326259) (lf 945832893064986636) (lf 286739)) (node (lf 6509830161) (lf 1117012567442522202) (lf 7453376426261984362564) (lf 6509830161)) (node (lf 99740291233317385855918146) (lf 8264979113515059462196) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726059) (lf 122605479460884) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3318163) (lf 6936741465019331723284) (lf 1155085)) (node (lf 1466419) (lf 9298086833846011674640) (lf 1466419) (lf 1466419)) (node (lf 16174932113) (lf 8265006138411358617658) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867109) (lf 14496292920) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7748434236364146507923) (lf 878304191582781456) (lf 107759119400998) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 7527172385566955733016) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101272279) (lf 1080987069293789256) (lf 15101272279) (lf 15101272279)) (node (lf 16980598971) (lf 115461539561554) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 131953475354659) (lf 909824988243640370) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 7600977378459460927516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1585337444088922144) (lf 115455096930312) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17248952545) (lf 1062942977795899400) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 801717706465624076) (lf 4630585349)) (node (lf 1876149) (lf 9150269686876188377104) (lf 9003074065242245660740) (lf 1876149)) (node (lf 59928551710789) (lf 9298059832039456702516) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 122609640030246) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918813498284261508) (lf 3309929) (lf 1062930883168108564) (lf 918813498284261508)) (node (lf 1089973376620322962) (lf 7379400274593406222360) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1080987069563076752) (lf 9150593969139103825978) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16712114405) (lf 945860937725395004) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537345173) (lf 878307490654584856) (lf 9002812842170206535722) (lf 10537345173)) (node (lf 1548349) (lf 8265105198911463276568) (lf 1548349) (lf 1548349)) (node (lf 136904298930329) (lf 9150593979034708475980) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020102025498824900668) (lf 134154915053663) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10478020867438799912972) (lf 878307492936286266) (lf 1098981670956531768) (lf 10478020867438799912972)) (node (lf 55530505183301) (lf 1117024659453181980) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990885) (lf 1004384090159480844) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 14495973384) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 846753702739410956) (lf 4765048839)) (node (lf 128655344124075) (lf 8264952072126085890064) (lf 134154915053672) (lf 128655344124075)) (node (lf 1679557) (lf 7379535399074901999670) (lf 1679557) (lf 1679557)) (node (lf 16175194343) (lf 118760074985514) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 3506553) (lf 909808495569223700) (lf 11745222791)) (node (lf 16443154611) (lf 6862999526919656341528) (lf 16443154611) (lf 16443154611)) (node (lf 2007251) (lf 1080976073640476736) (lf 2007251) (lf 2007251)) (node (lf 16712130743) (lf 122610043617348) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429659287) (lf 918841536836894748) (lf 972885283060613162) (lf 14429659287)) (node (lf 68723839311901) (lf 7379508363183486566428) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956382669815962) (lf 1080987070501748826) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 846753699786227720) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 131954280783936) (lf 118761349333048) (lf 270351)) (node (lf 47834057990151) (lf 7379562416274619760686) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 122610043158540) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 1098986069003108360) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006739467) (lf 3162451) (lf 118756651892748) (lf 1006739467)) (node (lf 61026049777679) (lf 7600923328666862616592) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339913230) (lf 9298059833138968330294) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 1062954527366152242) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 3539327) (lf 882803388063301670) (lf 1204243)) (node (lf 35737953558581) (lf 7084387477402337886232) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1117024661869101120) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 1062958370959122502) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 119307817394325) (lf 981891932828155950) (lf 118759201636402) (lf 119307817394325)) (node (lf 1135012671898730676) (lf 1080966175619760156) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1679517) (lf 12818104328) (lf 1679517) (lf 1679517)) (node (lf 2023615) (lf 81370839941128) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 1117004870861127756) (lf 7453376421863937851452) (lf 1826971)) (node (lf 40136939708425) (lf 1080981569990737966) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 122605479067668) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260711) (lf 6567707499954620760076) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1098955282677284876) (lf 1204357)) (node (lf 12953329821) (lf 1135030264486920288) (lf 9002902928456405270596) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 7379562419573154644020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 1099000914557960212) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 3473761) (lf 765693307493105684) (lf 1946296333)) (node (lf 92487031301390908245950482) (lf 9298140877041540218896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16175079629) (lf 7527172404258653405242) (lf 16175079629) (lf 16175079629)) (node (lf 13724936103172250681396) (lf 14966128696) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29139004497941) (lf 927848735286345744) (lf 1062964968028782630) (lf 29139004497941)) (node (lf 103916399648939) (lf 1080973871932833816) (lf 103916399648939) (lf 103916399648939)) (node (lf 136904298930391) (lf 1135039060915486792) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250171) (lf 1062964968028889170) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 837769590745808950) (lf 118759202029618) (lf 12550627467)) (node (lf 17248559293) (lf 1080976071224557596) (lf 17248559293) (lf 17248559293)) (node (lf 15101272225) (lf 14967046152) (lf 15101272225) (lf 15101272225)) (node (lf 3162371) (lf 882803388063301640) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 882782497342423052) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 7084252365015470014480) (lf 1062958370959196230) (lf 10846928735012479320070)) (node (lf 1495254455082893380) (lf 9298077846437966217268) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1135039063399416036) (lf 14966128678) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3285391) (lf 972880883537641492) (lf 1171471)) (node (lf 33538661834773) (lf 9150287705672744402968) (lf 33538661834773) (lf 33538661834773)) (node (lf 12470512453668972421186) (lf 9298276008120105762874) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549813) (lf 122610043551804) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147990677) (lf 963877532842246168) (lf 945849385739550762) (lf 12147990677)) (node (lf 68723839311931) (lf 9150593950447406153752) (lf 68723839311931) (lf 68723839311931)) (node (lf 67626072694859) (lf 9298276018015710412876) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599021) (lf 129757338239080) (lf 16980599021) (lf 16980599021))) (node (node (lf 12684861595) (lf 981891933633462330) (lf 118760409694264) (lf 12684861595)) (node (lf 97926681079912863791333380) (lf 7600869301964008489006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 105012756152332) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 882808885621522440) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3195211) (lf 7453367388276404027404) (lf 13745036271623)) (node (lf 4093992973) (lf 7379517363785671557136) (lf 4093992973) (lf 4093992973)) (node (lf 1679501) (lf 7379562420672666271798) (lf 1679501) (lf 1679501)) (node (lf 16040911055) (lf 122606955855914) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3375485) (lf 1062968269248233492) (lf 1187857)) (node (lf 16443154581) (lf 8264952076524132401176) (lf 16443154581) (lf 16443154581)) (node (lf 16443400341) (lf 1080977173152120896) (lf 16443400341) (lf 16443400341)) (node (lf 16577650871) (lf 1062957277017636932) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 1008913529384468508) (lf 891806191687614506) (lf 14429905047)) (node (lf 8389107741) (lf 9150395794262824747036) (lf 8389107741) (lf 8389107741)) (node (lf 1794253) (lf 9298276025712291807322) (lf 1794253) (lf 1794253)) (node (lf 115457138689183988937637950) (lf 945832893064773640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 918844288233209928) (lf 129756868476984) (lf 188431)) (node (lf 98531217821732469624815622) (lf 1080969475362652206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 122604942589964) (lf 2007269) (lf 2007269)) (node (lf 3440925) (lf 1098987168514752520) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033287691) (lf 3293523) (lf 1098955282677825548) (lf 5033287691)) (node (lf 16040452267) (lf 1080969473349386256) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 9298077847537477845046) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 122608163455032) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 107214463729699) (lf 14495973414) (lf 5570207763)) (node (lf 66524816023607) (lf 1080966175351324696) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104422856248672278) (lf 8043699260418551283784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905708437720) (lf 1004418179181199434) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 118757524684948) (lf 1135014320159031342) (lf 7231970451485188653106) (lf 118757524684948)) (node (lf 1564735) (lf 7527136358968959959068) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 105015306240008) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 3758407688) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 981897981551394894) (lf 972888582803505212) (lf 1564815)) (node (lf 13490512069) (lf 9298167915131978907694) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757368004680) (lf 882786897200971796) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391789) (lf 7305577262904345001996) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3326265) (lf 972870987395973132) (lf 1597575)) (node (lf 12953329809) (lf 5756068777307456864272) (lf 9002920942854914785348) (lf 12953329809)) (node (lf 120410416439435) (lf 8043645206227906461748) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792478797) (lf 12818251814) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5167620109) (lf 3162467) (lf 972875385979420692) (lf 5167620109)) (node (lf 133602945179827) (lf 1117024658647875600) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101141137) (lf 9298059835337991585850) (lf 15101141137) (lf 15101141137)) (node (lf 139104933028083) (lf 134155384815672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836929063844724740) (lf 131954482741264) (lf 129749620686886) (lf 10182836929063844724740)) (node (lf 138001394393259) (lf 8265060162915189489688) (lf 138001394393259) (lf 138001394393259)) (node (lf 136903762043033) (lf 8265069198701746569292) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732084845) (lf 1099000918718709842) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 918841538581725238) (lf 1098976173398753330) (lf 1286173)) (node (lf 581699) (lf 8265069172313467502620) (lf 581699) (lf 581699)) (node (lf 843877) (lf 129755190755336) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 97863514603528) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 118756651499532) (lf 13221666949)) (node (lf 1400875) (lf 1080949682139791376) (lf 1062968272872112202) (lf 1400875)) (node (lf 13758980293) (lf 9150566944242804670516) (lf 13758980293) (lf 13758980293)) (node (lf 1135039063399366860) (lf 134155384815654) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5301723147) (lf 3277173) (lf 7305793440084505690132) (lf 5301723147)) (node (lf 64325524332597) (lf 7084333434206809341976) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698602707) (lf 8265042170506912530496) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 891820484734795844) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910035) (lf 1116999920173121560) (lf 1098971775351849002) (lf 1677910035)) (node (lf 4094124061) (lf 9298275989428408090648) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287405265141786) (lf 9298167932724164952142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249050813) (lf 1099008064269221996) (lf 17249050813) (lf 17249050813))) (node (node (lf 10805813389) (lf 1135014320964337722) (lf 118760543928376) (lf 10805813389)) (node (lf 13490495621) (lf 7084369475098456277038) (lf 13490495621) (lf 13490495621)) (node (lf 1089999768121016514) (lf 882810539720867852) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3457297) (lf 118759872757768) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133315338245) (lf 3391821) (lf 8707745985290935238668) (lf 40133315338245)) (node (lf 164930771042316) (lf 9150404794865009737744) (lf 164930771042316) (lf 164930771042316)) (node (lf 15906480269) (lf 8265006136212335362102) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 105015306289202) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224988445433233416) (lf 3473789) (lf 9003074038853966594068) (lf 1224988445433233416)) (node (lf 31339772698647) (lf 7084369463003828371480) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443449541) (lf 1080981571198697536) (lf 16443449541) (lf 16443449541)) (node (lf 66528306077753) (lf 1098986069003329604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759301653) (lf 1135014318951071772) (lf 9002920928561263624234) (lf 31337759301653)) (node (lf 103916399665309) (lf 7527091322972686172188) (lf 103916399665309) (lf 103916399665309)) (node (lf 16980336797) (lf 14965792824) (lf 16980336797) (lf 16980336797)) (node (lf 2105567) (lf 1098955282677071880) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 1117002671837872200) (lf 1099008059235991608) (lf 1319067)) (node (lf 127008023060679) (lf 8265042160611307880494) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 1098983321835044876) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 1062964968028782600) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11476770955) (lf 3490135) (lf 846758097832951828) (lf 11476770955)) (node (lf 1974447) (lf 8265042144118633463824) (lf 1974447) (lf 1974447)) (node (lf 15101190349) (lf 1080987068085829686) (lf 15101190349) (lf 15101190349)) (node (lf 16577880275) (lf 122608700391480) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 119859854393379) (lf 891816085010481190) (lf 10134659219)) (node (lf 66524279119897) (lf 7527136356769936703512) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804250415303) (lf 9298077857433082495048) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 122609103339594) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 864790088998453300) (lf 7305793456577180106802) (lf 3959660571)) (node (lf 516143) (lf 1080969474154692636) (lf 516143) (lf 516143)) (node (lf 778319) (lf 105015977410568) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 134148203528200) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830105) (lf 1135020368882270286) (lf 945859282820808764) (lf 2214830105)) (node (lf 118760746303684) (lf 7084369478396991160372) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449976939) (lf 1004413777510744084) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 666609717644263436) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3162419) (lf 846753699786440716) (lf 286725)) (node (lf 4362346521) (lf 1135024766928781398) (lf 1062952873401057340) (lf 4362346521)) (node (lf 50032947060747) (lf 9150404814656219037748) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040960235) (lf 118757188689940) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3473755) (lf 1098959680723795988) (lf 13624369291)) (node (lf 1974417) (lf 9150503874056812068880) (lf 1974417) (lf 1974417)) (node (lf 13893181585) (lf 9298276005921082507318) (lf 13893181585) (lf 13893181585)) (node (lf 9224480056519836713138) (lf 115461539381304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 878297594512916496) (lf 1098981670956531750) (lf 12013756563)) (node (lf 11511308769138242387992) (lf 1080969473886257176) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 8191327264458147414166) (lf 8265123239698251857992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 118761350226002) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107127819) (lf 963877534721294388) (lf 972886383109128242) (lf 6107127819)) (node (lf 1581121) (lf 1080973872201269276) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 108858027065352) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 891806189405683720) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1089541) (lf 3506491) (lf 7231925394598193938444) (lf 1089541)) (node (lf 352291) (lf 7526956208386795044880) (lf 1098997069488488516) (lf 352291)) (node (lf 8634058123378647646346) (lf 7527172400960118521908) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389501005) (lf 122608700391462) (lf 8389501005) (lf 8389501005))) (node (node (lf 112710479093893) (lf 3178857) (lf 882786895388934164) (lf 112710479093893)) (node (lf 1089973376620331187) (lf 6715317487938654404632) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1080977173958426768) (lf 9298077849736501100602) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 139104933028069) (lf 1004411581171810364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 878300893584719896) (lf 7231925411090868355114) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 1080977170467766296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 8265123241897275113548) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227619388) (lf 129756868477023) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10478020867438799962132) (lf 131954483052598) (lf 118759872757816) (lf 10478020867438799962132)) (node (lf 1663171) (lf 1080987066340999196) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 134155384815624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 108856349229064) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 7305757406889440149516) (lf 4764803079)) (node (lf 129205167055019) (lf 6715425569931664982032) (lf 1098997070428012626) (lf 129205167055019)) (node (lf 15906480331) (lf 1135039059573309492) (lf 15906480331) (lf 15906480331)) (node (lf 7449731119) (lf 882798991828877354) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3408249) (lf 9002893894868871446548) (lf 13892722831)) (node (lf 103915996995733) (lf 9150368770466037219352) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449555) (lf 7896125303430559924288) (lf 16443449555) (lf 16443449555)) (node (lf 16712130803) (lf 945863686705791044) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 878304192388087836) (lf 9002857878166480322602) (lf 10268893331)) (node (lf 68723839311925) (lf 9297942725255005323292) (lf 68723839311925) (lf 68723839311925)) (node (lf 14698569883) (lf 1080987070233313366) (lf 14698569883) (lf 14698569883)) (node (lf 1056891) (lf 765688905285599240) (lf 1056891) (lf 1056891))) (node (node (lf 6936696433977169445004) (lf 981891934036115520) (lf 118760812396600) (lf 6936696433977169445004)) (node (lf 43435608825863) (lf 9297978763947629002798) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852630117) (lf 945832893937762316) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 118760409694216) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205143286557491204) (lf 3457359) (lf 9002920912068589207564) (lf 9740205143286557491204)) (node (lf 1433647) (lf 9297996761853464100880) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339946054) (lf 7600959378354602573878) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2105585) (lf 118760075051058) (lf 2105585) (lf 2105585))) (node (node (lf 10805715085) (lf 3408255) (lf 118758664650790) (lf 10805715085)) (node (lf 135252682399922) (lf 1080963976328036376) (lf 135252682399922) (lf 135252682399922)) (node (lf 2007189) (lf 1080987068756918336) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259417144) (lf 118760544133190) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345598996) (lf 900827139535339566) (lf 9003074050948594499626) (lf 10330428900450345598996)) (node (lf 139101174472861) (lf 7379535384781250838556) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101173917) (lf 105013292728328) (lf 15101173917) (lf 15101173917)) (node (lf 2056383) (lf 882786895388639240) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 1008918479804039244) (lf 882808888037507132) (lf 1269911)) (node (lf 8486466157489704943750) (lf 8265069182209072152622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1004396185324437524) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 134148204068872) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 118756651352076) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 1135026965952036954) (lf 7748524331441874059332) (lf 6510092321)) (node (lf 99739700883462732043010058) (lf 1080966177230372916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 1062954525352886292) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957195) (lf 3375457) (lf 7231889370199221420052) (lf 1140957195)) (node (lf 32439284441139) (lf 8265105194513416765456) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101173961) (lf 1080969476167958586) (lf 15101173961) (lf 15101173961)) (node (lf 68727597867061) (lf 14967046200) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 878307490117713936) (lf 1062957271447273510) (lf 1220629)) (node (lf 94902964506261946789871642) (lf 7600959361861928157208) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564384969) (lf 9150593976835685220424) (lf 14564384969) (lf 14564384969)) (node (lf 16846315739) (lf 115455701016658) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 131953475477556) (lf 9002920932959310135346) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 7896125283639350624284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1585337444088922144) (lf 122609640030216) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17248952513) (lf 1098971775351734280) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8707664920497642422284) (lf 1409392645)) (node (lf 1876101) (lf 9297843639466133225488) (lf 909835983359918150) (lf 1876101)) (node (lf 42336231399437) (lf 8265060178308352278580) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091621) (lf 14496292902) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918820095555379338) (lf 3342697) (lf 1098959680723943444) (lf 918820095555379338)) (node (lf 1482805) (lf 7526974227183351070744) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 1004418178241675324) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268876933) (lf 900827138058944536) (lf 846770192461004842) (lf 10268876933)) (node (lf 35738222026805) (lf 9150548914451132366872) (lf 35738222026805) (lf 35738222026805)) (node (lf 136903761928345) (lf 9298167931624653324364) (lf 136903761928345) (lf 136903761928345)) (node (lf 139105067245805) (lf 134155385634932) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186389) (lf 900827140340645946) (lf 891820483057057848) (lf 103914386186389)) (node (lf 42336097181701) (lf 1135039057962696732) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876163) (lf 105012756004876) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 6979780616) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 8707709956493916209164) (lf 13355835527)) (node (lf 128654538793098) (lf 1080962876279521296) (lf 1099008065946943596) (lf 128654538793098)) (node (lf 15906480325) (lf 8264979114614571089974) (lf 15906480325) (lf 15906480325)) (node (lf 16175194319) (lf 118758665084970) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3539321) (lf 8707773011286746021908) (lf 13892706439)) (node (lf 134702322573461) (lf 7084360455804573614104) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728661) (lf 9150503900445091135552) (lf 1728661) (lf 1728661)) (node (lf 16577880247) (lf 107764958167108) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 927848736091652124) (lf 882798992432857130) (lf 12282159251)) (node (lf 4094074909) (lf 7527082315773431414812) (lf 4094074909) (lf 4094074909)) (node (lf 1843419) (lf 9150593986731289870426) (lf 1843419) (lf 1843419)) (node (lf 1007735) (lf 882782497342062600) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 131954483134528) (lf 115455700910136) (lf 221207)) (node (lf 98531217821735768226848834) (lf 7527136368864564609070) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676933) (lf 76972793782284) (lf 15906676933) (lf 15906676933)) (node (lf 3473689) (lf 909835981346619400) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2885787659) (lf 3195219) (lf 1062968268711362572) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 7896071233846752313360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893198023) (lf 8265060179407863906358) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 1062972119552196658) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 107212047671312) (lf 1098976173398310950) (lf 1543675923)) (node (lf 31339772813337) (lf 7379535382582227583000) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426781003847) (lf 1135039060378615872) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284696) (lf 1062972120894373958) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 87971199107220) (lf 1008913530592428078) (lf 97863514652722) (lf 87971199107220)) (node (lf 1135012671898730652) (lf 9150422815860589019164) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 2072733) (lf 14965587976) (lf 2072733) (lf 2072733)) (node (lf 1958111) (lf 1062930883167813640) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 1135019264605519907) (lf 891816087292264508) (lf 1237135)) (node (lf 57729259986953) (lf 1080983769014026286) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 860290892853379092) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 666609714423037964) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 6567806579146423091212) (lf 1597573)) (node (lf 10805780625) (lf 136355549569144) (lf 972888583340376132) (lf 10805780625)) (node (lf 120410416455883) (lf 7527136372163099492404) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 105014769303590) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 3490145) (lf 801722101290909716) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 1080987065535692816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101173905) (lf 8265042167208377647162) (lf 15101173905) (lf 15101173905)) (node (lf 13724918087124272316468) (lf 129755190755384) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 83417800140907063963435012) (lf 963877532305375248) (lf 1098993765584617510) (lf 83417800140907063963435012)) (node (lf 103916399648923) (lf 9150485864056349065240) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509721) (lf 9298276015816687157320) (lf 123709622509721) (lf 123709622509721)) (node (lf 16846119099) (lf 1062972121699680338) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 878304194132918326) (lf 1062968271261499442) (lf 14698111115)) (node (lf 1153027620231151776) (lf 9150503880653881835548) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2105569) (lf 12818645000) (lf 2105569) (lf 2105569)) (node (lf 3187075) (lf 891810587452260360) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3522881) (lf 891789696731381772) (lf 1155205)) (node (lf 10847144912193109418018) (lf 7379400270195359711248) (lf 1098987168515031110) (lf 10847144912193109418018)) (node (lf 1495237412451287052) (lf 1080977172346814516) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080994218402152652) (lf 129755190755366) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1140973579) (lf 3482023) (lf 846758100785922068) (lf 1140973579)) (node (lf 64325524299827) (lf 9297861658262689251352) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470404365078690807826) (lf 7527172407557188288576) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9298276040563618513076) (lf 105015977771068) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925125) (lf 981891931351760920) (lf 118758664765482) (lf 12147925125)) (node (lf 4094124085) (lf 9298167903037351002136) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 8265123242996786741326) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598973) (lf 134153237332072) (lf 16980598973) (lf 16980598973))) (node (node (lf 88521223348365) (lf 1008913531397734458) (lf 107759119401016) (lf 88521223348365)) (node (lf 11953940559313576148996) (lf 1080962878292787246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 76972189745164) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 891816085010481160) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133315338247) (lf 3244363) (lf 7748515293456293724172) (lf 40133315338247)) (node (lf 7315365931) (lf 7527091316375616405520) (lf 7315365931) (lf 7315365931)) (node (lf 15906480269) (lf 7527136373262611120182) (lf 15906480269) (lf 15906480269)) (node (lf 16040911023) (lf 1062954526829281322) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 3391869) (lf 1098997066267262996) (lf 9346855575561)) (node (lf 1098981675319574676) (lf 1080962876816392216) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777861) (lf 9150512907644345892928) (lf 1777861) (lf 1777861)) (node (lf 9150697582724241866934) (lf 1062957271447494724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7896026202252887867526) (lf 131954482839580) (lf 8707755008982864412714) (lf 7896026202252887867526)) (node (lf 106115557187765) (lf 9297969746852769595420) (lf 106115557187765) (lf 106115557187765)) (node (lf 2072795) (lf 1117024664016584800) (lf 2072795) (lf 2072795)) (node (lf 2105595) (lf 118756651139080) (lf 2105595) (lf 2105595))) (node (node (lf 516119) (lf 981894683016511560) (lf 134154915053624) (lf 516119)) (node (lf 98531217821735768159698950) (lf 9150449847353957941294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876165) (lf 1062926485121654796) (lf 1876165) (lf 1876165)) (node (lf 3473693) (lf 118760812396552) (lf 3473693) (lf 3473693)))) (node (node (node (lf 5033517067) (lf 3359063) (lf 9003074034455920082956) (lf 5033517067)) (node (lf 1071961176664260750) (lf 9150449830861283524624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13893165199) (lf 9150512902146787754038) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 107756703440952) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 107214597963811) (lf 129749620293670) (lf 3422773267)) (node (lf 66524279136281) (lf 9150422813661565763608) (lf 66524279136281) (lf 66524279136281)) (node (lf 12618104422856248573974) (lf 8265060189303468556360) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754200477912) (lf 118760813355082) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 118757994471574) (lf 878301994975412276) (lf 972880885550907442) (lf 118757994471574)) (node (lf 532543) (lf 7600923335263932383260) (lf 532543) (lf 532543)) (node (lf 794719) (lf 122607492284424) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 103358119854088) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826959) (lf 1008919579315667022) (lf 909830485801779260) (lf 1826959)) (node (lf 119310502125765) (lf 1117024660661141550) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361843598311496) (lf 1004410478975811604) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3440941) (lf 7453151215494289850380) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 765688909446594572) (lf 1204363)) (node (lf 15100813457) (lf 6641512492847125954576) (lf 945863680867319876) (lf 15100813457)) (node (lf 129207314768011) (lf 8265006135112823734324) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742797) (lf 14965735462) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000833945388945089052676) (lf 3195235) (lf 801722104512135188) (lf 81000833945388945089052676)) (node (lf 102816485367955) (lf 1135039057157390352) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174882961) (lf 8043699252721969889338) (lf 16174882961) (lf 16174882961)) (node (lf 16712114419) (lf 882810542942093372) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931262867980292) (lf 1116999919636250640) (lf 134148204068902) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 1080976070956122136) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 1080977173957427276) (lf 15101272265) (lf 15101272265)) (node (lf 68727732084797) (lf 14497079400) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15944730714125) (lf 927848737836482614) (lf 9003074055346641010738) (lf 15944730714125)) (node (lf 614467) (lf 1080977170736201756) (lf 614467) (lf 614467)) (node (lf 942181) (lf 129749620613128) (lf 942181) (lf 942181)) (node (lf 3252619) (lf 1062947375842476040) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1613957) (lf 3227973) (lf 76972793724940) (lf 1613957)) (node (lf 3959808043) (lf 9150287701274697891856) (lf 1062960569982451786) (lf 3959808043)) (node (lf 1679563) (lf 1080987067951611956) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 105014769418282) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3309941) (lf 7453367392674450538516) (lf 5301723143)) (node (lf 64325255864341) (lf 7379481339386699038744) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1080973874617188416) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 909834881834975295) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 1135014318682636312) (lf 7231970447087142141994) (lf 3691192343)) (node (lf 8389107771) (lf 7084333436405832597532) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844703002650) (lf 1117024662808625230) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980549869) (lf 1099008059235991647) (lf 16980549869) (lf 16980549869))) (node (node (lf 12684894365) (lf 900827140743299136) (lf 108858631045176) (lf 12684894365)) (node (lf 8412634141899923931268) (lf 7379517380278345973806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 882782499154460684) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 103361072824328) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852209157) (lf 3490125) (lf 9002893890470824935436) (lf 40133852209157)) (node (lf 164933992415274) (lf 9297978747454954586128) (lf 164933992415274) (lf 164933992415274)) (node (lf 1695823) (lf 1080969475899523126) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 122607492333618) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784716) (lf 3506557) (lf 93462246801446) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 7379517368183718068248) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564237461) (lf 9298122889031309770816) (lf 14564237461) (lf 14564237461)) (node (lf 70926621024313) (lf 1099000917779185732) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 31337759301641) (lf 878300895061114926) (lf 118758665158698) (lf 31337759301641)) (node (lf 139100906021045) (lf 8264961085922410414108) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843405) (lf 14497079391) (lf 1843405) (lf 1843405)) (node (lf 2105535) (lf 765693303332175880) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 1135017070347386952) (lf 7305793462074738245692) (lf 1319063)) (node (lf 8486466157489772093634) (lf 1080973873409228846) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 1098955282677751820) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 14496366600) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624254603) (lf 3539287) (lf 882786895388786708) (lf 13624254603)) (node (lf 16174817455) (lf 1080973871395962896) (lf 16174817455) (lf 16174817455)) (node (lf 16174932173) (lf 9150593966940080570422) (lf 16174932173) (lf 16174932173)) (node (lf 16577880243) (lf 108864469516344) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 136352529055779) (lf 909830483788398630) (lf 10403094675)) (node (lf 66524816023577) (lf 7600923333064909127704) (lf 66524816023577) (lf 66524816023577)) (node (lf 119311441649815) (lf 8265069196502723313736) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 1062960575552520266) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 878307492533633076) (lf 7453367409167124955186) (lf 6107144219)) (node (lf 1581247) (lf 9150449837458353291292) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 122608163454984) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 801734195516096520) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830097) (lf 981902379597906006) (lf 9002956967253887303740) (lf 2214830097)) (node (lf 1663051) (lf 7379517383576880857140) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 945860935041040404) (lf 7315742795) (lf 7315742795)) (node (lf 3408175) (lf 8707529812508821061644) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3277107) (lf 882782497342275596) (lf 155655)) (node (lf 6509830169) (lf 1008926176385433690) (lf 1098981670956892220) (lf 6509830169)) (node (lf 50033081278475) (lf 7084387492795500675124) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846266603) (lf 122610043224084) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3490139) (lf 6567806583544469602324) (lf 13624500363)) (node (lf 16174817425) (lf 9298077826646756917264) (lf 16174817425) (lf 16174817425)) (node (lf 16175079631) (lf 7379562422871689527354) (lf 16175079631) (lf 16175079631)) (node (lf 2007157) (lf 122609640030264) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 878300893047848976) (lf 909834881834975270) (lf 14161240211)) (node (lf 1531963) (lf 9150449835259330035736) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1080983770758856776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 118761349439570) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 981891933230809140) (lf 891810589734125618) (lf 6107389979)) (node (lf 70922862567481) (lf 9150485866255372320796) (lf 70922862567481) (lf 70922862567481)) (node (lf 193522637217886) (lf 111057050353672) (lf 193522637217886) (lf 193522637217886)) (node (lf 17249018081) (lf 118758664650760) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 872488965) (lf 3522875) (lf 7748434228663000907788) (lf 872488965)) (node (lf 417827) (lf 8264825971336519286800) (lf 1062957271447568452) (lf 417827)) (node (lf 8634058124478159274122) (lf 8265042163909842763828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590604) (lf 122608834625574) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 702640716170477700) (lf 3211625) (lf 118757188370452) (lf 702640716170477700)) (node (lf 1089971177462849682) (lf 6862891440528599253016) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1080987069697327248) (lf 1080981570796044346) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16980582645) (lf 909830485197799484) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147925139) (lf 878301993096364056) (lf 7305712387385840779306) (lf 12147925139)) (node (lf 9224227824150619963546) (lf 9150512885654113337368) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711884953) (lf 1080983771027292236) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227553852) (lf 129757339123820) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10478020867438799962124) (lf 1116999922186387510) (lf 103361072824376) (lf 10478020867438799962124)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 860268902083624972) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 111055640920072) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 7453331359479384997900) (lf 2617368583)) (node (lf 129204361715851) (lf 7084360451406527102992) (lf 1062964968028962898) (lf 129204361715851)) (node (lf 13758980237) (lf 9298276004821570879540) (lf 13758980237) (lf 13758980237)) (node (lf 13503516619794991923246) (lf 909820589593149482) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11745222795) (lf 3424633) (lf 7748524305053594992660) (lf 11745222795)) (node (lf 134702859460787) (lf 9297942723055982067736) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564352149) (lf 8043699256020504772672) (lf 14564352149) (lf 14564352149)) (node (lf 16712130791) (lf 945863680263340100) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 878307490923020316) (lf 7305793452179133595690) (lf 10268893319)) (node (lf 4362575901) (lf 6862999529118679597084) (lf 4362575901) (lf 4362575901)) (node (lf 16846119115) (lf 1117024663345496150) (lf 16846119115) (lf 16846119115)) (node (lf 1056887) (lf 801717702841434120) (lf 1056887) (lf 1056887))) (node (node (lf 270363) (lf 1008913531800387648) (lf 111057654333496) (lf 270363)) (node (lf 56630687899719) (lf 7084387489496965791790) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 118760074739724) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 107759119400968) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205143287027277828) (lf 3490127) (lf 945832894541742092) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 7379562399781945344016) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423038629232654) (lf 8265042165009354391606) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1990771) (lf 105015306682418) (lf 1990771) (lf 1990771))) (node (node (lf 1187981) (lf 3441023) (lf 97860293378086) (lf 1187981)) (node (lf 1107989974220161174) (lf 9150404799263056248856) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443285653) (lf 9150593972437638709312) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710125199416) (lf 108858631249990) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345598984) (lf 918841538044854318) (lf 846774590507515954) (lf 10330428900450345598984)) (node (lf 139100905971869) (lf 7527109337371195686940) (lf 139100905971869) (lf 139100905971869)) (node (lf 16980385949) (lf 81370235961352) (lf 16980385949) (lf 16980385949)) (node (lf 2023663) (lf 891794094777597960) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 131955087138892) (lf 8707746011679214305340) (lf 1269903)) (node (lf 1646665) (lf 9150512897748741242926) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1004400583371014164) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 1099008059235991560) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 76972793577484) (lf 1106053)) (node (lf 10805813401) (lf 131956429316192) (lf 972886384317087812) (lf 10805813401)) (node (lf 99740291179273090748661770) (lf 9150422829054728552500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 1062972117538930708) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626571) (lf 3408225) (lf 7453250299084138692628) (lf 42332338626571)) (node (lf 92484965266054652776169490) (lf 9150548910053085855760) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16174915785) (lf 9150449853951027707962) (lf 16174915785) (lf 16174915785)) (node (lf 13724936103172250681444) (lf 6979838008) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944596496403) (lf 900827137522073616) (lf 1098986069003108390) (lf 15944596496403)) (node (lf 94905178124558541550665754) (lf 8043681219631762702360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 9298167929425630068808) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 122609640210514) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 131954483036212) (lf 972892980178993202) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 8043699236229295472668) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1585337444088922144) (lf 14497079304) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17248821441) (lf 97860293378056) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 9002812825677532119052) (lf 4630618117)) (node (lf 15302295684) (lf 6641530507245635469328) (lf 118760544206918) (lf 15302295684)) (node (lf 59928551710733) (lf 1080976072835170356) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 14967046182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918820095354028164) (lf 3244397) (lf 7231970434992514236436) (lf 918820095354028164)) (node (lf 31339638579221) (lf 8264843990133075312664) (lf 31339638579221) (lf 31339638579221)) (node (lf 63228026216531) (lf 1117024661466447930) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114357) (lf 118760075132988) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147957909) (lf 918841536568459288) (lf 882798990016839722) (lf 12147957909)) (node (lf 4362575931) (lf 1080983767537631256) (lf 4362575931) (lf 4362575931)) (node (lf 9150593986187843141784) (lf 1117024662674407500) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980599029) (lf 129755190755432) (lf 16980599029) (lf 16980599029))) (node (node (lf 103914386186381) (lf 918841538850160698) (lf 909834881834975288) (lf 103914386186381)) (node (lf 11953940561512800755778) (lf 9298275991627431346204) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 122604942049292) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 129749620293640) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 9002857861673805905932) (lf 13355901063)) (node (lf 128655344099466) (lf 9150395787665754980368) (lf 1099008059235991656) (lf 128655344099466)) (node (lf 13758931085) (lf 1080966177364590646) (lf 13758931085) (lf 13758931085)) (node (lf 16040943823) (lf 122610043404330) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3187075) (lf 9002920916466635718676) (lf 13892968591)) (node (lf 12685058197) (lf 7379508360984463310872) (lf 12685058197) (lf 12685058197)) (node (lf 16443400389) (lf 9298077853035035983936) (lf 16443400389) (lf 16443400389)) (node (lf 16577781975) (lf 107759119622212) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 8707746001783609655338) (lf 14429642899)) (node (lf 8389107765) (lf 8264952078723155656732) (lf 8389107765) (lf 8389107765)) (node (lf 16980386011) (lf 9298167939321234718810) (lf 16980386011) (lf 16980386011)) (node (lf 1007727) (lf 891789696731021320) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 1116999922857476160) (lf 1062964968028782648) (lf 221199)) (node (lf 98530627489893313900199942) (lf 7600923345159537033262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 105012756545548) (lf 1941733) (lf 1941733)) (node (lf 3490073) (lf 118760543928328) (lf 3490073) (lf 3490073)))) (node (node (node (lf 5033271307) (lf 3227987) (lf 1098997065730392076) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 8043645186436697161744) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714443) (lf 1080976072969388086) (lf 16040714443) (lf 16040714443)) (node (lf 7986896979) (lf 1099000916571226162) (lf 7986896979) (lf 7986896979))) (node (node (lf 1812111379) (lf 107212584542232) (lf 103358120001574) (lf 1812111379)) (node (lf 66524279136309) (lf 7527109335172172431384) (lf 66524279136309) (lf 66524279136309)) (node (lf 47834326425623) (lf 9298276011418640646208) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477940) (lf 1098987168514957382) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 972865490711134356) (lf 131954482987054) (lf 1062947375842525234) (lf 972865490711134356)) (node (lf 1135011022429913244) (lf 9297996768450533867548) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16980222109) (lf 105014769303560) (lf 16980222109) (lf 16980222109)) (node (lf 9445859000902036996286) (lf 1098959680723648520) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 1135019269370642508) (lf 8707755018878469062716) (lf 1564823)) (node (lf 57729259970569) (lf 1080987067548958766) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598311524) (lf 1004406080929234964) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326247) (lf 6936642381429482881036) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 765688906225369100) (lf 1138823)) (node (lf 12953329817) (lf 138554572824700) (lf 909834883848290372) (lf 12953329817)) (node (lf 113813212455051) (lf 7600923348458071916596) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224444023324234301610) (lf 105015306240038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167521805) (lf 3514795) (lf 6936777493816350752788) (lf 5167521805)) (node (lf 102816619602099) (lf 9150593946049359642640) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174915729) (lf 1080973874214535226) (lf 16174915729) (lf 16174915729)) (node (lf 13724936101522781798452) (lf 129757338239032) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182728842672787832836) (lf 981891930814890000) (lf 129756868476966) (lf 10182728842672787832836)) (node (lf 138001394393267) (lf 9298059816646293913624) (lf 138001394393267) (lf 138001394393267)) (node (lf 136903762043081) (lf 7896134317226884448332) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298289549712696230074) (lf 1098993770618060882) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 878307492667850806) (lf 1098997068280528946) (lf 14698373275)) (node (lf 1597507) (lf 9298077833243826683932) (lf 1597507) (lf 1597507)) (node (lf 1843361) (lf 6980100104) (lf 1843361) (lf 1843361)) (node (lf 3195139) (lf 945853783786012680) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 909804095509299212) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 7526974222785304559632) (lf 945866979402203210) (lf 10847144907794593103878)) (node (lf 1495254455082893324) (lf 9150512901047276126260) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1135039063399416012) (lf 129757338239014) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 3154255887) (lf 3178869) (lf 8707709960891962720276) (lf 3154255887)) (node (lf 64324987412501) (lf 6715398552731947221016) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 7600959383852160712768) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 1062954528037240892) (lf 2023543) (lf 2023543))) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 93465468141610) (lf 6641530511650192507012)) (node (lf 33539064504349) (lf 1117024659184746520) (lf 33539064504349) (lf 33539064504349)) (node (lf 67626072694811) (lf 1080987069696442446) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719085) (lf 134148204068959) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914654638229) (lf 131954483085370) (lf 1062957271447273528) (lf 103914654638229)) (node (lf 11953940561512599404548) (lf 9150395804158429397038) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 122604942196748) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 909830483788398600) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852209159) (lf 3260747) (lf 972885281047347212) (lf 40133852209159)) (node (lf 7315218445) (lf 8264961079325340647440) (lf 7315218445) (lf 7315218445)) (node (lf 13758931085) (lf 7600923349557583544374) (lf 13758931085) (lf 13758931085)) (node (lf 16040714415) (lf 1062972119015325738) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143082815497) (lf 3416479) (lf 1062930883168501780) (lf 18143082815497)) (node (lf 1499191) (lf 9150395792063801491480) (lf 1499191) (lf 1499191)) (node (lf 2007257) (lf 9298086860234290741312) (lf 2007257) (lf 2007257)) (node (lf 2039929) (lf 1062972120760156228) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 7748542331546732412970) (lf 1253401)) (node (lf 106115557187741) (lf 7084369465202851627036) (lf 106115557187741) (lf 106115557187741)) (node (lf 1794205) (lf 1135039062526099552) (lf 1794205) (lf 1794205)) (node (lf 2105591) (lf 76972793364488) (lf 2105591) (lf 2105591))) (node (node (lf 516111) (lf 1008916280780783688) (lf 129749620686904) (lf 516111)) (node (lf 118211393167559) (lf 9298023799943902789678) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 1062954524816015372) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1062960569982205960) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597722763) (lf 3408215) (lf 801722100888158228) (lf 9597722763)) (node (lf 1581231) (lf 9298023783451228373008) (lf 1581231) (lf 1581231)) (node (lf 8781650092016033906830) (lf 8265105215404137693238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 107764957872184) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 112163272884259) (lf 134148203675686) (lf 5570256915)) (node (lf 35737953542169) (lf 9297996766251510611992) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038389123694614) (lf 1080976074177347656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140754200461528) (lf 118760812568650) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 118757994471572) (lf 878304193998700596) (lf 8707709977384637136946) (lf 118757994471572)) (node (lf 516155) (lf 7896071240443822080028) (lf 516155) (lf 516155)) (node (lf 778331) (lf 12818251784) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 14495825928) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 131955221356622) (lf 8707773033276978577468) (lf 8191210140627507527822)) (node (lf 14564270279) (lf 1135039059170656302) (lf 14564270279) (lf 14564270279)) (node (lf 1621361843598295112) (lf 891794096455729172) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3457325) (lf 7748299120674179547148) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 9002776796880513089548) (lf 1597579)) (node (lf 15101075617) (lf 6715299469142098378768) (lf 8707809066472044118084) (lf 15101075617)) (node (lf 8634058124478226456770) (lf 1080969475765305396) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68726792429645) (lf 105015977410598) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112709673787531) (lf 3260771) (lf 8707664924895688933396) (lf 112709673787531)) (node (lf 133603213615283) (lf 9298275985030361579536) (lf 133603213615283) (lf 133603213615283)) (node (lf 16175079569) (lf 8265060181606887161914) (lf 16175079569) (lf 16175079569)) (node (lf 136905641320629) (lf 882808887433527356) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836931263069331460) (lf 1135014318145765392) (lf 1099008059235991590) (lf 10182836931263069331460)) (node (lf 138001260109995) (lf 9150503878454858579992) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711950553) (lf 8265105227498765598796) (lf 16711950553) (lf 16711950553)) (node (lf 70926889558125) (lf 14496366687) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537050976269) (lf 963877534855512118) (lf 882808885621522488) (lf 33537050976269)) (node (lf 680003) (lf 9298086840443081441308) (lf 680003) (lf 680003)) (node (lf 876647) (lf 129757338238984) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 1098976173398310920) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3260741) (lf 1062926485121597452) (lf 1105927)) (node (lf 3154468875) (lf 9297861653864642740240) (lf 1098989367538286666) (lf 3154468875)) (node (lf 15906480331) (lf 9150593965840568942644) (lf 15906480331) (lf 15906480331)) (node (lf 7449960527) (lf 122606955462698) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3342709) (lf 7748515297854340235284) (lf 5301985295)) (node (lf 64325524299797) (lf 7600842268271616311320) (lf 64325524299797) (lf 64325524299797)) (node (lf 8929206034056095482002) (lf 9150485886046581620800) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 909834889686761540) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 878297595318222876) (lf 7453331375972059414570) (lf 5838675991)) (node (lf 68723570860061) (lf 7527055294175667142684) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696389844702937114) (lf 1135039061318139982) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549821) (lf 1099008066416705644) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537312397) (lf 918841539252813888) (lf 1062958370958917688) (lf 10537312397)) (node (lf 1630279) (lf 7600878309163263246382) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 891789698409218060) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 1062952873400696840) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 891789699013197836) (lf 40133852274697)) (node (lf 164933992267788) (lf 7084387473004291375120) (lf 164933992267788) (lf 164933992267788)) (node (lf 61028197556295) (lf 9150449851752004452406) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974511) (lf 1004406082942500914) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971784712) (lf 3539325) (lf 846770192460890150) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 7527091320773662916632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449493) (lf 8265123235300205346880) (lf 16443449493) (lf 16443449493)) (node (lf 13872528070710259515496) (lf 909835982755938374) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143619751945) (lf 878301994572759086) (lf 1062968270724628522) (lf 18143619751945)) (node (lf 139100906021021) (lf 1080963976596471836) (lf 139100906021021) (lf 139100906021021)) (node (lf 2072801) (lf 14966128703) (lf 2072801) (lf 2072801)) (node (lf 2056439) (lf 801722100888010760) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 927853686511222860) (lf 7453367414664683094076) (lf 1319055)) (node (lf 7896134315035445444742) (lf 9150485876150976970798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927719) (lf 105013292875796) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 129756868476936) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11476787339) (lf 3359067) (lf 118757188222996) (lf 11476787339)) (node (lf 16174669969) (lf 9150485859658302554128) (lf 16174669969) (lf 16174669969)) (node (lf 13893214353) (lf 9298167919530025418806) (lf 13893214353) (lf 13893214353)) (node (lf 16846315731) (lf 122608834625592) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 138551552344099) (lf 118759872757798) (lf 12013707411)) (node (lf 11511056563710617616408) (lf 7896071238244798824472) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116164807) (lf 1080977173688991816) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332443) (lf 1062960569982378058) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959644179) (lf 900827139937992756) (lf 882803390479368242) (lf 3959644179)) (node (lf 1564859) (lf 9298023790048298139676) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 107764957872136) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 93462246801416) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 1008923977362178134) (lf 118759873118268) (lf 4362346525)) (node (lf 50033081294923) (lf 7527091336166825705524) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 945837291984273428) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 9002677717688710758412) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p35345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c13a44778b0611da1dec3a10779109e1d2842688430e94210441f874a107a172c38105c90ba61c082e886530dfc194432386fe0c8a190c37f064112fe1d384be87c70e8c1f145098b021422283c5810a0d0b8e1c082e285cf0e0417343e587460f921f0c3a307c10f761d183dc87bf0e8c1ef4423874a108a212c3a50849140e2c085028a0b1604282439586fa0e522a5c57f0a954ad61c092b4a6fb05949bdc8910f9723243e55379a00643d412b90dc8fbb1f740ec537780620ed29bac11d26e74be41da537181e64d229b7c5b10d69201640288cf116e1a52409c81310f7225c43d4811919220429b6c18d03894dae34a9369876a4d9e42088bca6cb03c49a4536384e201fc12653618f8a22f29afc6290c5a16ea382c70b0e0a0aaa065c0cb018e008a1dac3990769162e2ba877d0b154d760ff833126b705ec0d25359840222640d287d9906e1f629abc20d26814d5610a816ca6a71c2c191458f8aea163a9a8c64b0c9216ea9a7c38102920b8a9a6c891118f2324463534b885610c48325349873200c408d92f907694d1e1d383a109d12db69988b7d065e2db29a2cb07065e2bd29a1c3fb08da0f929a0c5750efa162c99fd2d307194cf61d286150b754cee019929a864b0dfc192533983b607940b6533783c607c40b653358556008c1218193064d0a4e1138292a667083c0b6533186760d1c647532f8e160c92651cccd172a0cc4651532d8f060e52995c5db008a17cc994c065264f22ac3d7c88b0f5d4c9610a8174a6470df410b836307294c8605b826e864f0dfc193531f86fe1c2c193531d8c2a021c127531b8ace15bc25553198ee61a3439253178ba60b2c11753158b8617ca989c6550ca216ea988c3fb24c60f94240857094f329e40498b80a61f4c3c91083ed241d498e93183faa61f0fbc1f5922ea61b2a5c0498ba6a61740ec0b08ff8a6130bb41778b1e980b0fbc2e183b495af317c56b930917f60bf4602530985e20bd46104ad798be2b5c56482f315994c1e01c8136a60b1d7c3aa86f4a60700bc1db530183b607940b743b78b8e0eda420c88b10814bfe0ed81e502e94bf62e986b48f8b222c3e252fb806a08ba97cc8430f8f20a43e347178b5e16c438b52f786fa1e3c10f8394a5eb1ddc1c552f382ee1efa978c3a30b0616041f24177919e20120b9c17303ba05da977c109097d0b7e1bc82dea5db1eac41d52d186ea4b42975c02b07654ba61d1804d019e0f92973c07d08414b960c7818b08414b8e41587fb91c61fea2c6c5750b1a068c970c88f0fa3235c3e852df842e1c1e0a5817481631c1c38285ba815b02b400880b0a5bb01f421152db839e037296cc17d0a7d4b5e03e8424a5ab15d410692d10b1a4b4e4198895912e2252968c20d071d4b3e0a492cd842e05d2961c703030e0c3a957c37f0e2619243b748af8d06042415348a7856e03c408e48458bc6012c1e947ab91a21eaa3cac79523a11e7607380aa8f3320e41da47959f5617548d983ef255e21148e2839d0b7a173c8e9842b076620f43ce88af0bfa189c2de85d323aa3eac9578845238a173c8e985d523660fbc1ce842b076620e43ca889b10761e6445390f30446177496186890be54a5e41d8799114e4a5a37bc70b0edd1bce37b87570de54b2e0e180aea55f00ac9654845a55e16b42d4884507320e6c8d991bb087611b42114845908a4b2e2ea91b2a56f19b48b54845a55e3eac1f792cb10721e5442285ad0b524b342a992b708454b3695785ad0b5210f421252cb8b7a0ed2964d28b10714b1e12b9134a58b44d412b903a875f0e641d752c3873a17f42d252c18336047295fc399076d4af646088aea57716a412652b98e421a5a95bc45d08da46ec2ed804507a11e7e3cf88bb0d2d4ad6369815305cd4ace2d582c325630c4c15452af810e01f489a903b04ae173c8e9485190a2233c41c52ad8b9200c41db52ab81e60472954c201254f07642c587db11c62232952c39f0cd603cc25c47c391661f0a951c03707794a863e7889711954a7e30585bb003e093a94ec379027a1afc17086e5101e238c461529b80f6029a94cc3a50c2a021c21152978b4217ca07ec3a1089e0fe41de40fb81fa03ec0fb52958ada18da949c805119e22da943c5f30fcf4a1c3f352618b06195c23b42cd859a498283fc3f920fd1fbe0a4816c8f4f1e9c3f748538fda2136445884c8fd31fa44688852a523233c428528f85a64a362e9822ea5171e544225289908a4a1e46788a4a50b052c0fb481b8f4e206a941c81706054a0645288b70d1d21c63cf8870a4ff176c1e8527d8be649ee3cc88a68d1f17cc2d0868e900f1e7c40348478f32211a93cc855118221ba93bc8d10fd121662ea85cf244d1e8e3d18858a4eb1fdc45a87d4a4e7233c3f352718fce233c40b526f8bba17ca936c0e10f77224c31dc8b50f7518de31d85a90c6d49ae0a8814d004549a60a381450045499e05b80dea4cb189404b843683af075c0e786fd06221c9c40e88e311a50e361ba838c98bf499462f82fb05de2b6a62fd26518be0bb4583526585f20bac17b8ae6a4c70f8c23c83e4a4c303fc92fc679054d497692e91c9086246ba92ec42f085a46da92cc3a5074249648fb925b8862477a92cc42f085a479a92bc3e907de3f3a92ac75d0eaa0634192525385ee0be449d43b187320ec2928c20d0715) (ReplayFast.packedGroup 6 0x303e1c681a70fae20ca5dbc0b901b92d4e43a888d0b1d293e5278c43093e30fc13f8287184208345278c43093e30fc9ff8b53176e293c621849f187e1df42c79341111a1fec42f8a4f1886122c61b849718624f4405f940f280a30ec11d855b031e311c19993fd181d4fde0bd93f6a80f06240c58022a7ef0cfc9fb53cf827a059a614c63b0fc121864408860949f293c2b093ce949f4f3c5278c3f188630a46188097280e082c9e880b701ba1ed431d87fb1126163c3a4877504da311c11d823d181e50560c6931e9853310ca038a4f188611f461b848f1852198c61f820b27a25054a0b877d05063082a0bc20b0b1d505632280b9111a224c3fd885f0c76501423580dd01be095c1f6825324094c06107812b26020712a09c77706924fc2a08c85f08d1503e1ff940d8c8a11a2a05c70f064a502633e876ea80b19141365401807208ba9e7ca4f16a64f3c61894011886121c61b9405280f09ec5db540583fa025405c80dd0c7620c43da885f0c8a11a41ff8c3b050630849d9854f188d500e0bd8331034d4ece1a593b2a803293c5a981fd187e310c1418c2127ff0d1c9a053fd8e2a0c9a9fdc0b701b94f3e5a993cf0926310a9e7d3cf18420d1c5278c3f03fa4d029fcc17b27ef1bf418853f58c16092a9e8cc43050a4f42942c58125094f9e3bb93f2a7a34f449f353f3871a1c9c45d882ca7e3082404b93c2a7a315849e853e7949e4f9c61f53ef847a0c429f3c32b04164f3c9f353ed90f213d29f5c5150e0d4fa602f80dea7cb04ac0b9537b8b1e4dec0b353d198860a14527827b176e02dc5a98283184207fc9e8809327d230fc19593c501ba1d243da885f092630c49f28487186d4fa65a9832b0402310c141828504f630845278bb701261df49e253e7a68230829f2c46907fe153c61d53e38f961ee2936c05f24d94f863dd858ea7bf1fec3da53dd83da05b29edc70327b30ffc29f53d787161f3c0b353d5a4d60ba29e9c0bf08d54f461b893cf8506310a9e6c1ff26814f2e38a854aa793050c27a53c78b560a9a9e2c0b727870e349d580dca7831f443ee48df8e4e1f663ec88dea77f061c3818310a77b069c9c780dca777061c29f53b982920ba29dbc7750c4a4e129dad3ab07194ece3bb838ca7631bec29f48dd905223729d7c4170111075e37e872703ae234c3fd826ca75b08042c753ab8f7a20ca9d4c38d04c64e9e3fb8830a74b1df41c653a38f261efc08d5275a4ea096a9d0c89510014e7e31d80dea73b05ec0d3539b80fa02ba9ccc1a725c2163a9cbc79310711f3e3e7883284df191413753958f8e1f929c9c6c302860fac27a5391834e03849c7c63b0fa94e36438883ea7171bec29e538988a602b29c3c1ed02e94e162c793838e4e4e0645d888ea6d71eec06f426984d2228a9a1c38b10664cae44a858ea64321043f15303913e223297ac7a511194bae105809724db49b42c752db8f421f8a96cc7f704c54b5696d81a6a5530764451529d8b924daa940c6fb114d49fe05c80dea4a31dd42c74c05862223ae413889891d31c942e287268f3317243cc48e7874a4d0a472c57525511a3e2e0868e91c70fb4995458d84021632470c5c12501235e17a929c91ab0dd496a48d188624c0a467c02b180923261bd932091830dd497a43b787320eda45ac39925d5229e2bb92d8912f0e6c93f488b8062229a147c227051d0e3e1ba838e84db0dec1364413873a104a443c20924cd0f361cd83cc87a70e6c1e942e186f20b8211cc223047108d61118234846f088c11b4233844608ca137c37b04dd103e1ce840e852b089c14a4291844e0a4241bc37524a10e2e1ba838a87130dd41c443b387320eca25bc39f096d0f3e1cd83ce87a30e6c1e843d587360f52259c39f096512d61cf84b48a7715dc29d453f8aee14fa234c57b08d114e62bb85388fbf20dc3ef4835906e20d2413c837104d205641b8814900720dc40141d9912e07623ebc8970fad217644b885c90cf225c4334829912e221a3dec8970f791f3e44b87ce801b20a400647b390521eca3d8c8290f61202e414880a8f43222c3d04873911621ca432c8b510c91ffe45a87fe8fef22d43fb480d9192203243cc8c910f1213e464884e9177235c46a488191ae220242dc8d710b5207e46b881e8fe7235c3f9489f91c6227a3d2c8e30f4921fe471887e90eb238c43a485f91c6217a40ec8e31039203e471880e916722cc45d48199166206242ac8c110a9191e46886469137233c44d4793919e1e4a435c8cf10d51d4e4758752916323943a948a391d21d4a450c8e70ea5227e47087528c8f22c432345a5913e169244ec89d0b49226e44d85a48fcb228c2d247e3914216920ecc7e303b11f863f081d88fbf1f940ec47db8fbe07623d2c7db03b100363d2800c8f431e84006479b8f3600323cbc79700191e4e3c9800c861b0ddc186430f86ee0c3a188c377062114f62bb853c89e315e427844f38af213ca27bc57909ed13d62bc84f488cf15ec23344658af61192235c57b08d510361ce840c88230e74208440b873a102a25cc39f0971161e2ba85868b1315d42c4537f841a162a9a9c37f26a54cb61be932ca65f0dfc99752d18efa4b42972c3a525c94b9e1d292e6a5df1a0c97752d7874a4b5a956c39925594b0e1bb92c2a5bb0e9496e484587362112951c3a1254503f601b80fc84eb)) (q (ReplayFast.packedGroup 6 0xc4079866b1d2a0af4a8682c31d6e1bbc9988f2eaa1b0dfc1c082a50b564beaa85d4271c62542c6d9542786fe0e041649426aa170dfc1be950b05861d041b5550b83c207a46dc81c50d0e0dfc3ae876b06fa373c37786db16d94d161f79348a6631b6c998869526c20472769c68703de0dfc3ae81e10ed60df46dd8ed30b9e30eca2a82c31be23a7473b8ecd0dde35fc0b686db02c24d12a84d5090b8217247665509a51a170c79a950786fe0e0433c82cb05494a36145928d05963b62a82c013003a02aaa81c017015554060e180ac9e2f03ac78b54ff8086058403052b98cd64ae2a7ec2f305fa2adaa7dc453095553e636d86949c73112471c54f781ce53d61c1837d051153ce03193270be153c6a78802b004e36eaa78cd7f005e3582a77c5db0be153b662982f5197d3c5e079837f0702385415586791e2d53ae036806f1c86532475f54e980560ed49768062a9cf03c46f454e590720ed2a71c79f10955386015884310761ec493d806505ea4c52a6fc6d715ad53762d78638a9b720443ed54d98b4e16bc31a54d7827e5194950d2a102c94b7630492dca9ab1d743b594d38d5e1bbaa68c04500c9533e36d8a4e8c37186c44d54cd808a0584032528d86fe0e0476c928d1cc1532e2c884aaa9930dfc1c194c78c2a021c12854c590f6228aa61c5ff1135530658f94bda97a31c2a5fc5af084552f617882f5199952ee079866b096d52e6438884aa96f15ec05f81d8a96b287c1798a20a5af3a2479486db1e3938e630492d69c630e0c1be866301ce0a2270fc46d25310f362ed83cc9c371d040e1836c9c2f2eec17a8aba9c2b0dfc1c08ddf82121a0c15546318c1218c26d6c459077935ae67582f518b92b2e6d68e351c2a386c565837f0eba0e043b5837d1c6235ac6ef82d305920b3c71c86ef1c2e387c36d8b6d061231440948c8f05e24d126b5cdad1c6a385470d8acb03de0dfc0f0838106fa0434a5a94b705960b4470b8e1f061235ac0b6816115b20bcc1a493450d522bdaa5bc10d1c6236b471a8e151c3607bc1bf875d03c21dac1c18e390dde1b6c6b5816d02c22b1411e8af4a96b04346d68e351c2a386c0f7837f03c20e0c1be8d6b02da0584575823d157538d61bf8383295136b670d8acb03de1d740f0876b06fa38d416782d11bbe38e46d68e310dde1b6c6b5816d02c22c1a6d6ce311b5a2b2c71a82cf1bbe00b41688e390586385c70d82ad0b8252c271acdad1c3e09641298e351c2a52ce1bf838327e952c633680f129620a4c40481770f8a22dc08d82fd0d2952c617982f1295f046c9b086949823175497d4acb9822377ca588e1f295e07bc1bf81e106fa35ac0b68e1b02c22b341978acaa96330440f7875d03c20e043b5837d295605b470d8ad70e7e1bbaa57c37f07020afc1598e391c2e4a3633c82a49877173c97d4c118072304461d8e34982352bc9468e3907020dfca138e170eca1d741be86192962387c3a182b50e42308c5aa8331182152c6a57837f06fa0da2a57d28d07020dfca138e1700720e0c11785a90b9e092c71a8e150382186471c876506fe1d7470f8743056a1c841848c10a51b00e494654ad96922d1c1998b54a9570dfc1be836aa95301ec12454a787da176c1e9c04507a5529633980f9096d528e5fe8acf05e2304aa50c8b30d29527e33686949027204c27a549d868a2302a4dc3770dfa227a9e1c209278530265a58c2b067e3022a04c6812811526637e8726a92f16442515495812a07f40d354938ba24a8a36fc6bd0dbd503605f940c8b4b21c42d2416f829605baa48c0430056019497683b0a91f1de4a46c207291705943e588910b1d4e063ba9380a91303040618022a90f4eac1c7548582f61bf418754838aba1292a40c77d282d51fe1058bb6a8fb1b0c0a182e0a8f70d4c11e93f8a8f304fc35e84f2a8ef2044410547588aa18da46fc33f11bd205640a8898a8e749ac011829905cd51c6100817d2731507e100941ea8df0bd409e86bf05c151b66ab86251a5151ae0a98508a8d31bec9c25467840e059aa32c6bd0dc1041e0c481c48207041c08181f6a47748ec836842d2445518e09981c4a8c31de49bdc20726f5517e0c6835b03894fce3bb86fb27e551761bf818d03ed516e0c68326a8b3017c9e7545784264cb29d7c0c9275d4efe11e93bea8ab0b24a005453841a4e9611e832f0e06061c9d2831128a3207c416544f80f6182c126541586be5052a26c20d2749512e3818187103a0c42a24c18d265d511e1758a5aa88b1fec415838ea6c7079c9b18326a83f05ec3818311283e069a96ac1fd0f7a1f5c96a5441812a5102a21c0b9288307f4a1fd251287b1eec06e543b87c611daa1cc123025a008a614cc2901b950de10593e101bd4a9e2ba813f254d50d60218238a867017c0b354318c26093aa17c11303f60692a16c20124a150ae37d8726a8530534171486590ca224aa13c0ff05454e062c793810e49509605c80b717cd075e11e81d6a70b1dd49c2542382ea05cc0969268a7db006409b4863a7da218a434c7df10d150863ec81a6a83f1f5c41248df82f61bf446f81a6a83b1f2c3ed541b8086177496d54198066029aa05d27b11391ece3d98842a7ff17cc9fed27b10754f461bf940a988f4e042c74c438bce0f8a61fc14902e130ee2e7822e986f21e44484c318f764fea610c881111d) (q (ReplayFast.packedGroup 6 0x138c9ba84cd0ec607ac3b493f9007254fc2e79541251e515415692ef0d0a0c9441c883f107649cc459927b0eda3a6c7378e3b1b4a0b64a87476d801a138c9ba876d09b238a23b6c00d0eda35c41f793150b421a526b8cd7d04a635c23b6c00d0eda16043b485830c164a7c12785d70bd2005c2f983e707bd3cb626c8f2c9d67136475953f989c64e1626c8ecaa6eb170c2e0954f1db94d3601780271b054bd6305824ea5df0034aba8ef39de63b0c6c4839f119d49f61068f398efa0e3c969937e9e67175401e844b2add3ba67748dfa9e430fbc6b44f0f84164e1277dc4d51c0d3ba60068e071bc235a426a8df5085a3ba426b8e129dd3170401383ef1da354a41d94de18bba3782734c8472a2938a679686db1d19382e2ee8e2890d321a42344dd389620f2c3c94d99817250da6afc5dd1c4922e693e88b892b303fc154479b8c1618ca338c5d305a208ba300c6d726290036ab5800c89db15f42bf845b0e7a15c2231c04b0bc60f42039c66b26c24aaa006d5571da201cc21495471df610b46e9956d1e663ce42e4955502ae15f42c0857f1b3200acab38e0b2aee3c842608f0f0cd603cc00686970d2a1c6436b85710a5e066c1f39374801b559c70595571da201cc21495471df6366479084c11e1e03cc79c866b005617241cc88b7117a22fc435884109720ed420283e707d60032039c0732ac911863cd88552a1101ceabf8f390b924afc41f88b30ce219acabe807308c21a52006c00d1dd101ceaaa8f390ce219ac2e492bf107221acabe80f3096e04fcabc83991abe15f435e8073057a1a3408984ed1df614d42318601040e22263bc88838b1e4d3437246019a5a15b45c844638afa15cc2c185690ad62ea45cf8959040e1de42c7956925e901ceaaa866b0b924afc41c886b01e612dc35e813f107e22cc42187c72522357c2b992ab0d2e07ec37d877300e61b940b08d9880e705f446588c31052076444f88a700e6118c300840e904f07041b84671aaf23ce42e492bf107e22cc41c8177108655546af85810ae615fc78783a725de39a4a9d866d0f8e17241cc82b7111603c434b869503f605f43388295052614f419f813d1106222440888270fbe51bc02393f8aaf3560cabc8f0eab073ce42e492bf107221ac33584b901e655f2ac0c13f040e1dd4a45400d8b02160c1ef8e33007e088c006557f806255f6ab38e0aaaf7010c3c9479f8f3e20faabcc4c11e4153762d394dcaaef0ab461d5575885a4afaab9c5b1054d54ee2668e0aa8d751ac4214e938afe160c213c0870c2a109a729c679055113be21f953a89db10f47294461857a3a4a22fc4ef09da118422f92a8aae3005c053556f87e60ef2ab6d54708563beaab5c4d71e4155a605d80bd0f25559e26c8f20aacb555c76855638ba64beaab0c31306d5557e2c0857f2a8555762c0857f0b060f741ef85af002e109aaadc31306d1556608d9361a6c21a5aaaad5551d261d6c2be85810ed2555c7688f2109b2130426b8e0b1e1e3ce437780f30b920af429783e72691555e26a8f20aaab3c8426c93369ca715fc2c192e7253254ec6e98e5304ae3ccaaa9c1f103c614940ba5551817e5012aa7c039251d55360949400aa974be408b5549837e02b2aa3c57f0b064b9ca9d8dd308623ccaaa2c0ff260d550e1d392eeaa83173ca00553f8b9e54f61679400aa7715fc2c195398c12107aa9bc6bd027e1dec17e838f105e1f2c43c88c702ce54d627a83ed0dc954ce38a8197064d19c633886fd052954c6370952fa69a163aa96c35d265d54ae3c286f48def1e0437b52f381e219b415b811b25e60a52a94d3fd0be1549e26a8fbaaa4b012c11b55238cc618daa90c4d51fc121ce15485b5049d20264398808aa3f52e4259551d8c1618d2a8dc615084954662c884a0aa2f17740218236aa1301bc2fe9508aa2b176c1f6804507a1544e15f92b9033e22f43e292aaaa231c2c3a1550f8bba50d2a86c5db07da17caa85d2770f2d5426217840ea8d71f1c08d534588620eca998c085010e0c9a946c6d328d53cee2d485a708da0f8478bc0170845386e1bf837d1c353c469d987a51055303e0ff8c0e9e17039c0564eab85b23a52742c0f90ce612e273ed4b71145392641a88cc90170a5440587e4808f088c038804700193836078803102364bcc1494dfd8f4e210a6f6c5a10525378e0cd80ae9baf1e4c3df4dc380fa06fc057476586fe0e043b28db985460a9400985ab045d369e45b86908ecb375ca1395091c2a2b2c11182ad058638343b28e771bd23a146d98e71073200c433580f31c6a4ae471e88b7117a17fc435889b108212dc2eb85e3255a0ed42758e7d08560f9c1ee846d1d011d9670682c3055a375ca8394272a12385456582230eca36ec7628e9d1c6a0e7c33592b91c8622dc2ff889b0bba3b323b2c2ad1596088c1cc87651bfa369c6f6866b1c6a1c846f186970bfe22dc44d85dd1c111d963ae86190eca1d0c1568dc31e1636e471a8e5104aa3ad26dcc0f30cd607840f48db9038a4ae445b88bd10d6210425c92ad0a6210a46e385910ae1370e1568acb0bba1b6c769866b1b863aac71a82551c913b4e34a8e11917249ec2f74e0d855a541ca139509251a384474c8f171e6a36846edc1612689375ea838dd71bb638c479d4dd7a84e542470a837f0eba1dac1be86871da6542c7068dd71e22) (ReplayFast.packedGroup 6 0x80c93653f98b8253e295cc2bf25714fae2e29512a7b7080ca2c53c584124f129e3c02f2ae937ee2e18dfa8def0dfc37b53b386f652da9c2c21702d94dd605f940ea69b061c9ed532384124fea988c15105d14c2619f9484a5e30d84a2b52ef83fe4eca94fc21927d523461cc88d0919f0e6446748378efa20da947c783264538ce4098e329e7f0dac796c371031a0ca26b8c5c31ae10b7e35f82de9e43163c432846a9e2b013c1ef4f09809a07da781c0b908cd3bee2ee8236926724cc2dd4ef383fe08241028a1a9ddb08341028b329daf193c2dd4ec380f6093a756c70b052e0d7419281e505c53aa610983949d4b148c720c6af0de538ee0be8e2a9c5f08040d24e2b8402069a713c1ff2805389617982f1166538863bc94649c330e6c945889b08025452707c66d052538063bc820716a651e26fdc3e926ed37be43584b69bcf19e435a4de590ea230a6d7c77928e1204e08b88131c4a0fa46d785c3076a20ec93d83f50be13786189836e9b97007400980a69b5f00c42774dab877202aa6b6c0292999045e08b85c11c76170c2708e24822f045c409c4d51c5d1806156822e822f045c6f28e2a822f38946b684ef1b96045c70c8dab102638ea08bc5811c4e38941cc8d6d119e20ec93d88430f8e13bc6e580290afa379c16586790c02045c0ab8e2f1bc237ba300cd6d09de38941cc88cf107649ec3008e21033e558c6d746019ada0fbc1fa873f0c024bf26f3cde71c7537be1fb852e9bcf35b42778de702c238726f3ce251ada0fbc2778dcb26920af470e48138732233c41c886b02ee0fbc15b8ddb269205644094de5898238ba6f0cd6d07de0fd430048138ce60a4c25b947d0d86204a6e5c0f301e2372c71586831c31372e2c0857f01d603cc25f8e2a9b5b12fc27443f58bba38741fa8e3b1b57135c71743f587ea0af42774d5f80620ed441c817701e20a4ca3793489aa71eac3e045a1907a4af431343f58bba38bc2ee8e1d07ea557c6b684ef005238ac07985a087eb17742ed8e1d09da37841fa8e268b4305842ee859b0b42376c08d8d5f0f8a136c45e94f91c750fd62ee859b0bae16042c183dd1c3235b41f383f501e205849a48d5e89db04342764d41a4e61ea2691c0430be61f9c11b47d380f609323b6c5cd006e36b23b1c27f015513be0068dab006a13b46f084ef0ba6132c2708e011bea170c79087631c1e1f4c21484471bf617f43b647d389da00346d584ef0ec6383c2708df51e42170c2658e010ba6378401a857f0b064b9c6fd85fd08561db6117839f0596379c11386730fc6210445a8d688ec713846fa8f210b86132c700839f0ba6378461d845b0e7a0b2c31c8de70bf2089c339940b0be119a642083ae89df00342768dab0eda1d6c3b486ef08a6384c6f586db0b82378401a857d0b0215fc2c192e71bf60e742778e0f0ec60cac0e180af00f6379477d8df51e4210ac6918b9519f234ac1d782010356554c41c87d3163e3acc43c813f0cd619a427947639c1e384c3b1875b0afe160c6f787430e4235046a983ff1a6513be7098deb0db617046f0803518760ab427781c305aa557c7008d7d8cd63b4a277c7630eb615f40f181eb0afe15c4057874100f637bc1ca832716d913b66d58035001a1d6c2be81e303d61da42bf84cd037e372c27785cf09c654fc61d845b09da51541568571015e4dd4377952d072a136438c801700f638a45b68d7d1d5a3904754866b0d320e7c1128603116e226c2eb85db25e23a926e5cdab037e00d43b181f10eb615f40f1857f1b9615c426c84e50e860b3c057801d02ea04da6e5c4531b571db46d584d91b953ace11285bf29853a8607f82c9278e5152749c2a7065139b6073929a9c9f04cc0564e3781f219cc4054d9f850a18da3b6c76d09de1db4749800d1b3e16fc7278de11bca08942ff8e070982135c26a8e011c2637d41cf8e369c9f00346cf876d09c613347278e6d09b23c22736c66b09ca3cb2727d3851d26393c1cc85bf044a17fc26c88d11072226c2ee8e2e9caf4ff498a4e378cd64c844684d9f801a383c6cf85c30b823bcc76b4d9f801a1db47078eb31e2a3a4c72b8ea11c6e15fc2c18d9f083e17e42d484e31dae00bca72839f044a226c33994551cd9367e76180271b3d3b0e214800d0eda383c7508ec307663b5c7798ea11e0622a445985d51d663c5401c866b045e0ab477686949e4f19aca7c4f039c6e17cc74b86db1de7139c79f4eed8db63a5a774c66b0d293b0e707883b24f63a8471b85f09d67131c7934e378bba38da750c3e72aba3bb41f48f2709ba3b5a727c4d91c9d397e07f81369c1703e414a4d7daa7e3ae26b8c3ef11691db63b68ee91afa13346b884e3001a4dd476b92ef1d2e20e49398e371b3e543c2ee80431b130fbca704d7d9dd2133400685bf04b235f47058ea92a9e0b3c7818e8328021b6c2ea8ec31b123bcc1f793fe9afb3ba42718259001a16fc7748d71099a07c43b48039251e35f47508ead1d7239cc977866b0db620fc4598695055a0ac4a008e5f0b5603fc17482a69afb3ba42178d7d03e215f42c081e30afe160c0e082cf2802169c2d684d90ad205d41b8930705020a0c00c9311095135f612c800d0eb61da401c928f0dde3acc01c928f03e2078c3b482cf28021364714817505d2293c63893090f2935c6271934c8edb3ba4271934d001a)))) (q (q (ReplayFast.packedGroup 6 0x291c17e8a1ca88f511cac98a74a88f511c17c82f31489511ea238a4eab8304a499955a7852e570419255318d7e0bcca9854b58096569a52dca5b296a0bf417a8a5094b729d451582f114b559fe3ba8f209113082c44455578ef6555a0d0c1fb022606826d6c5531b5959f61ec8050acf717fc96d567985f6304ab3bc33916c959d60ee82e89c1719b4705567389b20712b38c3e929dd2a9655482f3154959be0bd8e2aacdb2bac1798ad8acd758641798926acd31dcc6745667a37647441f491b2accb273c17889a6acc7475c81e8431236959863bd838aacbf10b4861565d85e62adab2dc7790ef63392a98c77b2a6159660618050acaf178c917565595ca0bcc5824d6bab9635aa25ec4bd0a0d594e1068201040e2aa2a39d31128e559468ff91e307de3eeab27c01d05515936ac48c1eac9717941ee5649802e003c9358050ac8f0acc8b85167a356428c15b9166ac8b2c4417e8d0ca4a759149298a4f05fa2492b22c97d139e0bec495564392fa273c34689d0ac830cb41a1834516dd58fe58181fb16f12b3e17e82f9159d58a633c9628ac7b0be4634563b8ef63442acbc2012b2d58e633c92fcac6f01e403b81f6ab6b1af41e095b509e9183e307824cac6b020c0fb56338a425842090d2690242008ab18c2c3065158be2929610ac5b5764ade562b801e005c0575629a45a13a2b13c3ef1ea958963b9858e91830bf44605623802e0f82981c57526064eb23ecc6fb02fa1f62469c68d0ef2234a472c17d11c95886307824a8f4f1e9c45f561f85ea0bf462e561d806a4a6ab0dc35b053e52c2b0cc92b05ea265ab0bc6b30e85585648482f51201584e1e0858f10ca4f4ab08c12f02e556a60ff834307150486090816caa6b0be4ad453d78b6216d432c48c1827e1af4102877b069623049eb882f10f2231ca9a47d9834a1f6498c52a1827a1afc950560f85ee293a1e4c3c925b5566e3ba95998226566a3edd5990fb50a863b0876705425836b0682e6abd31dcc10095e89c6f089c71b560d83ca0ca2b05c6050c6558260c6835b052e0c92b03c7610eb21d0c2b48ed6abd30d44af4559b83f6163c448888f0f961f44acd8164abd31a34469d5e90b1d1c964698724ac0b05e42a54ed78c0a18d2329c6531dad580e14f8324a8fb47dca3e91e6ac03005400f80aeabff065c1b655fd82865552afdd1d3236610c481d55f985d656a2afbc29b05c957d63ac87670d3e1bbaaf9c3a70746140a916c3a70d0616ea3a3c5230de91b9e34184e88797081caee889110f21f2c35e813f09ea51840b283cb0052018a371c6e70e8e1b8a7e6cfcd245a0fbc90555f18a5654aaaf7c7750b0d57b604d8e26abd713640b655e99122223c46388bb0dc21d3498c4e3b840238ea715ce2b0b11579e04d94709c771624447809b0fa238ea430d34d10c24dd29bec207027a4df2431c0bf0286218a623cc4729314d0e17e934290c70f043618862a6f71dd49bd55e58a1a13a2a15c8bb28554a8695086e0abbf026c08995deabc70c4c12555e1812e024c59f55df8c4a06a43ec872aabbb1de42c755db803a006406855d9a5c216229bed37d0b114ad614b92b4abaf13042a555d5828613caae9c48d0c6d4d669ac858e9c574b8471555d18eb21d9c37755cf880e4b6a431c86308d557361a391e2a7b305f49ec55cb85fa0bc464055c9869654eaae3c13d26f5571614b952cab870a5ca9695c183ca0b9aadfc13d05bd56f6100939d86764e72addc3412a7556e61e095b78d7a13d2adac1d308d53f169878fc4ab670d345bd55b1808a54a4a7755af8d7e0bd4372541da83a0592ad6c77d26f556ae92e903f206610ac81b55a9868654eaad3c5e307a9569621583b6ab4703cc25b415382a60ba2ad0c5130de948ce7f1922707d648ca7c5d1611f160fbc8a7559f8b1e03663dd80d8aa4b178ca92559da47a41c42169226862b041418a5421a49241ac2189220838f220441641ab82fa5084a1541a98352071c0d5559b839a0692accc81105bd565ea1692e103554ff698a93fd075d56565858cb505fa33e2ac9ca5105de291aac8d2731df5563e3bd93d6ab1b562c5278c0305ea2b52ac5d58b05f60bbc572558b99020bb459b5589960a0bec675558796f636bc67052b1858e4ac2ac2d1d71f5e0fbc8db53d7840a4f5aab5c0792ad54bb60cb832880cf4bb403355838086530aabfc5dd2a2e1f9e3f385f0aa630e2c72486e498f304fc09e8c78a4af1a34a984fc59fba495c7e24fd39fa63f941f48fcaaafb013c27e83e2862b0c5415455798ee61a3437055778ee655d635f813d255155c63bc956f840e163aab6c00f2ae155ae0d780a6aacf10ac45a55658df6227aaafc7ed109a2112aaed569116d4d0e1029342aaaf08344415555878213d20d0c165039a0682aa9c0ff054d551e07d8136a4230fb41f79210aa774dfc9698836a6871df49a15529a64e018aa89c6db249953e62c884a8a6071c0c98154e58ac215ac25354e1820612faa61c02b2985533621e8f3aa987018ca5bd2ed116952c60c68324a90b21046b85047a08e10ac821547d885a4132a2cc07b0155375e6eb811ca48348ac920842d20e9515e193945b032602baa1bc02b07de010ca8b940f9a82018aa05c66d01e20a52a01c0f11c1d1e661cc87989c6f0e7c71b4ddb8b86376a9ffc2bd29614a9e10392a6a4db) (ReplayFast.packedGroup 6 0xaf46bf8bb98446010c0b093a2957339dc56581ef06fe07841c0838306fa2ee45e382d905e2398455c942702d95c962ee85f0ae4708141048a26adc31de4b7048638c8a218a149c5dd05b217cc452927302ee08e40038292ae4308940368792ae3f0ab4b755493889e524ab8ed3c726ce4e92a0cc0e728315a2e33584b88e4b1a3437e8773051a0bbc392880f103a5a2a614c2012701220605b8c288a071b242814877910221da34ec6ab0d3a16eab8dc62511bd5c661009398ae2f0b2c1925715832e1c541925713842e0e52b54d6a919c9152e384854aa797065c9e5471186c60e52386c70d0e2216eab88c4bb1a494e362e4938cae1f00d405340018af615dc000570d89763462b85c02f2dee21441d9570989823bda32ec65d0edd104e2bd857700ea180c2094d438af615dc2bc85751a860f5c69a53f9857a4fe2b83c7850d921bb2b82c4f91de15c0e03e803301551e6603e80aa881b0f3494587988003212494588551072103400083b2adef15ec2bb96f6ae0313346e256ff899a3c1a9c6c3b5271a5bf633585770af212cab7dc5770af219ac1db938d09655be643896f4881715ec2bb85fd08150f362bd857907995bde037840c876300c41d8938d2de949e693c96f58aee15e407984b4ade701141e756f18b9a11341de56ef8ce60a4ab76c02700c536262ee8043107236249399434add700f42ea822e986f30dc27a47db81de03b407887daaa370e04365876ea863021ca8d5147a28e45341f68f828cf70c6ca1846778cfe19ec3b746758cee19d43b756e983fa0d4c04981a6adcf1c2c19456e584125b8e1a4838c9d1b0824197838c84df02fc1374e899d1a3a240fb56e190662254a0b56df8d8e1b142dd5433871e074c41787cb28655b763c496c4a6bf1e149af86c50d361bba06fc20901bd5b6e35e86e4adb31b24a43c50f0dd9037ea4380deab6f04fcadb5433840650ca9d9c2fd25a114de322837b0aee20bc419882b10f24ecc44f853709e55b5e1689562a6c31724445866d26c15b561ad945aada70f74b2596818bce1dba8e0d68123815b4698e8274809b01341ef56cf84120e32b66d1e123f60fbc7dc53b5a76a0382b65c5a70b5e18ca0d5c1fd06a6024c0d556c98c22107ab63c6070c655b161b08ea891ab1a9c37748018ef6235208fd551281a219c4004119823e000c08c56b38eea33b2a7fc02929fd4ae62e292b8a7d700b49f5465b8cb65acaa4ec77929395a161019684ac730b2cb1c554585925512afbc6cd2bed56fe17a95bea7a719149e9561b8e1e586a0a9c6d302a551261af944888bf15ec22f48698af621a270cc5db1c31374e1cd8dd29017089c4055263ad32498ab61c54503314e6e223939aad83183420f47cf82ce1f3c1c453698b9200c49b48698ad7f04fc62c56bd827a04fc63b56bb852e4d4ab5cc5fd0bfe44c232cc5e508e61962b0bc4510c692da65b49616ad6f3d241f790329e9f3d3c1f48f56a46b0fbc1f59234aa6f0814a9b56b3889a5acab5ac21b06c64cb2b59c5cd1dad5ac6015929cad5f1fb4a8b53a58cd61a5a576cb1115f22bb455e93a5161d38ae1008e2aac0f0cc4b034ae185e62b82b4fc5bf0b8e4882b4bd26902e9019e45a802b00cd383616c8e0ca01301140219008ac7f00c494e446f8ad211bab0bd61716f12d965b28b710676321a713d6972c7d2bc67138af0acdf0bf458d446f8ada5a7c237458b840259ba237c28508de162c2af962f09415a9e3fd9550ac2f0cec6454b65868e0cbc5b2560782f6303a237c2792d4e1224b0b96210b16085406282850502039c23796b12d5e16b435985552c0e0cacb5989c5138e251c71d89bead674d5c50756b1811204bc99c56af825e05b40a281472d5b08a401156178ec21d641ae9616a5430bd462b4b6185ea4a82552caa516c1594e41187ff2aa158feb29963ead430cec6445693868e0cbc5b54aa585fa2a92b32d3571a1558b61979356ab8708f4aa8458b8abe0a1414096a70ada162c2b6962d06ba570ab16c7610eb2585aae1cce52ca658b22c5d6a7050209e414280e70abe5a5c3b087590ece1acc3a1832b06ba570cb10858b26ae5a82ae1d6972b861dec1c64e259c4a5a4c17e8ae2ac335864b3256ab82fa38bab35c2f305fa2b7ab0cd66b05fa586202ec05d02cd5aa663d82f116615a9e22882850c0a5a961158634ad470fac82f562d99962dec646809b2c595a866948ba516622fbc654809b05fa08f480b4b69868e0cbc5b4569f8eb21d9cb4dc6a90ddd570eb4b969b2d3e570c5b6944d1aa95a7e5b09693068e51322c5c833112a162c6aa569bad360e22b4ecc9f047a2f82278c6bd09e15a6e1a38baaad330e8c1d083faad2f594c10281ff155d042608484e896c32d841788ab2ad2b50b447593f6ad27389463e4af595ea0bc46285665acca24eab48cb3b05e2321292bc77924ad54be3bc952f1c415a3e0f281ed011249a2b46c60d08de107ab45c2df039a0c3a9a6c20b2d1523763bb8333269a2374a4c568b812a4e62b44c04b04715a1e19b833916fd59a68cf91a90856468aa4ec77b2cd12f9605c80b717c91f661a887d89c931a343b9820905f252747249464ad0b08140fd8a32ab530be4ad45683841a163a441c7790d7a220ab3cd67915f15a067d883eb2371564eac9968114ea0bec510568185ee0be45155593949e)) (q (ReplayFast.packedGroup 6 0x117c9e94eaf8ad20dc2742c20b2bb9399633682b10525395e9b981189c970fbc72b8d709c6b085c3f74e1ba3b6542c8204de384ca378a701d51f294d374e2368f149b8f128c14284a08a6310c4298842f22fa371c8758dd308524a6470f845d22f618541328f931bc7545442995169ba7095c8924dc7886214c48bf4615810e18541264d8f810211c421045478a8e5b22298c53109c6357626a909a98a33cec23683bd001e0044a5f83e08a6331446e98429085e14c40088c51077a13548c494cd23093146298802d085e10a426a84c91aba35fc628918f0bb617141cd806901e619ac8c480871f3244a402282252cf5186e2e2866b0c364e926aec4d509c2465a298c4c91aba363c29885f9005a10bc214839f01e6378c0228d7f07f231448c485bf0bb6138430a9197225219ac112806d25b5363e26a8f988a63363c26a8f991b8e0f9c26a84e101e610bc2148de3008a465c8c48c51084a108c2ed853108ba0f44a5c968a9bc7371c6e9c3f309aa46126e3c4291afd370e26a91969b1f13246aec4d5231d31461fc919290ef14b40b945e1843205240ba45df84120d1c04993b48a6704f4a6d95be834f05ec19f81a688231e24b894373a95a5904b438b6280670dcc01996eb13250dce1b98e6508220b0c75744118bbe10447918e3504aa392a208c4110bbe14cc019899308ae00cc4c985cd06e639941bf83810c7218dc2da82ab050a54122efcdc70bbe3c8ca5982531c95177e2088f2906e6399470a8f050066264c9f584e31c0514ce3ae837f0ed60df42b686f125ae2db21b9c0331326138c1b9828b05aa104601984e113250dce1568acb03de07cc0f081e905a20b3c7948e031d1219b407882d91c1e05dc45b93f91e3900ce56581ef03e607840f4839900663c8ca598e4b06e600bc03684111c0614cc15685df1cca03c47448bb91b1d177e20883a90bbd14ce20883a90a6639942efd5071c2a13a2299c0331e460c2c75794b31c960c242088e0306e6022c1bf81e103d23abc0e28ec488230dcc0198f232966392ca9f82531d5d0dce0198f232966392c1d48acb03de0dfc0f9875d03c207a41c0876b0eca39941b98eaf06121044aa78e890de20b6496b8c50882300cc79194b31c960ea43b28e6506e63abc1848acb03de0dfc0f981e103d20e047018e8902e20b6456c81611b1d0dce0198f231c36371a185c7412955011e156956280670c2c0238e4b00663ca42e982551d5e0b4497d430b808e392c12b8dc6808f011c7578e3504b2371a023c0331e520dfc1be873f05a20daa019c5c707320dfc1c083830066392ca638ef50bfa10ac71a8dc7005e23440378839108620fc94887c711661044a8480471c060c2c15682b7057e399475782a50b6a578a185c86b0bfa2b2c1118d5d06e608c47328e151e0a19ac07984b7274a14cc6e9889b0d2a046c35e95b70e3e177ca62423182ee088c33680f111361e4c1188e0e808f2b2c11194271cca19b4b9a4033808e5cdc21484310856371c77a80331b85011e2ff85c71aba2b2c1b98e030616234402397331cc90c2e70185ff0b8e0ea41cc8d5d15960dcc6e38765006a399433680f1056e011c956842b1bc63bd4782830b0f7e222c0cd939a8617088c0bb886b11365bbc14a8e85294a178c2f0830b277621dc9e44047856e03c433680310732088c41c8843107e05dc44d87c7008e22cc70782950bbe222c08d86950d2e05ec18581fb2aed378e33680350bfe171c1cc8acb044610a42158ef500fa1504210846d1dc6178c44d87bf1bc6222ab9bd7331cca19b42e39737257e00ac6c757378bfe171c1cc8acb044620e4b9ac89b0bba3c72b99c3a904ae1d92b98d40905555cbe04d8c0e861b05ec18654af8cd603cca5741cb8a020f92070cd6b166d036e06d81cb01c15cb61bc813d0fbd5cae0f2832498431ddc0be8c0e8a7f0ffc2c78c210a7d5ca61fb8476ac071c3cb01567f8c8a59fab93c09b0c4a098ab1ac5c307de53a2a85c257227553c6904825722891c9619c8724a9d7092403f9634a9931aa437954078d961bd29d1c9bf004524be49780229db33b64b078b1e9db30be417e8ad09d9b03e4b774ebfa0e21b6c83a4e9d8c1210923d9cafb18aa0bb460a409d8f660272652c349065e329273bc5c70b8617249274e618c4a3562721c29905c537c6a0381c49b77147c3794d7f807a17541de4ab9aa1608da55bc7770ee60c024c9cacb157239847668d7f1cee177402182d904721fac4038ab713260a3c14880f10cda37c4aa78ed89327264c73b8ab91cc20ab415895631db12ade4c98e351c862b2c76685dd1572398473b82d91afe010c11c87eb100e4e8c1848e9d2dae3b641588e0e93272b2c76685dd1572398473b82d91afe010c11c87ed156e088c6dd94f129d6264c9d187a1073a3afc11e94c91c854e8e5658ecd0bba2ae47308e7705b235fc021823924e622940788df12a9e3b6436d85c10bdd264e6dd94eb29e22b2c76685dd1572398473b82d91afe010c11c87ed04460dfc3ae83810ed6264c3d080f11be2553c76c86ef0db63142762c2b3033e2d1a55ccec51ced2ade565837f07020e0c1be8e7715723b1473082d917760cbc74e8ab7059e07041b44ab79afe39dc0f781e107020e0c6f8816d02c22ada762cacb06fe0e046ef87652a0e509c76294eb1db237c41cf80f3005a) (q (ReplayFast.packedGroup 6 0xe944a391c5247226fc8884947ad320b5c4a3866892c70a5c17282e30ebe5caa4a3c9d308a2251c1d083a31d1a2734b4f9567107249cc4b18ec5a01a096487f4963aa1e595ca1a466987463f3c4b18fdd1eee170c2ed804b047219a43f64963874a258c7ea44f193865a644cc84f11d8a3eaa4b1c42b12c63f7a762c5ad1eee0b647cc945505964d1a278d69909e226624e7c429003e0e8400a83a5139d13c627889638cc6258a746c3a1074e0b4416784e893a316dc21486632d4913c6b4c84f113b1273e3ce923a939b474c9249117137f36246b844f1ad32271c13d8283050a02a448789bf13a6082424989d70efa163c93e93571126226417982f1069218ec41a84f0937f007c00a83a50852025c05589bf20d9271e1d089c323665a644e380a9050627624e3d6990b5a0e844e3892d02e6553416789cc938f0bc417e8999138e276a4e6d5cd1291271e365952b13b12716365952a938716b400a822e9383171cab349bf885641824dec9672792277a4d5d4b700c925f62f1968892c716b42db9616928f007c00a80e7109f114c05544f1803e16dc12684f12d9d1b7e37786438ebe1d0a278c2091d1a0d1c27893fb12e62584a0a893e89e30e841d1802704b2094c8a7916122aa170c47143f18416163c446885f1122231c43c884f078256d4adc86df09e2050478183f10c7e190c2e484af2b9d24ae4d4928d14091f7e04993fa8a970a04054450586f20dec4af40a9815227443ef94ad12c625f44e08505138e24ac4a382010a96008400d801f002a1624446885f26ea4e8c24b89cc92fb5a1c2a5492b8a9624acb4389c0925702a44e894ad125624344d5492ba95a258c05489d10ab62714010801b003e0054430856f2745243600f85b7049a50523efc5551389152e05489d100360054010801f0a9615a49d1454b81522744a568963121a02dc28289c704161624449863b0ada251c04a80dc8a2b0e941d3854a8a0b02a42af89d08393082c06e40a9839202a44a3856b0c4a26fa0e4c5150e3207243ef89c7137e1dd4054894727be26f44e7888f138622ec086812b02661c9c391892b12fa590c15d8504939f0724af789c6938707244e389cd0eea02a44a393df295a258c1d083a7111a223c42f88bb26ea1c9c39189c106561a1c9da84e903ce077cb3949bd811626f4073890c937b07244e38775295a258c4cbc0b71143082ca1e858e8fbf02a44a38557138914f609481c483af0cf40eb4515815252fa282d58129b6270a0e4c0a90ac2251a054d3df295a258c1bd80a90a2a273ca6687732a265c1c4e381c90a0a22c440f947a8a0b15ecb8941c9ae0e271c29e81fb125607244e1814b0a09072629e81c92e3214544e787730152544ca56896306f64f7ca6683a7074a26ac9e589c50aee228443c9707138e56e44de453dae324f7c1d383a513564f2c4e2817d0a2a273c3b994cd295a258c1bd80a92a2615dc45188290a7a4ec443387532e0e271cb7787df132e3b144e1499782720e8c1d3928d0a0a265c09e892aae3302a4b8389c72e2711ec4e053df874a0e9c37e93deae0f02a4a898515139e1dcca6694ad12c60dec1d283a70aea08042c7888d112a228ca4d93deaa2752b44b18645139a11f44e0451581525bbc28a89c70eea544c4e294db138652b44b1837b11ca04fc0a1892b132e149c365952b13995bbea568963016e02fc486847f1381544e2a980a88a2b1574054c0a90a2a544cb43c48b1399544e4e382010eea26fca568963074a0e9c4e0858f111a223c42f87d111764dd4a0689c5279626ac0d3842f284d145605489c704021dd44df819b0e320e941d3890d0b1e15c444793cb0fa2542c4d5449fa79615c2054c9cd090e27044df819b003e005424f890d01520254a8983ff0a9a2712282c3a3074e1454282567b874a0e9c4d693cb13a959061d183a7027a04fcb12c9a32be74a344ff557783b60e52a9fca150ef2283aa6dc50f29b50d961098365265952b613b94acaa3f250c946894eaa270e942c89060aa23052c282550b812a069aa6dc6c92be553361d183a70d7e1af44cb928d1385531631d947ea97f15ac4a354b984b251faa56c27b139952ae2919698a8cb1b2428995f2937b12344de5427867e52629e4c65727914f7e4d586fb279627129e4c3a3074a033c23b53b587460e943268476a6e708f49b952d38efa52049698e8ca6e751fc9ef9550a4c3033c93052dd8b925c720d2c17b04021de49d68891111a223c463881d0fa24b0c0d282af056e519296dc5172e0d20561039625102a56fa8cbc20f28b9463e39c87330edd4626103820d160946160bd833b01365c62894cf2f0862373a84dc33329313bf6218842d1df923563bf88d498a310ec6284f238eea3c8a79dc6050c0e1dba794c13d05ea519a791c0bf1e4319147904f1d868e28fa771c85f27a5229e4538ee305e20bb460f44bd8d9212f2352c7670eb21bd234dc69b0d4a16ea782d51324913bd63c494069dc72b541758b0495cb1e0ca8848a798062b9417b8c5c8e030934124861306491bfeaa786f28893112496e463180620eca29dc5c90b864762283c66d0529119601784378b861774768443585a60b4485943c9888a18c205ec14b0d92146c28340bb87fe05f4453809b0a761d3c37f8701086a068c21b84b108d211942e38031017602f41e44ec586f6) (ReplayFast.packedGroup 6 0xde405981df03da03143d28509123a061c3ab93db13720d6c4e8405d827a23f410383970a7e4dd41ff81cf030206144b8846708d252b41e183c50ea20bc4170805d1571015e10393470b0a13ac297805713f2120c50a40578eea163c44c8835111a217c9ba8971295a285424e96e512390016002800b8f962244ab84005840e17b43ba96990b0a0ab41cb83a107460e941d38057251a10cc11b8133268e14bc2b5855707ce163c448888d118e21fc00286b90d761af447c89e113fa002c371868b0276519c0b2802903a21efc3e1928b113620fc20183b507a6482a0e8c11d255606049c5400b87460e9c94686bd13c21d3410387750b1e223c45d86d90c4a1c8a002c2070eea163c44888c710f20e8c1d3928d07420e9437281d1000a002c11188fb11f223dc09f95812b6e519c08e87bf0f864a2c41f9515119e0ffc88341d18eea081c2c78891118e1b8434586890dca223443f8879072e07443a785d90276519c0b2802903aa51e44f089fd271614e40778403272a04720eac0290bb203cc95587bf251621ac44d84b70c7e5454adb413b872e073409f813b13c227f49c593b1096e100c2d241d18eea081c2c78891118e1b94370888d10fe21e444a857503a2186c203816703aa04fc204461b840e1dd42c7888d0aea0594ac081d5081355944fe41d1a8f227f437d938b03a2228a203c0290d12224443c8895072e0e841d280f325561efc3e1928b10d620fcb4584b7119e1becadb88a3008a545475e84070f2508de10387750b0a0e5c478951f129e04fca338165005213c429783e70b1e22444468879118e217cadb9479046e1b8437285db008a03cc34592ab0f7e4a2c435889b0f26225cb4584092ad218fc234443385fa02a4219850785062552219c56b05025b143ab83610426007c00a80ab05d20794a31405780ae0bd4b0c81838506269202bc2070eea15d41cb83a3074e163c448888d118e015c43f8f2902ce250c47a8139039a075409f813b0ad6155c4cf899b1342142437d93b127161adc44f8403046e1b8437285d9096e1a2c2d24057840e1dd42ba82ad072e204402b8237030604f435f95bf2b5e51bc0b286e1044e03c42e085dd008600a495587bf24e605dc44d858f1df6141c44686412935060e3ba8057046e21e410382ad072e250c47a856b0aae163c4cd89a1111e216c0c180f3005204743df87c30f8a21ac41f88bd096e56dc71096db0bb637ec345861b1c3210ca11bc66f0d121b820c1c2070eea163c446887f09e20e8c1d283a702ca560409c81cd133e4ec4286850907fe26643b3899d00be11dc062890880af204443c84f1040e0ab41d083a3074e51e402b8165027a250c4cf81330a1a42fc86383eb1331015e27882070eea15d41cb80290b1e223444c823701de04743df81770306202c0c381850a0e23d44cf87930a1a015c4cc45078d7e56fc28386e083070e5c1d283a72796155c4a288f11286060cabd946e846f21fc01483a5074e4e2c40593cb0aae2514a8f894329361b94adf972d28de09ac2ec80f1008208dc08e87c50fd9202e27883a107460e9c4fe89a10a1a56bc4ea83ed07de48322f6d699055a0e841d183a7127a286410387791256163c448888d11321f2c43c8811118e20d46f7895b129604cc2ab9347141a17b44b9928d0a1a26a44ee82f52b7e3ca4ad7880b2dde05949b083ed241917b64ad8133268e0ab40c389bb06b617b45029479101626a4717c29705a9202e4958779040e0bd479495af2dde059401485c100e517b60c381810ef20e5c1d083a3074a0e9c946850d1352277417a95bf1e5256bc2f685eb2dde19b440583ed07de100c9054def874a0e9c6f7817d02f628349e589ba9bdf24f41038a190ef2163c44c88351122231c40887cb111a5a6415683a107460e9c717810d021e4d1c4b984eb251a14344d489dd05ea56fc79495af0bda5bbc33683ed07de1a5c9068def116d25ce49e892b1432081c2c285750a5e58044b993b3295958061bd87a5016e02fcb004e2f840e1de42c7888f0fa222443e5892b02ca38bc17a832b135213c426c82d5052e0cec4dd492b87460e9c09f813d12554a9e05c92a6addf1de41d183a70dc2388435f892aaa3f0e8c1d386bd0d7e547a73ec6451cf95a6626b84f0ad130d249ab568793fa4a344d0538198524e041038920acaf52b44915643850e2462b00c91f090a27eaae7c429015557363be8777142530861a58c20ab6b12842559567818a11daaa6c6fd0df626caa89c37506f652b44b654cd87824f4aa5fc9f5279225b24dec0b9016e26f2a5bc56b12a551462b58956a7bf10b48fc49ef8f123aa24a5c94b0ad615b44f7494b929615a44ad53a3891611f448c809513c94b861ff9280a4770d1cb30521586ea0dec8b0d4ad12b945661d183a72a214556a289308981f024c60746b58b7216b41d083a50d6a1cf42b496010cd22602402c5c90cda2014766514f8d960b92888d2911fab20e49e34fcf90a25422781c9e10782277a746c37906ea0bfa4e8c3952c31273e3f588071d99036610580d90b11251e05c894713064f244ae4669a47619a490a842f20ad2736b5592e12759271e3ba88e4928f02dc05f8907090a260a334c42b08624182278c3a107463f144e389c309e219a400f85b7074a3a344e88963139e093c215915904aa47ca334c2d70cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x26f405c80950b1a186ca9785ed1105186e0b080da8bdb1704a718896826f04fc29c84b709d600142aa8021002a485409b89410c36261c2f689070b4a26242978779128e239230dc4b70a7200540108137128204fc0fd85a509d617b429789891c021de44799215000a1c641cb84851306186ca47952f1106044408785550cd617044c386972aba239230dc28124a517b635a93468b4b157c00245398ada0012284c34d2bcd12de2d680150c01100e0fd820312050fc632283d3931e122c4c140998a4a13c2002c9c3000a0264059c52109e1026604c83d32d120f4c0028099003e16dca5680a9042e0a0c201839501661d5412683f10aae5b54aa68775282e223440e896f136e28240c3833d27dd0fc600f85b7049a1dd41f89417064e223c4aa817908671f44b74440381520a0ca56836106aa0fc64aa896f136e08f4b4a43d381320f4c105820d0a96247a1e9c4b7000a0f4c4ad820f14320e2c50286bd013204bc1f884032aad0fc61e9895b000a0e2c5028a1901320fc4343952f000a083c50c812f08070bcc3f789a887e30f4c4ad80991432001409785ad003e16dc1d08015074a252c2b5863924fa10cc36d891f0156490404b9065085641721e9c09907a6285c14180a9068e54ea1e9c09914321de4002962f13ba0e2c502812f080610cc48f84b705e626a450b83d300b601541f893b503be1fba1f8c9dd123e1de447f839713f6128c1f88553141912de054849f8506285a219ca19042a1fbc4d482f30a95100e3bc89dd0db6285c14180a905e626a40a4840326aa0f4a201c3a107464c3c1f783ed09ae484a1e9c5df123d0f163229612830b0bcc400409989e202644a98a1306a606121e1c28701510616002852513ae02644a98a11025e06141e28a0f050602a40ff953107850f1610a8217015224644a98a130ee60e941d383c5136a4f2c503817d181d0f1648c80a90ee605ec607418592a6284c3b9838b13fe04bc50783d3136a06140bd83c487a70a0c0548953074a0e9c9e58a0702fa303c1428918871714448ac418594261dcc4a989b5067e0a0c054838b13ea05ec37e83a30782061436d836d23410f1614180a9042a303c48c438ba792122c9d1896d278a24620c2ca0f050602a44da818507161b8417983c38fde268a1c5c1851196230c43d881d2b7257f4187813913460a2c1714099941e0f0c2b58557140e279450984090c4a122c4fa83ff11ba10cc1ad89b4800b001404c805712a60e2c2ab8a0687170264002805712a6284c5088773126e283c1e283d313ca100c203849f06560e2c41686252855127e20389e50812122c4fa83ff0867279450985ad0b6e0e9431c8625069247da204c919034e2794a098a12880f0a0c0544403840a080cb2180a887a7001402b8099296d0f1617e83c3815207563c696c4830b0e8c1d386bd0d7e58920c0c3a107460e947e64099800a026402b8a128133001404c8181126e28444f281d512320f0c4b6847f13ea02fc32281848787075448c823784fe283a0ead641034e0614507847d13ea19144b694ad06960bf4ac7805f091e275a0c2c1850ee607ecb20951307460e9c2bb86fb02fa0764aba88a313461af4af941a7817202dca5f41858aa6281a0c0c4f10132142c28e855d0042006c00f801513d624bc4e989e10ee607ec2bc813f0d7a2304a5680a912ce0dec97b8355135e1bf40bd8e7d13be121c4f34099800a026209dc5910cd1026602b8a110ee624dc0fd819b00ae0e9c1d284290ae24f2c4da809b2e35015e2c884f0800b0e941d38585000a066c09d8429093e04ec02b85ed000a1dd4100858f111e22ec3e8888d103a066c0c080a9069657249a189b90dfa069c984935d270223a404c93fe830310a40cd85850ae2060419582010eea0e941d393b701361be4b02939883031dd4100858f111e22ec3e88181050626da0c0c33f034e509c30c92588277015c2f680050eea08042c7888d103a5a641d283a702760604a5680a9030a259c4f193cb28f626ba0c2c7750402163c446881d0aa6282c4b58185021a0754a3d89b283ab0d540e889a1102a0a2c16a41d186aa38ba0c2c7750402163c44787d111221f2c1d183a7030a26cc0e881652b0204f4b4341d186aa0bd44b189a0830b0cfc9ad4181ab920bf44f58553141504ee3ba82010b1e226441a813b25de02a209dc17d0eea08042c7888f0fa25ba414180b38502246a02bc5ed000a008400d801f002a015c4978553126a02cc480801b002a008400f892f092e24e2059c7750402163c447805d8fa205f4b7440578eea08042c7888f0fa2066c2c283a5074e10a402b89012a16127c494405780ae24c4245893880af1dd4100858f111e22ec3e8888d10fe217c1d283a725c224d49e58929034e509c2178939281a09fc49140058bda1dd4b4c80210036007c00a8005124204cc9a3856b0aae24bc49a86fb00ae24c41ff8587111a217c9ba89231272017413f890080bb1dd42c3888f10b6499202bc057090624e202bd3c912460dec49d85850aea0e8c1d283a70a5e4a342c38927111a224c35f863b113e18f423b80b3018a2404105809701b900162f687752d3215d41d183a7040e00144ab8133268e15ac2ab858f13d6282c448888d0df61f2c408885f00ae280c946850d134e276c02e89f902764ed450a413b87460e9c94689a7027a) (ReplayFast.packedGroup 6 0x282c9ba88650b1108de2c282372a7e002c024891d013252b44b880b7030a24ec23e89eb0906276c02f8287812e036211bc00b030a24ec024891d0406163c00588930c7608dc4fc800b013252b44b881851276012448e8203142a11f44f5827f812e4fea11bc8930c76223442f800b013252b44b881851276012448e8203000a1554505937513d64fec049945083a3157c508404980161694508800b030a24ec103828101521df4b418049267d069608996aa830b002c00285551416157c5088099295a02a44b88217251e293c2b6846712ae26e4100817d069a1c0c11e8c050b11026600580050abe28443be9683113220d4106838d0093002c00283470ada255a005c09907161694024800b000a061448a820b1d0a224c31d81d110020be44c2856d03490746a5680a912d20d943ef894e830b061400585a5009202641c580050aaa27f43bc82150fde0434095812f129e2614100817d26b254d4195932d0151061600580990716267c2d28049000a06140548217046d02ee4cc805f121102662d2804907460e9c05d928d01320a0c0e842378b5a00549968363045d026604c83a3074e02ec94685a5009200142b484ab05020746054961924f9026604c80bb801602ec50041818b8637ec2ed93208177169402485b70b66002c2d685b91266081c002855513fa1de4278852f0ada15a42c7894f13c222340be885f093a120c48a89f101720ffc29f874f08d10126005800507460e9c4ff928d0716268c49b8049141e02ec10283c28177122c4fa82f5027a155450385772a2602ec13f896d017e1e940be818712a624344da40bb905615b44a98287247602a2024c38b126e0e8c1d3928d13460bd409e8555140e246410180490f924f6c4eb80998a1a13c2024c919034e15dca89880f0f4a012416f8187051651244da400b800a002c05d81810abe246404c8555140e0744278801f0b6e15b42b4895313ca525c04d817d03fa4f249da896d049a079c9fd87b70fa25254195833b263e26d20e8c919003e00541d285250906123c4fa89e507fe025c055906081330014005855f0302074404c89d683a300142af80bb07ce15a42554181800a15a43bc8181282e224c31d820b001600142aa87190ada06940e883d3129608dc04b94ad27f624fa1e9c20b012654d41a693fb295a36bc4b541d1841626044c38941012e043c9fd9160834b1de4a0b8899106a1acc947812f01524b4c96882f3289a0cac1a382d5128a0a5c4a141818ef202ec00580050aaa245c2b6856912062444087850901524a3c48340bb80160264002855f0176275c05d80050aaa157c5038a0f091627d41e0849703020ffc4f240bb801600140e884030176069411b856d128108de3bc9683113220d410682f9071d06963bc9683113220d42aa81a52b52261a0d2c7792d0654d40d2895d2792260c11b83ff131e125c4c041a5841a1de41e283d281771de400582150d7a00142aa94ad0152119c088856d0176261c4a0897712ba0fc498140bb82221de435e8579034a25444a2893f030e1c0c19a823d0622207c458863d0c8a02ec4a641a58ef2080429b81a512d60f144f9847f230a278a0d2c337034914de10089b312c20f144d8847f0a1226ba233c3592659100e0e88779013215544bf89d50ada2524284856913a508de446885f112221e420141d18ef215541d083a70d6615b4947812f08de02a4274820d2d0615a42928891111a21e442f80bb03a208dc087894d12920ffc201d5b90782074c233423781761de44ea89f3078a25ac13d8a0883a302ec3bc89df13a60f144b3827b13cd043e1a38e3a81770e8c1d29566801700142aa80210036007c00a83a3074a12dc29c800b124a24d449081d110be21fc2d289370402043c44787d110b608dc23783cb125e02ecab38930817723bc1cb80ba879715a400242379242240404989010aaa24d4490810f112618ec1008daf27f60d1cb2b41d1800a2234087855f126d043e3bc93ac801714e40028555001625440fd810f111a15542af95dd140d043e00285550a72002c4a884b710ea51e42aa810f0abe281a087c5550e32043c17e80a9026f0a0c504410f8ef207ec09f948b2a5e220c087968b0b8221ac45b93a48093254ca89891902fa069c3d2400b8016001409f85390af2012409b80a90abe05e61418a0e826f100c1ba855f0ad2254c48c89e502fa069c3ee87d1068e5252024c4f10016001409b813f0d7a13ac0bc854b0ef608142af852f090a27d411b896d0a6e0e3a005c005026e04fc25b86bd09d61c642c28779040e012406984f10a5e0f9c005817902ce57744488879118e51e4adb86e10dca12bc02285c10bda1a5c45e87af079505e617e96b5015101262c281370a7212dc275800500920f9c29784f08093012426c84f082230ddc1bd89608093081c09f85792bba01244488811111a240c08881790f4a02e405b894d279224fa0bcc179030e2514a9695c5051656fc4a1411186ea0deca56893e8093081c35995dd112221e4a3c84b1095e22643bc813f0af205f402488e52e5a0dd41bb837b295a02a44b081d112bd012610386b32bba224443c95b70ad21de438c858d11da2444024961505fa02a40e89185121501260248207027e0e5ca47952f110604442e085ed2aba1a5a2c6c2072bba224443c95b70092224c31d87790e32)) (q (ReplayFast.packedGroup 6 0x268a054c341004208140d387cb105e02641c44057802a2694010801b0132015c48d820300be4f6c3e6863b24ce25bc9e4927f13ed015e1408409015100860028021015213c414185271271008627880050a4e007c04c892500ae56ec49b401b87e2006a00fc3f1003e006e4ec84f1050602a400d859113ad007e00f810f0041007e198801f295a0264278827b142e0d24a9d8591141d0cc604c83a3074200148d691b50bb60e9c8d882ad0dae1c6435491b90cd617047088690803f007c2db824d01320e841d191ad236a44bc24f8397021a11a404c83a1002a43c41d191ad0bb60e9c8d883a5235e39e473a83f1000a1b5c4cc85f512ca2294133928b108a0a0c14281430152243c11e8331041259ec496853528390e5e0028099074244bc1d291af00ea0e8c8d690f10096088c8da85db074e46c436b8397214a03cc28385f5114a1e4c0148fa28a0f0e8404c83a30a0b46b423491b4893f02641d083a3235a46d41f889d908d30fb47d141a781324f3a059d5ad0a3e2622010c09907420e8c09b8fa2802b02cc278833108d20a1400a80050036147c48c401b813249f200ac09904123ce400286cb07460e9c946849f0132008400d801f074200541d183a5034e121c24980ab0cc656ac49789d31e06017c7d241a78132001449b81a713ae235402f95cd01bd127e00286cb0132007c1d08015074a127c24780ab13ca198cad54469816610261988939040a026402b8f39141d04de7d283e91f59043e04c83a301770fac1f791bc816700148a780a9000a1b2c00a80050f124c5c37740998a0a0264059810f01760d2450793570a0902ee05d8005026e24f2087c285021e02cc04c8505003e00542048a13123e0834969934113760cac1a3834112b626440c6820f0252213c0e24409816614141a4840926ae2462204c005074e043c05e8505013202ccae684692dca20cc44a8867290227fc204847d13ea0f049e9827b12d9043e05980990a0a02ec49b9689127902ce04c85050176008400d801f002a043c28384870166240449e89310172124ca09892e8a0f043c23483e7290614141c28506821f02ec05985288133157c08780050a0a11a405d83a701321454480891b123202f423e820d0efa245448983c504f6241228ac0bb0a2a14a614289388a2b0a1400283a7017a026423f850508d2283c4fb8279140208343be83c512dd0266087850508d202ec00283a70a2a24e4507891b017a09e4106877d140225bc9a083c5068e0cbc4fb8955013226da28ac10f050a141405d801f002a240448c80ab041a4d04195834706820cbc481890712160634107853c821f13c402b85050412043c28a8a0f26820d1c2b789548a2b015c28282090176007c2db827b049a14a449b92d3268224a41a38536821f015c282820901a611a41f385b7021e279c4f2934125a60cac25189af276a1c2c9b1410f80ae034c282846907ce02ec00f85b7095609ec251824d276a079c28a8529126e24d4969810f125214dea0a89208a53149c002450988ee12a2283d3c9051114161988407017624e2234c0bb07e224b4198c005026f149c27840bb80ae02ec2a581370662081417b898908d225da198c0bb000a141436586af05020cc42838a0e8663141409b80a9040e001435786cb0a0e26dc28480050d961abc28389b70ada255419893408a13285c19993408a0f1e1437745058176141c05482f10a09141e14080ba88d30cbc9a040bb81760fc6a55800484a31dfcb4d40bb81764f2413d94f909e1060e158880482230fbc8a940bb800a02ec36581370b7200848a782a905961bbc3c48785051102ee00f81370b6e09442dc802107420e8c15580bb0152060c1f8890b121e241411e811108d20b6487083eb21c511a61d083a3224e0fac89243f1826e02ec054818305da001401085b90556005400f846912ba2594b6e805f127e029c1f84469826e02ec054818305da001401085b90556007c2db8251002a11a402f89ad12fe5b744a480a7047a024c80a82d9200111a60028789003e16dc128811108d25b1411e897688d3007c00a80a7047a25141f8c0931e860b647a341119efa0b647b840bb826e04441788995017624244af83f1110e081400287b50c76224ca4089a328ca267c2bc813f0f4a061c0bd89a10aa2250a09bc13705e20bdc23489750a0e2424284895f00ae268c3be85290176505c3dd88868a533a94002450984f62692283c13705e211a4282c285134911a600284691385127e3c385290de9125e1ba817d1e2111a614b914e87e3257c05b80bf1212267424589a4826f0014a5680a90f1211a41ca821b07e204dc24b82831235125e05b828312dd0fc600281798f120e540ee849c826f52b405483f1000a1e242018469074e0e949e592f70a0e141424b813d02f20e9c1d293cb093e271c09b4497892e268a24ec6cb05d1125e00289a91342271ca6d813f133d11a605485ad002a0d541174467816e4f04b74440386ae3aa21f8c00501521e24a56801f0b6e1c2c1ac839503b6093419343d3842e119a1e5c02b13550f0e04b947e871705f41a3972e846f49049a5921b085e41720e8c57b1cf906161058e85012e30c204cd3c912190126a1e858880174a24a864005800a002c0e8800b00920f2c4f540498016012448e823713f20264a568971030a24ec10180050aaa) (q (ReplayFast.packedGroup 6 0x1b0c5a984f687eb38cc00683bd1b4a17041fa84ef02e223dc6be84ec91ef19b416c940325264fe246ec90710260ef40b8875b0afa078c3b4857f072a5b141b18283059e0b0c2b8800d0dde13bc7198429121e2cdc47b816111ba35d426a88f51b05243e1de8e290db613546d289bf1db9241e40983bd03e21d6c3b4890705061bbc174958c921736241da4907877a1d6c3b486ef102607c43b482e915ad23fe6d28edd1e3603cc6ed481383e2078c47f9336877b00341de881303ea07c40f181eb09ae364c4678d891d1121ceb0185ba8b431f4c2d492fa8b0719ac75941818cd60602276c5810afe35d4aa18d8c888b15ac1b843bd89ae1384765417182e2241c74d83bd1ce60afc27743bd82e215fc2c084ed1cba550c74389071d3619ac1cf82ad0b0600341fa85c10b4221cc97d8db7121638fc11283bd1d2e111474196eb0c0639ec44d8fd4877b05c44838e9b0b820fd42bf858109da3974aa18e870cd60e7c7598839114a234473d844b007a0ef426a83e71c5217ca485c313045e0dac0088277049121ce0b8857f0b0213b472e95431d0e241c74d971f1cf61d0474b85a1001a0fd4335839f055a4bec6db88d110723acc71f8313045e004400988728b43241c0b88e9b09da397448587411d2e1c642d4800d07ea15fc2c095431d0e19ac1cf84ef0baa39ec2d08429255a20e47598e3f06264acc486c01d049d16862e0857f0b06107c74185fd08561684956490b8b5200340b884ef0b9e175474b8e7b1216070c2b581711b6e39ec74b89071d3600342e083f50ed21d6c377857f0b0213b472e95431d0e19ac1cf8583083e56ac74193c70bfa21043f189ed0d1a27a2485c3f502e215fc2c084ed1cba550c74389071d3619ac1cf82ad0afa15c421492ad10723acc6f08e3e9213135c37a44ed89da0adc0b881f503e2078c0f58e9b09ae3a22483c4d702e224160fa81f103c607ac74444ed82e213b46f54903801e4fb2480ca1f05d6288247fc4d902e905c671984ef057a003415681712dd63b7447e8da482e31da40f882e909de0abc276800d0eb6078c26b81710dea317c1ca84e10e7e58e46ba8e6311fb362446748fb8d5e08ba47cc2b726c923de74d88f71c2523d6956883902ee03c447a48f782c2369247ac66d2806172495688e5107e0bd4a5048f391e600c40158d6891e737d40148d8291e30b6476648ef85da316a46ec1f503e2078c0f588dc91db170c9fe48e98062395a472d2ad006251aa46ece891b26058470348d585e231b2465ced9199a2bec17d8c14918709ec59f48c18b6a16ac31a48a3801e540a44fc0b9280914a636195d4874f0e9cad382e70eaa14a232ec6610cb918be315862f0f851ab616897168d3f1ab434f85ba8017002ca53489d857a0584a574197832e1c54a9983250c2a22bc9e5489784da1d3c9f748878c4a3c3a43dc093287d21a60be942e90cb07f404993bc90a704f409f85f6909f08f4b29947a90474e3c9fd4815809e3c22407c093278514f6b0482970d6a14f2405c0b90412025c9f883ff01ba1d24a0887b4900b083c99c81c4819b03340114763868e4d5a245c07b289e1d8ca8e444380fa00dc22180ab0b9a18242458634897303cc25c47098e121d0a3efcbb11826305c5fd886318311f766688bd118b6218c66c47cf967a2d5c5ba886316ed1c1e28887068d371bec44f888d24a117deaaf897c8beb17dc2cd85f48bcb1794b4043d587aa214ca924005800a1a6a34ec0050d391c36002870c8f9b00146f847c9800a4d7a3e1c0052dbd1d4600293d48e9b0014b4b4745800a5a3a395c0052d591ca600296488e470014a394121800a0482329c0050ca51c4600294888e070014a1c46e3800a4c4a36cc00528451aee00293508d73001499a40b1800a02c235ac00524d519fe00292688047001401145bb800a16ea222c4452a71150e33f8543097d1a2e10287ce8d131b2428b952a8b4b08042d2459f8b56167a199c777066519be3bb909a8c8310b4b8544bd8a1e12f20e5c5e7039518fe0a393248c7b1e243884639841a5c8a313c14d1c85186e22d95008b731df4b5945b786ba5aea2d9c3f318a1032e00280ca8b5b0de4aba45a58eea311a2cfc5b12c5116361a795de8adf0e14552455186a2566a2a5c2f527b514fe066967c8a7b1d7c17345398b8e189a29bc4990ae114d617282e30eae14a60ee83948a2b085c99645078d4e1bca278d6e706d112de3bb96e4893f07b413a44698dfa0ffc9dd433386665b3a204c0e7014d101e16c902c880322642c743f18ca209d21e0c72b0e8a1ca21d3c75f0eae0d54abb8324830f0f0442f887508d61d44aaa417f830e1c0c18882610fee208a0b1c66d07d6178c2e4802b0732010c11182b105b225f43f687eb24ee21343d78841100e227423194d100c60ecc70782910c7e100405c816302ba05fc43443a5864a0c8430987d287475b6c6f295b687431ba4375876e872f167c2d043318d8e17a20d3c03101e6552c1da410f868a2e5a059c20103fe07f453840a984020254acf40999de60e2202bc0571f660fb48f2405787d60fa47de40218b920ed200fc23d051a448200dc5c329d100561f691ac800b12dc00d801f00ae0014010805f050a241a002c10f0042007c2788015013200140548975027a02ca087c40700ad02a600a84f10132001405495bb0a3e) (ReplayFast.packedGroup 6 0x46dc7d783eb237d26de4db8694980b1b6c11b4aff8c1211da56dcadb15fe2aec4318afc958b184c5624bdf8c2e276a5e1c10112452dde38a92ec93a706e44e94b5385860ca40c981910e552cb633a80ae9373005c4dc4ae7801e02aa3ecc1130fb12b1618d824a957b30743468ce6954b305457d8ccd11a7081c4694a538492092c00885a9045d291683586db20dd28d62bf92fc943f024c5a848b98f1222e250ec00d07c528660078017257608ba39dc7350e7528265048f4f07de5a8a50bc36d142b15c4509c4c1279528467ef922307de4922507c6cb04a128363bf85729417561c6754a09a0a241641f68f4c91df30744778b02940f1c3c2dd49319262339a502c6bf05de495a501ca67126654ec53d4a0194ae0bcc53849ff948e28741788a4493ef29dc5378a710df627da4b2c96519dd0f6e1ed85e893fb350403249fb806a51624d7cc5b135e339a4fbc9f713f3081c51049f794e229a49db8a76800b0014ae8400b8db6002a4fac7130b750276037809c93e7148c37949c38b5e270a4b0c9611fbd27c69858f5493db3f9c1f7924e93d7435c86183ef1ed927a67fd8f4107de3fc24f3d22b0db6489a4f0d05d0db6416239dc73b08bd246e48d89e093cb597c86649e39fe23ff42158ff493c30bd462a4593837a164c11049df8c4a2ce21f0c5e507c127764ee90c11ed60fac86449dd93ba0fbc1f48f6693bb3d941f690ba93b71b4436685ba93b300dc6d549d7849e27562da82aa93a7541405581550ce91846308845e93a3138437949c38b6a1b524dec8091c1526ee36a845e937300740aa49b7863207da4dac3ef203126ce82d8f5907de41c24d8cc5305de32fa4a2d04b128a410a4d7c2f5160526b61a98b0892bf257c7dd49ab9f42467c1f591a0923f013c48f49a98cda3b4a4d3cb7b067632324d2d1a523fe1b6c90149a3841e07124d0cbc305e22b124cfc02f1279267636d91e8933711b49724999932635ec1f78eb4932b48cc9088fc907d23f424c8c02b0b8656c2088d147132204447c2499187d20fac7c4498f8ad635fa482c905235126263e186ee930f026c04b8a34930b024c5b8498382d205ac0fb494780ae251c8ee4981a0d6589c82b497fad6e40f24bbca5f067a29da4bac6db0b8239924b9c75f0bd202c24b8c6d50d8125be98f82a905c525b6193871310e5256e4ad896b8ebe09424b4c39b073a47aa4b3c1611f7d259663082f5161114b643b852d0dfd25460498b72929f25444a749399272412a4b0c16121a510d60b0843492bf0584859495d9f0e05848484905920a4812224cf8102c2422a221c4430891256e35489578efe1d0a4aac24510e708ac43949538ebe1d54377494192a625045b8495386920d1c5c4495186923c724a7ca3306a629da4a6c3ed2b61252e5c28347197925262ee90fa928f47b41f78fb4928b0fbc7a5494388ee129a4a0c353198124fe27e83de927b170c768493b80861774a7949398db6413a49bcbcb157a0bf45ef493592c62d92085c1e703da042a499ca5314fe0bcc533493185de316a497c2f3149d24b600c84be9257022401140e19ad659540704929acba2b12493ccd505e231d2492ccbb05e6319a491c4ef054d24862fe8e368de31bc436282a6923f1404621491d810a109248dc2f105fa31c248cc1df27b9245e1c0814903ed245679683229227032406084a8874f0a5c1aa83a692230d5497b490f8dc6241e0658274920b42dc8f78fbf11f21ec442189051bf6479a482c4d5240123e602283ed11f123fe2e0926e91f30584014806491e717249bb48dd856e500a445c88b25f2008245cc6cb0ddd21f637e833f18512056109818d06ae0712409ccf70c4a344a3b7cc1d06b2302a006c00d1029179600685e48cbb003432e43a1801a0e823b4c00d2a8d1d6e0068f3a8def00348cb46c1801a463a34ac00d29d519de00697308ceb0034b1b4581801a19da2bfc00d0ce915f600696d28ae70034a8d44f7801a1bda277c00d281113b6006945c8207003408144b9801a4f42257c00d255d03ee00680fa88bf00343b741f7801a07da22bc00d0cee53821fac74103c50ef6006881507c10e8e2e088b90d290b9e077819d02390a562e185f083eb0bf493e41f18cf24ac20f5c4af0d8213ca0f1c4510c6d05c63398294822f115c951400d83d607d408b81f103c605c4743800d1d1105c608b81f503e2078c0f584c11d11057e2e488f8801b0ef408b8e9b0cd6204c6bc82e707ce05c42b984d509b239ec6f588f30b924a7401080f31072210c41f934924e621ac3e388b302be12e4ad1811d0d2e05f43b9800d077e38741d195b70086545ca87887d29d202dcb96400d8afe15f40b883bd022e3a6c33584d51cf617244098d7905ce0f9c26c88f3004220fc45986970e3237ac07988430f8e04740cd8571107221ac25c86fb253a1dcc0be95a32692057c9458d5b1cfe0034a8a843d08be3a0a173c75b0afa16043b489050dde14ba08bc3bd02e2003427781171c521b6c26a84c111fd045e27783bd0ed21d6c377800d11ba241c409817103e20fd40b08029160e13b427b8eb905860b9c7378ae701e20b6408d81170f820fb43d58d6c89ef0d1c1a48ab30ada2cea276c813077a1da43ad86ef0afa237427783f502c22c1c7768b330efa16045968029001a07c42e0889d11c6045c1748ae705b6)))) (q (q (ReplayFast.packedGroup 6 0x408280ec1c31caf114c7854def9bde395c81f501588aa3c2a800c45501593fd60cc800c815f01ec0574fd784b227c27eac2c305c91a6607395008d271a642ce86929aa7354c08c4fcd86824f0a7dac5dd1c95183e139860e9f1311e40564f85839e07227c0c34126ad3df608283269ee31e347544f6782020aa27b2cf6513de02b27b2c21b0f120e527a7c38f1e8b596c6aa4343868633041a88b7088c7483c23191088c6716d43194343868a0d0c5c44c4198820f8a79dcc8b067233a279cc77b288a55422a2c6390a893cb6371827487e3032c1f84ce399aa2f546718861191d3bb61c4927d1dda20aa619c31b06d9043e0878c15169a0d2c619410f821e333c1a88b72821f0d0c0874c418e2e179244fc1e5188115161c7927d10561fec5408be1113e346a0d9c1bd036607da0dcc54509d106be0dc81af03ed3ca61c0810128513c763b38bde9da3169c9b7410182023b424d3d693134d1cde39b86368ebb1dac3ae86f49b5b1e1ca034c478ed61d7437749e5988e36b24f1c9e313ca10bc21890bc8c1b183420f45458a8a12fa78dc77f0ddd18469eb857e8c1b18343084f1185fa583a787cc6706a60d1c611410981fe0422784cdb308623a52781c77f13111b9e3738dac9d130d6c1104cfb894211dca189715298d270e4e1845e852719cc14946338b5618ca679cced067e323239bc5cb0e6e1d6c31a4c9f93b61d42620c1dd038926461f4899091ef0af447b48f5856e23d2407c347101d125e0ff84968c5b0d043164bc383de2f0a445c03111150b9e01682e6984b0d4cb93459f8b6a167a25ec1492b81111e2239702829f053c25e41cb809e072a127c2c3062616ac2d4964f049d119e0fe8466977300a45dc4ab984462ae20e8c37b03a1125e2bb84968a670de429947db86f21f6a607c347181d0ca6aff8328961713a42ab84be8fb3309467d8cf917022c2c67981fb0fb12d3e6208c9f068a0d2c5a74d4fa93a1dd46774d3b95f6305465a8e8916e5327e60e835116f131065d48ce906863102367ccc91722327c3678d2a97e7353c69d8bf310c232b277dcabd19d13bb6692944b193d2c065808aeb1576218457e4edd9762301c60d8861182d2c5617b8b14936326c4175963c98e330b46388bff125e3052638ce2518e23334afc8b949c4b0be41778c54985b34ac61682f919912ba617e82f315d126be71289ae91df23bc571cedd15a60bac5714edd85e20bdc6004adda9460bac17b8adc9db32cd41788c7e91ab235458d4ed1820a07da749c01d03263a4a765cfa308623eba651cd2b194654ec6664b2396462c4275ed1f3240210ac8f14d6b982a308c9708c1a8d771aec6b54eb9840e2bea74bce971ea23a6e2158f589d2f10c42168fd6998b31545e68cc5196a218c6614c2b9696304c1a58c2a9d13044c4ee4e87abae15c2741c775270657ba73fccdd15b61dd49bd95c72d7d169626b8d82867f0cfc2d24085810a10824d5c9ab0e4247024e3c6b31b05256e36594d284a309444ad47c9817e271a34ec64b0d3913c6278837084a31f2436382508d3f1924325869f2ba139f62f28a1c9cf7170449d4b559f66467c0b090ae968f079404486b4954f319c5a4834916a91cb619d8b488cc30cbc1a382fd154d1976197834716cd18b61978347168d18a631686290cc21f0c4c4872d0cb90c8e193819112460c8a739c349172d33766608cd718c233744318bd698ef39ec63b4adb95b62be263bcae31ce631da73dc13d0d1539d61538f3e8d9f1decb0343db8d9e0f6a552d357154a333a739c13f0d1539be027814b07c91f9e2ee87e72a1d040e07d810309d139962d783e486530db41b882970651398e12b91429cbb0d249d44de7858e379a72bd01704aa40c244ec0291139390e0e1939a9c7f15242104e3790864ab2648c61304952dbe6488b6f16c60cf45bf4e33808a010c87d4e2f9f02095c7a54e29a36e40cc12b912e9c4330b493e8c149c27384c8234e1d849226e434a493f801a24fc0fb4e1992a65b642be4e119c224822709c42f24b538468f390b702be45da705cc9b1a1e58b46604df187de416a4dac25904aa37c44da8f449c0f479c6facfbf07de48126f8c25904aa40726f7cdef04b2094c89c4defa352095c8964deb9412044412b89949bcb0b0c5bb4de19efe095c7d74ddba35240c4218919e9b6f28244ca8259128d05be288816e9b5733d49ab8cb4877b052c36a4319958a36341bf85e51b1a0c641de4da599f21a3467d437399220dca5b7c32f06922dba652cca519120cf46674c91868e0d4c19d8c909b2713e425f4d8d849609242d796229a9b3534660833d190d360e3c087429a9b0d241978c9a98d331a458a8add05e62be2633c341069a0d3c5bf4b2b85e2319a591cae316462b044318b2a9a731b240aa4c939a9a34e4655886117e12f666798bd919ea32d4a298c9298d353b417882fd18d135f61148120961f2c5c57c8aab18422c3a6bcccb524fa33d248dd4c1123659ac57d491b923652f26bac36d2c620dc26b6c52102e535ae30b85ba9ad307840f7816c9ab7020c12749f58ef21dcc6ab470f86521c3c4fa4d4180fa11da63acb7d16920bbc5ab4c518b16321a623c57f0b0213a2621c96123a5281e1bf845f095e281a404d1692372382c40494a498530b945efc75f17bd26f67b08f8f1f523ec44de94ba9817) (ReplayFast.packedGroup 6 0x120c2478283047612e4465891b04f61f340a989630da2092400b8083221259cc2b681f9194a28545b4ccc92cde34aa50ac58926ae425225cc48f00f2199432f8283138e0f9c232909b07ee4c2413d84b90e322854aa78d830c261c2c1254a15a17e4c8c85e8259072f0e5c81e44b987ce4c2465283e726124aec0c684b906fe426c2328e210456258c50a8a078ebe17a45034a1587ce117c28686d50bae136499190bd04b224f481e49c7891e120c94c8079138e19a413d929909ae06546c18f87192106566ba8571142a065412449c796d2120c2478283050a0884465891b04f60e040a989630d2a092c0a885af0c2644244e3822112360e0434a81e5253235d25b4c0790906123c141929904760f9c23295ab261209ec7438e271f0e328c5b495dd24fa42564468cc32d4e2f327c3c70b0b493a1e50a8ca49aeb28546488e8697bf0ba40f282e903ba59ca5d9ca5b012e14e255bc2d502021caa3e6c91b11964c4417282e904520b243e64457856a0afc84a407980f2123c92c4449a9520d6c2d043db806a55acb0e8d7480f300d4141827b01160a1403c8483091e199432f80ad2a0a27ec0558069002e01f41ed844908ae564c97d85a707ca442404581bf098215b45ef8abf15a60d3c1a08ab695a7293c60e82fd15a52afe1058589112618ec9fd947f179e2afc17b8bb297bf24142a18625156e0bdc9ab8b3385f22cca55bcb0905f633ba22bc08b006a0a1424780ad2a0a27ec055806900fa112424183db00ee08ac1568035011606ec0df853912c62f7c172931708ad299612a919722963e1c47e90e488af14e41c085570ada115c27483f70a8617c45f9833d0692322a2f8c5f1067a0d244bb8c8f030a2f1a2f8c59b04161624449863b27f651fc5f4459b94ee0cbc5324543920a478421591f521fa23f47db453994b626bc10593350f761622224c483091e0f6c1f382851196246c156822b05ae0e044b18bdf05ca117c98b829b0592150c27483f70bd215b42dd8ca50bf224142f891e10b360ebc421883d10364af429c8ab708924d5c5f093c51501112657d8bcd191208f422443db850a054c1ed8ad714b626bc98993350c76224c9bf95ef1d0a33ba99ac20b27f651fc5e794fd17cd46f690291e71f7e47ac88145f1a3c239dc2f892051f7e46f488151e1a3c22ee68578fb321f20e7c439c0f3177117c62e383af107220ec939927b0be23ef4a1a910080f300d414183e7050a123c32f80ad015601f498783f70ada00d414280ab00fa4c3c03c80ad13f621cc95984c109b2135c99291392392180c0c053298ebe17a20c0d1bf23ae46dc87a90ab23b6473c1cd822303014c9612a912f085644c2439d309194a516c3af87130bd221cc990d2bb1c41437689b912f26424372991d1d7236e43d4990d0bd086d3a064c98e9508563a02989c22b01621aec3518d82874b0dfc4b6892307494c3e8e88fab21e646cc8e991c500561774215893ca613469c7d0919f21de00ac21b52c584424b121cbc3b3072e24f2981c1fd144d422e10582011435259e8458967211605847174e838c4a1bf474152ed8d5e558a586caab161a024c51152e9a086412c80288fd1e954b4e04b93228f3300d43cc52c58cea5c3a57bd663251240ca575caf716120cf457552bb869e0d0466752b3acd21e646ed52b1a3a23eac1f791b28d634ca42f846a18d421ac42dd5289a17e42f41da883b24f617c42ee9289200511c623880d08f9b07743e652afa58a474a955cdb31c7a095c74a52a38e7a078a949c4e302e5183625d84ff0c194a2621890f4a4ef1584056526fa67a12e498e526b8e7a18da934d25725ed4996073925b837e4e2292cc2852a01495e33183f4a4a7157c31b524182020a9a91dc62502fd48ce31293f2a117422c7f78257216d3e260738f889cdf39bc1fd5221842e1e341ca4f71923e11da4e1c27d1ee21e342018ac5049658844e1521b855a0dc20f7c1e103de05d290ac75f0d8a1aea908c393158a117a907c1df270d326664c8cbf2c5a3432906c2c52ab5091e1238274a417195c93080cf2da147de1f7914a8bcf054c1ee8f150bce0ba28f7cf5520d6415c80691eb8b8646f28eed517286e1fb404b9484a34349247ef922311fa445a762d69f203647bc76291a123ba47ac13283ef237a18543345193a442434492588f5232547be8f791a123ba0fbc8f551f385ca072c17151efad3e4684762957f23b947ae82b825923c547767aa82591f7546f66c488b4a34341ac12c91fea32f457412a91fea31f195c893428f81e20a3a573c3e3002e2b9a8b0c6c907c5457e1729141923e0b8a232cfab23a246cc1f795fb21e6474481d84652365406e80d914122be094c900514184b2095c8a0501ba03641b412a9048a2b33f7c7aa82571f0d454e872911704ae40328a3cd011a2a343453f9443170d449e067827495cf0a141ee83e308fa2b9a892c15303da4ba436882e894f729ec0498b82961b288c5558b11161a510c58b510987f6120c1f25107888202aa1f8c24507e12bde1a4832f15ed438e2e7951ca1c3117c2f286d4a19b005c00c96c3001943264ed82e4a18f19acb5850bf8b86171c8eb50bd805600c47b050bba006211481a509ba066467c12c91b6a12342a48da91d902be45b2832d1b9214a4bcc8b45061a1564224828c2571fd9411e8b7912104ae)) (q (ReplayFast.packedGroup 6 0x30a41618a652ca11d261d782850a7a01e4045827b05063f14235847d13f611b4056893d123511ae1df85e714b626bc99a87b50c76217c4499481282e3a143a4942508d6335229ec035075e01e4142827b050631a40a9852f0cbe14f42299595094602ac00b807d00ee11dc1f185a725f630a416188088a7b00d403d87d32c3a52a42d4853d25f524f60e18809a342299475e43af8cc60a0c13d8079127a11941d786650cbe25fcac2852f050a264412c861513ee2b1440484a308ba267c4c991b51f46117c1f684fb2359267e4688839252254248e383ef1f4d20264bf958504b227dc4c8852f09d60a142b4847d09ae13642b584c10b260dc41b68319055a0b0c18389bd017620248d843af84f6267c30a8079127a11941418e29075e35e4b3184d925110ebe49e827b133e185471490bf1bde0cac955807908ca14bc0a984eb05060a142148091075e17c441c82cf098e21ac332865f1406024c30e81251246411ca52913304ae473a4cfc079127a1194297815305060a14ad580911af215a42b5861d1282024c5014091812240f249ec285154a24f4ac284532a021b46368919f04aa44ba368c6d104aa267c7d0493d806a0a0c03c8285127a14bc22980ad015601f403b865f094635e423b8e8109fa2afe0dd867495570adc8b4493d850a3eac87991b323a24c3c01585dd00fa573c49e4aa5850a58742b589fa944f155ca1849f79f42426c4cfc3ef234d26464bf8e290da2095c8eb83ef1f5d1b4689b83ef1efd18765558b71170607d45c34081810210922a2cc311d0901e633180788a870b9417189db03da18245a3453783da2d1a279c353068e259220ed2e90396267c5aa435fa3d635ea0e5cfbd2202479485a8161292102467a490330056024480141bd810207da048c5dd207a24f4819407984f6197c33284f30a8a0a0c1af809100f214dc2418285176606f4ac98aa5142906f60a98381037a0704241842906560f9c14282ad045608a416182d106ce0d6c1728c2905c61b444ed81cb0d6a150c260841d1322058c04b89f726ae0bf45134537885214dc39f8735050a0884241832b07ce19845d9838102a6117c368854307ee136426085550c3a564c55f8a1595a628545998b02942b0bec17b8ce68c3b0cac15682c306ba26440b1cebf0c4627840b186db0c392646649935719c518767ff90691eb605849b84163a0e63d5c8158dcd201e058c82f454388520fec3349109002e38fc00644f38a8a0a0c1af809100f2197c1f384f31c520704944966289e711941fb83e7255610a41958e270a6e1cfc39d8e1b0d6e0506b3185c1050a38a43308399207e405c7a490352006150c30e8225005640244c885db2afe229444d93fb047e4a2c33587b90f2642ec43c814109e51516141835f085202441958079050a08ec1fe8483253209ec56285450382278c3348bb309ae15b42ab8237057a2854b04959315a62a9604b8abe942b10a450a809713ee18e49ab8bf324662a4250ac9c704b62c043fc863926ae1ef451393fb1581151619586690852285c39f82370cd22ecc26c855513c60af433085451d5a564c55f8ad28cc3025c04d8a3926ae28ca2a2c9c704b62c043fc93570fae2bc455743fd885256ac241929886bf024419582830906123c32f835f0a8a1aec465891b0ebe09ec161822b05c630a40a883fd16a625dc3308be1023e346a4bbc7cd26ae5a723e6cbcd047a32222a2c35f091e0244141848300f20f9c13d854503361f34232832b0382135c71083971c361c643468aa51a550e5e714839721b915161428e27065638a423283e70a8a14dc38c84d9072f42fc99190bd04ae0e5a29bc36d0a6e25ce6f2837086bf123c241828301220cac11d835f04f6259e5b48661a6ae3ae450a435f891e120c141809100f2119413d866112ce0d9c1af8a5292cf08ec19582851c4e151650a8cc91a561dec2a24661850a25cc11d832b0cc20d6c2ab8967199229a41058a1492e74a6450b46618a1a19824b3c6391dd91f3671482c305a20b3c8238e1b21ba4c8c44590508d77232c7ea891a8cc338845528cc91a5634b45408e491a3d17c6991825721b9150e81e94ef206912e6aa893a12ae102463308d750506150c25c865f0cca123c2418079050a406c1fb80910ada406c13d82850f9a166c04b853917be1d7c36686d10be24b94b3981dd05c658e42cd80970aae25da2f8c2850b36025c35d84d7045617c411b82bb15a5024697480970122564c15681330982241421891e08f9b328c3e6466184f635d414185430972197c247848300f20a1480d83f71c5e13647c3896716da198426b85551b062c043af96c905f617a49898edc92cf259c4b992e89c5f406c1428a1b16de1364482896725d2189404b8a2c9aeb12e403c8dee9947516ca9996c8943754cc2b849c793c605847a88e9b1e9925ce04b809b1435150e25c865f091e01e41f38283203637bc1fb88cb123608ac4b18543194a1acc4b98d828a8746f49748e2f04ae009c8a190df227a36241db44b98cbe1994247848300f24a6414189c7097219a41fb856d050a1f3413d82490496294c03480830c260ab4ad586692bae130426b81330a86166c04b89778be22fcc64986251d7d166e4bb83490b351f36142827b06fe56ac3348bb312c628d4ac984d9046e025c4f18abf057a2b4a25cc9c700f2) (q (ReplayFast.packedGroup 6 0x1d222edc28304f600543a480790f0a123c23e85db2db215ac5a78c6724fa1f7a2edd56309ae119204cc09913250f6e324864b00090d7e31482938d4e254c6c1401580f21e144ad807929aa00520f0c37f03c207a41be8b6f036b114c0e240d993262b2c75a899906bd02665658d771f6a3a4200ac66301b2005414186bb00f20a143c2822b13120b0ca9e822904f61bbcb6c86f3065606d40ac83db0e320d9c1ae85931c3a26f403c87852db2387471382850de60ab436b809908ba120c23684191bd613045ec8aed0cc20a4c80481611ff63fdc7ff8ff30cd617b204cc079050a02621edc28501b201e43c2801505061aec13d822b2a7a26240da86ef0de60cac04c8483083a176c1ad83db04d218944ca891f08ea06ca1edc90b1c160f6c2efd3571d06321a2edca17083215c229ed075202225d4816428792a229a20dac2850d3e1e144a996d90656123c23e85691c3206d4224832b0ad60a1a224c94919b90a1e713828708822c8c22487dd13ba0bc43bb816116ba177c52b44499656072a220c77526ae163c0e5888d132a1f3c3fd825701261c72143ca0912160a1c1edcb2b19750a1e9ab8a67196e510c5b840158cc6005204ccea50945005603c878501b20a0c35d86ef0d6e5b643798285065609ec114822b2a7a262404c8159002a0d9c1ae85931c4e38744de86d1094611b40c081d1932205060a08e1a830326446bc40158bf20b0c03c86bb0de60a1415686d70da2128c22e81d12b56598c2368419098215c40c0835b050e25fc765843100290a1e3128e0a83a335e4560958512fe26443108615133e46d487891b922d217744d44159815a02ac00b89d281331aec03c82850f0a08ac4c485f92a7a254c34f832b091e11f42b48e19036a01e43c286f308521bbc35b96d9050a15ac2608e2703020a1c4bf91c113ba026493e8e7f0f9e337456d805f02b2067438d871f14d60744520409996461f7404c8c77105e017c0ac8879151a55545444287850a024413fc1cb2a7629ea0e5c98514cd06d622083db0892185a06cc6630a7a01e414286bb050609440da81cb0da2128c20e80d914ca09ec134c15b0c723b649bf88930c7628b41788bc504fe29720adcb0917ae29dc674805f016e0a1a06cc0790f0a1bcc37796d904f608ac31280d90692381c2ed40d98c4a0a1406c815b197629c404b805f1eb1056e31286c70d6e0a142ba95ef0eea2244447889510f21fcc1348995077e11b490a823b09b2097c4f5809702b613d453642698c4a0a142ed8a67012e09a206cc62515f22aec5108b03016e025c49480d8883b0a1420e88d504f61dd4b448bcd14d232d457d80b714ff017c105936b2add28b656392d3145925269ab8ed891ab333c63982f116411c765359551148109a683a90711eb240446ea825f0e3a1704134957e8bb718947df920523ce440c904904d0056025c73d441d91aa33220e5c079036a1e143798251091e11f470c856b1b6e10a41428b0d1282136420e81cb0bb6252229ec0790d760a0c128853d036a29fc55a8ac1999e49f46964a7f80f20944214848f0ad61d24404894093574b144dc970e8a7b01e435d82830da214f44d58a7f156b56ac13d8aa58c2a37ba53fcd7910121d224d5c78504a210a423e856b0e9238644a089ab2b0914f603c81b5850a1a7c3c289532db2114c056950513f6516c33b803505aa02ac0da853c94cb330458b82f118d5288e674832f195927de1a48ab493cb1e14a9593051f8a1b242be49bd8d8e48524d9cec514223b1480d9223222e3f7c92486150cd247aa339cf471e863d347a986731c1924a66f890709243248482c905520a624a481249219c96171c81590631242419a149cf591e8e3d0c7a68f571ea6171c149493d9e8209647b649298b7e2482344c6892a561b1c8844111822209544ca490b96224d5c57c484d850a1d2421492b29013561412c897e8e93469c8cf8fa107de4c22368cea500f11aee35780788c3b1b44ac2453d937219d229cc53d159e2c54527446b80ee35021a1c343185501e63318078875f591465d431994ce29fc17e8a22852b41ac7aa9057201a170c015890a8377362495f4079875e01e414281bb052a0a0c13d83190a5e054c52d89af041614e448d8097141211ac23684d90b12271c449863b27f624a455d4539875e0a0c03c83190a5e054c142827b08fa296c2b585390adf024c27ec56f16ae2aa417a8b7c86330a543328a111f8a09ec14181bb075e01e476283190bce11f4236866911961aec1619140863328444c082571f8a0a1456b8a5b05860b4416780972326246c23e831923ee456218ccd8d1d120c62231c945136a26ca14ac1bb075e01e4142828318d209ec16b81530a5e13f4aca86692842128c30a845d08da45648a985dd2a1e1fb4939884d114a0a5423144fd80f20ebc0dd828318d2054c2978285085247bc332865f09fa564c049856b0c3914f6b3c8cbe89fb054c1c0862723423b1416882cf13c906ee141803501160ebc03c82850a7a14bc0a98ad70e9202b4055813300fa01dc32f84a308ee13f4a8084d703760b543b286748e930a0c1d780790a7a14bc0a98285135e296c13d808b08fa4cd431d88932902505c74287750ad233ba29ec28304f614f401a808b075e01e41428fc51422197c235847d08da27ec05580170e92054c1f185a725f6) (ReplayFast.packedGroup 6 0xa1402b83db0506250429081730eba4ba212fc28300ae00fc3688015050a09ec12f83db12824ba4238c37106da0b0c1678173088315c4260841c870f3c3c553425f8506005412f962f06e1097e00a86d1007e09ec29289b283332a040498b9082b3056454240b384a63e2a02bc4930852123c23e843d007e066414186d1002a0a1413d805706560dc41b6875d055a08ac1618173267224649a7825f12020cac9ab887b077e144466e87cf0166110212fc37f060e055c50483bf127e07e412f827f17ca03743db87f304c6096c11d870f0bae144426087dd08e24f0c3bd892084ff280454b425fa6ae16243a487d3112638ac31d8f8480af097c02b894f04b2024c4ca83bf070e09fc5bc438784161f4c1a48387173e2d1405c8f2080af251c02b85e710f624069868a0101262de41798b5c90f74d5c3a480930fa7082c5bf8b3d12022dd23a4ca77148228cc53580b31e45097e5048463128a179c11d894f04be161e13f8ce906a62de213fc349068e2ea212fc20b0b12223c44987f30c76097ca5c93fb177e2f9c1798bce83331b4400a8285050609ec4a08155228e0664a4e837105864d3c499827f10665b3c5e58cbb16e2330405b8465841621ea13fc89525aa161c5c1415583964d5c53d403f8da2055413f827b05061b4414284652b561d241f3803f01751d263688015050a1d241ed894120621d7457b47498a4a57ea232c6d1050a1d241f380bb09461194236819513211d263688091002a0a141ed852508c909fe24986d10852024413d82830cca123c23e827f0eba1d244a082592b0909fe3688091002a0a140b98d690fa609fa480c0b92cfd1f4eac280bb0122264412c8d8d0e920c6c288857c84ff250413f409192fe02423aec2cf06e11cc652f833b14651c7665f8b71197236bc65d46bba6ae1aec68646d1850a4e2235dc77b05e62d64b038c4a8d3f18a45278c1d05e6300234ec2f9152d1a2634482bd0562425a344d0b9055e45e2339c3ad07561a5c45e87c50232046c04a80f101e6409a325c03100563d8a324c0b10e8518a649882eb05f231f22f8cc63196a0bcc67c45ed93b64ee22c9c67f266513de4d884f68a0b33347128c1489ef293c5fe82f3182512be05280a10cfd11c63398f4088933d6c12b8f8c883b2ddc30a93ca802b198c00a43db930e29e21afc6c92b410c8e19189f715510c8e1a389ac86331b6c149c5c1113909a617a8c488333410c802904b23d63d2a04cc3e30132287209bc4fb21c1026600b8198802b005404c81370a3e0f9c3ae848713c9053648089fe826f00542c88015026e026424c814d04f60a0c4e286f303a20b444d94181893e127204cc14d026e005414282830132124c2438591030107861ee83df0b5e3c5a0c0c3e703c226040c0809714b507861f3891b0303179c7e2415981262e5204cc0150506053409b82850132126418c85912b2a025c0ac415b96ca4ba20acc5390ac2157c2a68941161e4ba416789f0826f198c0ac40bb8a0a02ec09b4159802a05340aac59108c9053600a8099050a49da04cc493002901e63bd93c4807f11b42514015802a00fc04c80790f0a453c24e86cb029a1bbc7298317095e060204cc66301320054141827b007e0cac03c8785050a078437996d9188e254c0aa826902b2148c0e884a302b613642b6829308da1ecc330823713c6271c15e8acc852728243308d3a82b70a140e8832b02aa09ec1b58371083a06340ad8625132a164c73e426982aa1e14b6c848f08fa15a40e887df15b611243ee82ed040e1dd462c8bbb078a315a0aad35715c500fe03c8155007d036631486a7188d00fe3318079052601e400a80990506197c13d835f0f0a0a1406c81e10de65b643778c4712a61b1c29181d1083a0f6c191846304d237ac04b862507c6166c7df920523ce00fcb1a43db94320f8c6db41e1850600542e9822f001e01e404c81e103a2135ca958fc5072f1b1c8b041e18a461a2206cc079002a0264141827b06be1e14247847d03a203646238e191b6d036603c801501320a0c24781d108fa10a4aa7839703c203621cbc4d713c90d7e3c2828525f600d4ab185a70b525b6462387d313560d7c05589b9157d0d7e2478ae703a20446088894683a3528c56e8af905da314a04cc07902aa02620c0c69d0ae50556365878512121bba0a0c3db09ed0266331835f0656005403c8785050a02640aa84652b56060413d82830c2a135c3778c4712a61b141cb856d00f21e1437786b72b5610a41428e270282128c23681d0828311941f383f702810e5e30a836b1e7e39d4749801908e204020c0c3910b2502661af801500f21e1436b8285013209ec14185ed02b211940c0871909b20e5c3c286d701320f6c2ed96d90dde3884142859309b21b1c0ac8a191c3a18541898523094635e41f1845d2b0a25fc8e089dd133e2aaa0c0c28500f21e1436b80990bda0564232836b03021bbc4a986c50c92245473a899101fe17c404846498f0a1bbc36396d9050a286430a8523094635e41f1845d2b0a25fc4cf850483030dac3c286710dd20044257824d0a4606020acd6d7006a5b640ac45ed8ad211121cbc991072d176e39883a086bf198c1af801500f21e14142827b02aa2a94ad54155885202b4a8280352ac602acb6c8c47002e055455f435f80f21b5c04c835f0cc60a0c00a85db2642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27b41ef86db0bdd0f7e7f1924710e6446a0acc25502b210ac312915b00e6455a1d1d1e11bea10ac7db83ef23e90a1e14383a3069233245348ccd179a082c2a243a3999e34cc1798c72850f5b348f08e770c964afc421883f0f8e22cc08c90b91e4e42d20f9c5a72afa04420dfc015007e4ccc0a2820f01220f9c6b4933912324a1405d8a1d0b621fbc0df82a71da23c542b594dd2b0a169c22e8dd3028e055c2ab81ef25f620144bf836b133e0c1c7d1802720c907be3c68403188106fe00a803f01220f9c10793331ad24ce448c92850176051c2ab81bf28be199462041bf802a02441f3803f041e35a499c8919250a02ec2b58a1d29ba0a140e189fb0c39058e1b0922082b7249468640918cc600fc00a812b02b60a0c00a803f041e05cc3f780910a4a13da048c015007e05cc6b4820f26722464942856b012220141959333028e16443f7866502b60a0c14282ad28be0b0c16885250be224cc70585570982025c2ef8c4102c634320adc0910506005401f820f02ae0a141ef815b065607040b987ef0b2215ac2928d79012e280a0adc015012200fc059c12b100902461418015007e083c0cd8157050a06fc0d881c3006a05cc48c8d6926661fbc33f928500d2028403e807b0122197c29285f1292e26c426b84c108ee28742eb80b302b605ac90f89e7244e48ac33583a282d7188c12a8625229245448468f83005201ca0adce7711d2056486b8f6d11fa420a0acc2550856423a059d1e11cee192c47483b520f63d8c6c490b48123005401f81bf266600d433f807b00fa02840b981c30506066c426859102ae149426b84c11af24c948eb91b72156476c8e785c1034d00fe331803e80f3079c0f98e7c807f1ac4059832b03de0a1401f828301220f9c36880150e7e05649a793b902921d9c0b594970b22155426c82c306d2556c0ad8307224e28244f4846d00f109fe215906280f30cac13f828726ae1a745a08079174d0a1e5b9887b16f109fe195827f26ae1a7461692d5046e20cc15e96cf0ef6293a13fc32b04fe33243b782bd046d09fe3ee82371c760af460d416b865605cc4c08175058a08640adc661185a056c9ab8b7282b7024c04d8a6926ae2a020acc0b3007e1ac419581ef050a0a0c04883e70f021b4400a8159292e1644326827b02b628243308c711bd60b3c30a891908ed056e2c882870e760f9ca4b873f0e6a0cac38c815702b6179423684fb03b605ac36a83e30cce16d42d585550b0213bc0078017045e54b412682ad04fe19843a4427f93d209fc9ab87dd07fa08dc3e98a330ce6406213fc27f0d9e08dc3399059200e23dc81243fd8fba162c21141598d6202cc0f7828301221b4400a828502e626041679447012e024c0ac8e25169902ce01f801507fa197c13d86b103de0a0c04883e7007e1e043688015050a1aeca4b84d9123202cc23b8995128e18544da40b3802a00fc3c082850da2024414181ef0d621aec2c883e7292e09ec23685a50e163244260828508c602cc15686291f02511c638809518e91aee0b989812ca2553c3a1870b0e62025c4804295812631d2059c295136a02ca14ac7192d9a1694397829504ae381a14ad13f227a4b748a2428786fe35a4167836883df0244958828501761b444bf828307ce1ac4a4b859108da4974143415b8e76247caf54091802a1aec9a78285007e056c35881ef07b60a0c04886d105860cac14a85910aaa1c749ab847188e2309a35dc285007e056c19586b103de0f6c1418091002a13dc115835d2a7a05cc2c886bb16e2314465d415b8cc6056a485cd0105e631920adc03f002a056c1fed3b90ebe360caa784d702e5056e36882850d6207bc1ed8283012200fc00a84f707fa056a398c73116d907be33181ee8e631cc417983471461240632e96a116e507be00a852503dd1a7634e8a4a90f72df459e818514651f4e9ab8423047a162c59e4423978e323c0c28a5e83df00fc3e9873506561e04241801509321ac414180910da20a140b981ef25fe0feca9e82cf0bca16a42d5836910f6054c8848017084619a4616935714d22dcc04991ee90f70434a23869f2aa64d5cb738c750476024c93a81a88fa709ec00a852501221b444d946b18ad200fa238cd0d05f232ea1fec70b1b06553c99c86ac81231b4400a8157050a0a0c04883df07b6198c23883fd0a4a4aba238c2850da20a0c048801502ae0f7c1ed8499050f066493e828687bf40f48198f492006170c0158155808617743584091850a10a42498091091e072c0aa834724fa2e0a01fc663007d097e620801700323fd202bcb5905e62e1a01fc47104be121c1f3803f0da20a14141805707be025c04d8a3f146628f431282f3132a179c51843df8b22260202bc01504be11c494f8487050608641f38057007e0a141ef815904f621ec3ae87ef0fa521ee0ac83e70fa64d3c3f785e70592043c4a347d3998a0bcc52a809316b50f7e00a86d104be11c494f8487050608641f38a0907ba3c541ef85af02da005c13d875d049a118a3e7d06308564162238c25f00ae00fc3688015050a0a0c13d87cf08e221ec3e98463012e253c330487b9302594404b894e8f9f1b4400a828508e21f3a3eed357199a2dcc6d78cc68f9f26cc3e7894f0fba024c7398b728fbb118c3e9c61503291f3e4a2874983324d5c143425f802a1b4401f825f0932) (ReplayFast.packedGroup 6 0x13fc4924711817636ac64c965b0cfb255427fd357197904b6091812f26aa08a421e874482470a041b8874105020da41bf837104f21f3c195899d042a13fc09681232802553c38885a70b56245c9428983054e13c430a867d090a1b3a33ec5690de62874334873a89ff1f3c195899d042a0a140b9935512321fbc29285271d5e128433e86150c1e004411785a72afa1cec4f195ab09fe26c4338823693630af4a67473b98e202ec6d5460f8c2a093430785af2afa11da33ec36906fe0dc419584f1248216c433e85552afa1cecb4689b12b5626ce6f584f6936337ac6d54859a36a47648e690a901e623923e7d33909b24bfa2a4c549010913fe42c87cf02d705ac2179216875b13fc1d649ad8492092c350c0171cc9193e1428569094233ec3ac87610c9e1a843a149ab84ea463cb2549a99c2651f23cfc5c90f3d26868389247244e493c96e923c933f430490e93eb2451216642c816b20e11cb608888131c22286c19b43a387461cb24c3c12b130d26764c889998a4a4a4a4c8c44b1afd261e26a8172930b0d241a38bae92df0c4c4ea95e2892f02fc24b47df850a0a0413c83870fbe4d5c61e496d8b9a18d476b94d92de21824007943a90c7334c5e98c5d10c6336a4adcd3717de31ec4318d4492ab2e0c65d838b1a09248e4918d2892a3226c4704749ac165b2c3a449239aaa33946a58ba52cb60e2a31cc639124524c631c8931040629c24a7c1fb2605252686683e4928747a48b982b7215d24c631c892316050a4e101829292571d0c994864892533f247e1842f1e99249e0848b0a9247082c4fc46238c46248a490c4992ba5181e0498bae826f181c09b875a824f1d04093444188820db248ecef3155124565708afc921f1bf437d8c9c8e5f1cbc60e470d88be17a438646b18d62293a3e1c7c30e8d042e13a810b120d0a1e14390ae8dab1b5449348d385f6234a066c58501990d7e3c3835e848f1ddcb7140c7818e091a486c35915c908c615b823091fb170476948e983fa4ef234dc5770d35119e1bd84669103311c70c484d92aa25b23a4c6332d8e1e444dd42998c1e0a62279c8b30d25127e27984fc85370a6c4ed82e90dc6127a36ac2fd254119ce4d08bd4863f0a7c18f462da08246ac129913a87470d34316833516c504c6307845e824b04c40928022854b0a9c7be82a483bf0d341a08b78824f1144058c6d52c5e18dc2af86370e921b5499681df03b609dc33980ad0162138c09a81270b9e5a9476b8609084618dc3c1837d11820e8c42683a727e921ee4ce91e48fa72e541a38ccc8ce702c409986d48a0314040fb4299807e117a064cb5701363152058c6370abe173c31a86090c6e3b5c058887b265a077c33940b181921b5411494d90c6e173c058951d05aa230443d837d06ca1e0c99680ad03b61f4c14c83a290f7173ca8e8ed7094e449c14440c98b9e18d430486371dae032497b932d03be108a064c6d505aa4a542c882290b9e18d43048ed70442129c064887b0202033c144487b87060a22064c0c90845213639987d28dab550436a47dd8a4a05ca3e9c3fb094e11cc1eb90e08dab18dc3a4878306fa536446086d48f1b0fdc930476f840e422a082c2a7054a041498f46d58b9e08bcb7586352a3a004c3ad876f0daa579428684ff07f51dbe99681db03ba25ba3a4c5cf2a3a18dc2af84a7231e0a22396c62d0e5a301a39ac097145d06f60f781bd1d391cc66aa927d19d50eae1d58c1e8e5f082c523453f82a214fa299c0b70a650e8e1d183fa8e3b293c344c68922cd1b9e1fd848107c91b3e73781748d771d140ba46b196920bf4551469d983e0bf456a468182020a8a03cc1df00f119ce33984aa87b30fcc1ec84a68ce70fcc4a1466782121b9a32cc59103e516662cc87908c9b2d0c5af8ba110c62e72314c06f1571188e1bf82a28c3b0fa47ca45df8f8e04622d2cd5300c9162e29183fa8b031de437043a5874a47a22a2cc132a76309a231d4991919108eb9484a687fb37f4a8743df83ce077c0e2433798120cdcb3b8b88866f0d4419b8c9a87b3032423b40cd93ea1dd46ac40c9819203321d6c75b0cb2117a1d5d27d18790e969ef904e8747129c1ec847508da24aa1a2c68128b50cb679d8345065a32b218fc29d121d0a4e1bd8880850f3fbc21690b083e7114425541ef8c1224720dfc12b266505ae21684312479058e3d7806482b30af4090cfd3246a484c1f69228807f184c18f890d0ced005601f80150123149c37f8172807f00fc2b68015007e04ac3318015007e083c3f781bf024205cc0488d6926722464942856b2666051c14285910aae056419581c302c61a7ca23827b04164d5c2c48505111e224c04b87f30c76098c9fd862517ad058e1f389c303de37aa0acc015007e05cc1f3856b26660a1440289fb03e64bea090c663002a00fc0b9809107ce083c2b582850242517c0ac931d292e11b46f54159807e005404883e7041e05cc99981470aae15ac14294970c9a35a499c8919250a05cc1f38285292e19946208476824300fc0e1808b002a058c15681bf02e602441f38d69041e4ce448c92850ad64ccc0a381450fde066c0ab82850ac2155c26b84c113f600d4090806900fa09eca4b86650cbe11dc62083a50bae0a1c1d1815902d627ac4f392272456487c1498fc882b30eb41d58159073227ac08c87c124f6)) (q (ReplayFast.packedGroup 6 0x198c2e7879b0c1615a4b52496f8cc651d24adcfe1244a0fbc92549558d12115e22b96472159108e21184aa928f2c0457d41c981ba072449846438eae190a4a0c4fb1cf924fe7968288884f50c423d8426925f0d94144492d83da3dc2495d31b0c6d24a607382892a0a241a2c1c39f0b0515ce2b98d38924b13441fd4917887a4982482c38726ad22fe44981d3273d21ce101805f0ef60bf4a1980de830f02e493f81870f69218e0e4863b11263a12430d6e1276519ee17286790b7504c633d81308fbf0bdc34547d3a2aa4bba3e7c7cf1992081458d47cf841a3ae23e4cc3d05ee2cc23ddc067050a5aa23b8ccf316f51d2617882f717fd1d163dd80da89471644a8c828509451cee07394fa8e630adca05472d94de297c535886114811c56800845528ea159c255437586f20dd462947118cc6157c0f1470f9996189467647039cc64812367d10323ba479a33ecfc123d20fbc903429985321c02327c063264e5432325c1df24fa56ca31fcb7b02262c12311c2851a5118464c28cef06a62df2307c28524a517ce44f8695113e13b22dece611a5d0f96033828513be019c1428b1c875b13a41fd83ad07c9166680885dd20e11416a07950e87cb24b41f244a18bba08e224bcf470a623e72220c31b1255106ea9485f286e7094c12c8e5486371d643b0874284ff2304a6c8970846f17941f142159d2e24a20c1c2d90305069e68a8cc105e631aa0cbd665197904b668793571981048604d8b7a82032e0c9ab8b708107020c080831d13ad019e0738067025605cc033812b042a05b42b582850a4a546440283f50982135c2b6832b028e35a448c87ef0a4e14842ab816f033626740ab828104f21664090945f0586310409681971bd650c4b108476832f17c464c8e0b124a3a0c64b412d8176069c8488e77025904862cc832b02da05146b4891926721fbc0ab836b060e065c307831b12de004473e822f0b7a069c27b869f13ba04844ca8a0926ae00b497985310a09065e1b5830706564ce40ab81972d1a374c5e18f3f0ebe17a438785bd1366069e05d8813236e42ac0d391ce832f055c3a28025032e13dc34f93570a0a278c11b92f3136209fc6f58473178509fe8cc816b2055065ead581971582386c3468730832f56ac71041959cee04b491485c5244d04b62df85c12455048e1a0834d16e1030e17582f9190103069ab8a0a811324bc601406781ce019c0f680c101861c0c9aa40678112019c0b9812f2a810446142855f092a18da033c08902e613940448173025e08544ce8067090a05cca0085a70d9d019e0448279050205cc0978123042a4bfc48b87070c7e267403386f32802294c2d383e302223f145b24111aca213dc6f7406781121bcc0448173025e09e410a92ff122e048c0cb828102ea1c1c4ce8157050a034c088932f064218540968489092a3c540338669185d019e63389a900cd04b60b9812f0502048c10a81750e0e26740ab80d30ae210a423f8f150fbe019e633940123c6251c2de806709ee3e82088d5530b565152044c4d926aa02242908525050a044425094d92afa173c31a8ed715fd044622880898502044409793551ad20854290852502460a1413c8089025a128426b8147025e148455b822904fe06543a2427f883615c2096c521011209e4088812f26aa04e46b48215025a245c29285110246267423f893f0aa609fc4a08a0904b2265213fc947092d022613c8111025e4d540a381451ad20ab410a812d122e149c2908525024626740ab82850e321acc26085550ad20b5455b84a10e0a01a422e87430ee2022430a83730882184413f85f08c230a14308827f93c608dc31186db1342096413f89e08c471a4c45e88bf0f8a206c08c8347060918463e9861104b227841cc86231eae3fec8338873201d188e36d83ef1eb518464f58ebf033e2e4a220d5ab101235e21b9c9a91b565b344a283731c0e2ee43258e77076e20e441f9291116654249d291f886e746ac8cf92dd234502262508089263e11b41b98b6516da240405d81211412265436d8431133d0dce4a3867d1b55044626c84d7042a048c28885250a42149c0968917088235a49aa81450c2211fc142879104f226740ab8623045e0044307864f0e220dcc088881312091c460cb85708c9f374c73e87110e2a15c2311c5a70b5655f42b89241032e294c3964611850a1e4413c87df18ce188c344861125f9188e92093d70c45110626c8279042a04b448b85270a421494091899d050a4d542b484a10c9e08bc008860f263e1c4423684408e2337bc63883a31351193e6b49355042a04b448b85270a421494091899d050a169c2d5957d24824cbc32784418aaa04445b28711128e13da096c4d92671048e091855f2c660a041b84123842a0a141408279024604bcb0887ef26aa1444293812d088210fc30496a4888335a42e782290e921d141ae93f4825b048c09793552c222464b17827905020a14161812d0e761284220861508de0d7423b824b0b5e55f239dc279024604bc9aa81392c22144410a87ef2c5e0a04195828508fe15a42a9849712b64d5c4314497892e4d5c6298cdd196e2f2c65c8b7106f21f2224bccbb19fa2f6c5c18d05092e343a096c215024604bc9aa81471afa08a4142962f2c22149c28887ef050226743a28dd3025a128420d857106560d743888deb1932) (q (ReplayFast.packedGroup 6 0x9ac18885ff1136010446685d90b59010602080710f2509ae35f8379027a03c4113803107322084412881f1022231c0ec88b11abe56bcab485d90bf609ac32348eda4fa2dc2299cd7110861ec441c927307de177402195172a1e23b4a48853300c526563369026930700b44c149859f763f843908fde930700a40188f4c919b5cb446695ae80a30144395479f8f3e00824b8c5cf12df1824331843f0c69193e1f680450c9d1a5e2e2869726ce23424b4c43b12a30fe46bf49478de242c249dc02b07de24ea2f9c3df0be5248ead5821502c2278a2d1d6211245116e142801b0c6d0b1e1638e52880b01ec96543d181e219b4aac416b87a205ac215842f20b240748f28429080a27ec12a914c880b10ac21780e720b10ffe167930687a313547ee84e302d6135486885d5085e24c408b83f301fa48bc27084c901fa045c1f39243008a00a41ce80f308b6492c4a3928b10d64a9420283ff0f26168c1e8494781e600a43df811b02c24742498c4d520d505ae4a390630c3224c40b5494f8cbe12aa4a3c0e7271248e44a384d7247d251e4989217038647d40cd9265219600c42e382bf0e4201cc26092369263135491c41e983ce07a200dc73d0035122e2e19670807f1d5401f43d987b2122a38ec43d0e390f6607383d8925b1d9c49646399262161431c492b8402253a063c651018d1eb614287ac92534b447a7492386fa484234dc7750d3500fe3b0803e91c3073c9a648bf8a421b6245ac8bf28c121160fd81fd03fe28823d6c7ad03c51f362af852e8f5b15a487146ab847a0ceca0f469d8d5627ca311c6230ef21dec65d46239a1a1df465f41c984164f840e4458b8b16431431190db0d3a10c42158fff0de2433a38ec3f708da128a378c03501ce140234ed0850b1643147b790d90d1f00ac21bc3ef086d192e1f595251bfa22d231fc4532995188e2c5862309163ffa311d0d90c7e162c8628f6f1ae2188c842463f8b9e162c862863f085210b431a8609219d18fe2c580148c670b640b146239b1242b2245c03512de405422a85cf0916005476b8365125117e603e80350f39162e26a90d48a8724ac1ed404da31e01344d5450180fa441a0a8c15105c512fe65582f518990eee06e93e302c90eb6a7b8285002a113c72796ea87574a1ca8742cd987a0a14525427f8062047497c92be838b3b0c6ad81c48437149c9f241ef859a1bc20f4c1e503d226da0c9c50108bd06463c1821a826b0b5438e40c9a6ae324a00dc569050a438c06487410e7215b42b485550abe019c14283e7026a0dfc98f81e5032207bc0c9965900460eec2c583fb01ce143426c85cf1dae09fc756821b0036293c34e83aa8037019c06983ad142a077c311801b234610b48cf43ad80ce0a141d6864b24fa18fc85143ad80ce0a147c09588826b0a040648569050a173c319856d0aaa157c1f382790f3603a407180e7134e019c1428ed70c6a1824ab385f90e821c640698969026a0eb4818912d124649f409087cc875b0eb416b81531e5212fc2a1868f1f823ee47ba86db0b8219ac11185dd12a11a3e71996ed0f521eb43d89273116622b4a8791050db61a3a2a1d04512724014827897d24e623821d6c9af09fa246c9ab809b1272338a09ac7411d6a47b47de9101209601142f196ed0f524a2c9398845286a13ac16b827e8193157c2aa85690ada1d0439c821b075a550413c813509b21bcc271810d00ce0a1406983e70b9e0b24871848501ce4d4c2a180e10036248c93e894724fa4df4064401b9e9240f480190330086006a1d6c5690ada1d0439c83f70e661554379821b00ce0a1431994d904f225c4b7583ad07020dfc96b8ad716da39c24b8c28529b20b541f984e91c2a0eb210dc21b07290eb61428485075918ce319856911811e6e35389f28f33186c12182970ece1d84b06476d8b761b8c063465b8e7e3c6a30dc01d0022090c48344f3a55a0af4279883e8b4b58bc08b45378a6e3c74174445b855a3042221c2bd11c90f662268663202a51d401b876d0886541432d856707b111663658f1a82c73e7c22c81632dd6460c22d902f006a30ec8ce89710856390c8c6445ba3363e7c8b881632dd6460c22c90ed002a26fc21883f52339116622c845b0f120e540ed816322e245e47cf96eb230609dc8cd895321da0c944df8a53085244ac7b28253205d116e0b1917108b23e7c97b96eb23060a04141919b21da26fc21484ab01624674298842b205e1e648c64459a336058c7cf96eb23060fbc2e1845904ca55fc876445982c65bac8c191711f3e00ac8cd90ed002a0fbc02185dd0512034c03380630f521ec493988ad2a1e4c5416b94de82c7466c8b88f9f08b246740b1902f0a6243b44df8dc32305058e07385a50f36116c16a8361051242848b889831f3e00a40b090ed008645c4132918f2336186ca8b84a50fda0f9c0b14983a2e23e7c87689fb2336186e214861a8f373e7c056842922e2466c876861b889e26fc8c145a58b4a182e22780148b4b116c85082ad015a066c8b88f9f21da00540148161008635fc1f385a488b704cc99d912b059e11648ce825522f1116622d82d50c1640bc30d879b23061164727479b9f3e182c817845b05aa186c3cd8971a1da45c44df919a8f3710a4aa4461b8c16039c817445b8c1640bc30d845b0e82367a305c60b2256094c92b91788c17) (ReplayFast.packedGroup 6 0x3722490cdd11df23b3c319c5c90c6310b488896f6804317240109297253910361f4840c8acf4b241e64455889a35fa21fc663202a51d42bb85750ace156c6a540fd81fa3cf4318843f1bba198c319443f887e3c0407e89711e7910fe21f863108aa35fc76d44559b4610b4490443f9b4603f479e842908aa113421f8ddd1db63c04490d6f7252220e46b88f368c6303f479e85750cc60f646ee86310902121423c8637107a156c0cc80fd1e7a198c3188479090a18dc2e7896f1e020f646ee842d1db62474093483d8aee15d46a5463181fa3cf41ec8ddd0cc615ec2bb8631091a24842b3883d1a32026c5cc483d81fa3cf433183d91bba18c42a789208c6315ec2bb85751a6a114468d86370136156c5cd40fd81fa20f4318848d0aa6350a318c0fd0c623c043788ddd1c3e095c72c483d81fa18c478085b31db61bc46ee843108da267c2bd857519fa33c42498cfe8c63267c4d08edb0b8e190421585a31bba215441e863101ce496c2c549a19e6603f24cfc3e71e6e267c1d68edb07de368a4cfcf370af637746d183ef1e563b6c4b484c31e023c6426c950924f2162a07eceef01fa3cdc1f48edb09aa3caa07ec0fd1b4526762e383b481fb15ec2bc8045079e212442a899d1bba03f42d186f11e0103f64ce8ddd1db6175407e8f2a933b15ec2bc8045079e4a2c41c884910aa009ca848f0113263b6c4b48f2a9327171c9a246958af615e402283eb079d168e215840a877b092c2d186950b5e16d40a483bc929351b49ab870e928f30bc3128c4492833a946bf491d89aa274238ac16b2b3918ce073871483a72dcc2b08cc882cf017c101889111261f2c31d816703a618ca48ac17d11d123767a18f5b1e823d5c7a388f71e9115be2b78a5a919b40ec7fc906b20de403447b9028917f0a2432a82748327044c14340338066064a458c033128104c601981308be700cc2f9429980660a6211bc033046d020e01980828d0300cc3404137806604da445c033129121160198e1c8e1b00cc38641bd806606f22edc0330bb5097e019825e813300cc04c403f806600fa410c033156d1e7e01990e08c1b00cc306476b80663d9a081c033020506ce01981b2835f00cc0d7473780661cda3b4c0331cf91d960198a1c8eb700cc51a474980662cb21f0c03307c10036019800c8bcb00cc2f243a180660e8238fc0330ed11c6e019875a8d8300cc360469580661a5233bc0330ced19d601986748aff00cc2bf457d806615f2277c03309dd03ee01980fa88bf00cc22f41f7806607da36ac2f316b11a5e1458687021a0b5232dc2cf0729196615781628c8f024c5c2463384064fa2082c10526a5180e1598163057e426415acf5f07de4272159c2b3056a162a175cad105d62b7a2ecc7490f6516b62b084a68b03086445f450584321fba0f0c46d03c1140e6e3894f08ed11863928baa850f42cc2828f6308c242d414390b70b023fbc21885028b030a1c85b8581216a41ec6c490a28b0327044a3450589aa42ba230c3ef21690a1e7b1828707b23fba143d0b508c242bc2e7808b12de0a1c281d0a3137e41ea230c44d12a242ca091c12318260d1c5a542318462459412990748837143c28143ab8bba0eaa1dcc6db0b150eb62ea8116870701bc2fe941a83f719b40fd43098cda506a0fdc60303f500ce18484d500650e061ce806f08c10dfe36a8915164d0df6422968512390c2e35f858086130c2c6ca830b061200546bb94f500ce16b46b2837d15960b441618da111ee35ca1bec37f07021dac1be8ad70cb60daa185c30913262b2c1c0837d0056010c00a94f501a6019c20d808b075a170c1f7838300c6530c36b87a90f6249cc421950f07722b5c1858f0887730b0c1dc43ada9ea019c0698acb1d220eb42d68e0929fe14143d88e671086541c9568f348b5b0e041be82cf2a9e311c56b450595960b641c08161055e23d456482d11e69106e184801529ea264c3b2841b01ce373a20dc06701a62b2c021802b07020df41f7838300c61b5c3d487b124e6210ca8783b915ae039c6d943b995960b4416783b90c663a621dcc8f30db637a21d6c08b07ea44a21cfc6630cb10dce56b8067288d0c261b994b3061235ec6b782531c623582184c99306e60054a7a80d329660e6456582230056010c1848e911c7a39c41f7943704a608fc03187651b661ea472d83ad29ce1e4a184c99306e652cc00a94f501a6019c56580432c6a3ad472882530eca373c1d683088707010c01585c30bba0fbc20d430995960dfc1c08eb51ca23824733816105b20c2456c43738b5a0054a7a80d313262b2c1b987650706366c1cf802b00860fbc28243838b862b2c1bf8383127635846bd94a904aa35ba1b9c5c315960dcc12c893b1af50dce1bf83831d6e0ee41b994c71df916b67978eb5002a53d407382591b9d0ee65658d9b137e3a521cfcacb1d5639aa08ac0f102290b8625383b9095109ae1cf80f31bad08c612a8259203d01062e2866d00521e7c479963f0e3e1c6c41c8041107507ee1ce807528350676758871d1d4d01ae01883990cda03c4218869711a2239413f871f0e3620e441f81fb033a05dc45988dd0e62527c09e93f70d7e2084412881f1022076445882e100d617ec118415f80621e7a057c035015d01c62a094308083222c0af81fb02ee1cc40bd88dd0cda03c411380310732)))) (q (q (ReplayFast.packedGroup 6 0xc26d800a8007000c0058ec900e2137c6f9407180065bd443688470b99000e0018839251621ac34a96f50339000e00585770af201c4b7a84b50966000c2ce83b507d6364426f8d6680e321b4423869500e206766c88695080a359a038c86d108e1a540388d96833303f41e681990b22067420d8e05076301c478f419d8016066426585911e0e002c0cc83c908da10f42a385950b2e152400683e1093249ac1f38591079a03f40ce8e051e4a10c41d8441b8332164477243c9833216440ce80fd1dee18c42e18f1e833315dc2ba841b07922e8c2bd8d35033a066423f80931521106e2a98198881b135c00541998aea10341e4819d1a5215d41428198881b103404d819c881b0f242ba840d14720a145d2440d833a15d41e4809717210f262b5800b081a1cf42e580fd033a15dc2ba85571a4a10b426b841b07923bda20dc5750aee06741428097152110362ab840c8827199422f440d81fa067400585770aea349421884d71e4903f607e800b09ae3b22205c2d12dd50f3e1e7884b2df23c1a202c4df00150f36272800a833b002c26b8dc881fb1384005407187d2159c6fd400b8016101403880fd0992371207ec0fd0aee002c20283cd1b524a944378855033a01c42068d7e833b002c0ce84051bb201c4214843b08163702206c00b080a01c41fc8dc8880b01c426a80710992364478f807101fa15dc2bc8f070cd6380c77283f307590f3e2bd85792de50f362718071879a01c4764439f81ce111a038c19d079a3b541cf8071079e070c74f80e704aa27ec72243cf879e00d41cf43cf879a01c41cf84d91be6067476a80fd0aee130476392a510de21ac42a88b725723a7c2028e4508264e6c76043cd879e13641e7839f00e213341e6871d081a359c1f58df6881b10341f483eb1b2d103638e819d01fa15dc775841b254a21ac45b80352572390c75143cd80e20f3c2668541079a361c1f78ef8879b10341e64541899a06746ce83ef1e6113362c8819d01fa15e42ba840d271a133420d83f70e3a33d4681892109f210ac78944cd81fa10349c684cd098237fa266c8f31072130494584bb8d2a362a20dc4c11dc10f3e1cf807101fa3644015841b1c0a0f3c25d938d11e63c1c41c854125164b9c34a846d1dc9106e6c8802b083612ee1f78f1e883703f49c696fe881b00ac0188d66879f06747928e051dee00c41e6439f801636f41cf8da91b92002c0ce8dd9006203f41e68dc10e3a36fc2608dc5271a0fac6b143cd8b462144ad2439f801613646e440718016067407e842908a610f46ec8dbd1b82168c42b929110e220e49568da92dfa5c02005c0fd0e9615e42ba839f0b8a002c01784312df64afc3188839251601c4778843d1e0e164438e8d1f1dc24a3420d83cd081a0f3c6368d2b11ae2c6a038c0fd073e002c2e284310c625c242bb8575087a150431984cd1a49002e038800b13210f36288951080e30f3407e800b1d8201c476396fd10da211c21e84bb1b8e11b475d85cd879e388a25dc54d073e0f34760843d286212ea038c3cd1d820e7c21e80710977095c72243cd81fa0e7c217857b2a12215c005899110e25bf476383cd0c6610bc2bb84bb0a9a13362438d26897715dc2bc85752e22347a1e6c57b0aee15d42b585530aba2e8c69a847d08fe0f321e7c57b0af252d21e6c09315290e7e0ce8f25073e135476a439f833a3c940ce839f1dd603f42e486310e3a3bfa1cfc19d1e6200bc20680fc8017067407e8579079a002c1fc83f71d760654767839f1b01002e0ce8f25079a0f9c07e857b0af2002c25d8ec91dce365c02283cf109621c4b7e84c91e1912ee1f98ece801703f41e685c50af23b241f98ee51b22002c74543cd87ce067401785cd09760f347928ee50ace264a1e6c5cd099a0f9c07e802f033a0f342068eea879b1724320802f0862264c41c928b079a3b7c2bb85750a82164421e8d24897713340ce883d097610c4798483d8af615dc2ba848d08f2154c69a44bb8af215d43198483090220f425d8d1e8c6715ec2bb85792e1a345a2e6c4cd07ce0fdc07e85c90c8206742bd85771e4a3bdc218846d0a8210f468c44cd87ce03f4017938d033a3c4c4c988392516133477083f71e0d13361f383cd1e19067607e843f033a173426686330b9215e46da8dc907ee37446df800b1ac518ce0ce84510c6621244b8c6090b9e18d2424c57b0aea0a1424184991a36025c54446338cc603f42e684cd0b9206741f3864108a218dc3a08ea70b9e54741298e468b9b06741fc85cd033a18cc4b78ef68c670fcc1f38ee50af615e431983cd079e01146cb4633889a212442a841313423932266cec9033a03f42bc83f71d9e3aec6c085c1073f002c73c419d88aa0e7c266819d09b237ca1cfc39f01fa172431884cd033a10fc26c8da8899b173c228839f033a115421f80fd12e213343198ec72dfa21bc42a8413133e3912319c0fd087e0e7c3198dc892e337cc3198da8924315e42ba938d2e0a340a1cfc971033a37e426c89711ded067622a8971087e03f4490839f005a26ac760840d1dbe114492b819d04a6268472349ab81fa10fc4b88455124217041cf863108a226ac42b8413134239124d5c39f12421704318857710e24a9476384c11d9126862e7899f8cc654721cfcdc1133e215c2098db11b921eb41cf499f8aee21c49528dc50982) (ReplayFast.packedGroup 6 0x15b4082873d08b21b5c33188c100e61d0439987190abe1e6c26a84d907b6018c3d68191024e0ab4227819f11da2e0a227d1ab26d2467a093c123054a25542a241058cc601cc3a0873d0ada0364033801b0f99036605883da81331cd405e40738abe198c1f384511b8e230408b80730b9e194a039c6c108a20f9c255806700e614bc26a84fb017501ce1f3855f0e721cf43798f1b08b25b6406c862f0d8a1b1c2aa84d90ada135426080630176371c09384ab08da119c00c962b12fe03a44c186d70e821cf438c8099020a0ab43168693117a2104039919f04a644ba039c5c9255a4f1c04d807323850e6e31b86cb0e6e11620dbc2bb0572162a08bcfab008b474402290f280df198c273404580de01148e98663022e46cc2738454822f045c037804523a60f6481d86630086170c21694c301a6139c2288542822f01bc02291d307ce0fbc22a91b280df47143ca806f12de474a037d1c500de1bc481d40458bfa0112037c027238a01bc0db839b1072264c8d985b32376045c963439ba38a177494592732a2e099422791b30b6646ec1cd95151d66047a227c3991d66113a0dbd1c5011618640db91b32bf635c441c92732a2e095c132844f8c2a44d20dbc4c909c2472c33591d480df0fb41f791bb0b6646ca022c06f036e011434791b284d70f243c94045807a0114b75903b04b2469433882c3256e4752037c1b7073a16fc2ee804304461e543f188411ae246cc02296eb2076009c03782590f424694a9e82c300c603c48b541b7885e40ec21580452365045e21d92990c2a11746f140458f2a113c08b8003036e46ec92d89fb008a018c89a8029044a276405696eb00d2066c156826b0992472a0dbc0e7207647447d583e7050a034c27391d30b7e06dc8d995fb2b0643ca0dbd1d1050a139c8e985bf1f56009c06983f3129a46ea0d6c1ad036e07da042c561017900ce2a380852d82363c019452b817a30bc1a68d2702fa2a0c68e80b910c9146e63c8b048a1f1dec3bb8d58868b2cdc688805f15350a8e1518345054d140e066858e8a0317941fd44e789ce116e228845a89cf114493586f3071d137e01680291e950e3e31b926b0e8202c2134c269071d134e78e82e4813f027c03d8077117d132e16c816101e2132a266cdcb2536241a265c11b0f7e0fd693981771bda50d2188c17b03b2209418843bb89c2162a031c06307764292031c4cb1fda018c8558451099a438c1fa908904a6428a266c0630cc642aa265c06307b242aa031d0bd1ec242a41f7899d10861ec441c927300c63d848548431005e10dc83c43bb89aa429a031d0a920f2010ca8b950f00c6019410180b7027a0eea25dc48f12810f5e3be8fcc84d359b417e8268871f2bd4647432f86920cbc17e8cb2852f5bac00a427d8ce653f470b418782f608f444b40df827e080c02f8186817b134c5b9827d017a49f45c840bd81be134c5b9877b04fa02f45c686bd052e2ab40338a3704120e3c41788c7172612645c086e510f208641eb83ed09ea04e4290817487af134c5b98297155a09f42908faa852f037c05e8b8d2a6e13345c0427d84fa037c17982fd05f22d6c5568b4d07ae0a5c9a743d780ce28dc1eb8b910412037c3bd838516ce24041c6882b103a0524171828b258612ea1ebc38526ae0cac4b18900817b037c2698b730996037c05e8b9109a620045b940bd81be134c5b980bd17024a7c5568b93050a21cc51b40bd81be13345c884d316e602f40fa8aac84fb134c5b940df97260a0c06f8b7326ae0cac5ca834906822e5c1288b4c81bf2e545c88b93050a28dc24c8b81090e2e2c1eb8aad00be080c93f87b510be02e428f855f172e037c5b9827d167e533426f40df87ae2ab43bb80de89bf0d7c5c640df81be0bc46d68b5a87af14ac3c383d71726126424395f117021d7c379857d09c23f12269c2831725133624c8b92897715345c743d78d92146ca958b92817b0f5c5ca80bd17264b6c26984ba87af2dcc1eb84cb85e6054c5ad43d78dae132c1eb8b9289971464a888925097714640b943d7972a1dec0338a3704120e3c4198867077e0f5c5c593d3118512d63aa83930649049e3d681270f3607ca093c55f024e07ca259c4ab122e12a2256c067050a2d7c55882f116f500de14284ad08a612cc01b80148967114c37980151282558a01bc0ad006e0fe428080ab0ac201dc28144ad8f0a12b4259828508a6228c23392ed0dd912ce1f98014895b114c14288a30a46143c1f185a7022e0052233c75f0d9208da223c1e1105510fe079921e88371d9c9dc440d95662aa417c8aa2880b02dc0e443e980ce24ba000c0010a650106000804080d70004035429380020a4a1e7c00125510f360008466879300043ed43b180021f820ecc00103b1078600087a4833b00043a9419984ae45da07ec80f039e303a038c4fb03c1000607e840d0332000478f8e8b1c5a1bc41ec83ef1b123bdc4e08f2480030ea40cc80011b22361400a83f70017039c31f400387e6045a000c0710002000c0058f0709a63812038c07100020ec2038c0711d92000600584c5000201c40018ec707d23c32000c00300e2067476383c91de20f342e3842b000212ea1e6c199087e3c4a1e4c6f103310676262800a80e3002c26d800b0006133c78340038332002c25680030ba201c427381171c0a0f9c1e78d9080e3)) (q (ReplayFast.packedGroup 6 0xea42ea895100060e0c93b83e104f611ac082844f06fe09a478e84d30e1a0b2c226872d0b364d5c4d28a96889b18e42268c931e0a26943128a22889b11342c7888f1126216c31d843928fe4fec3128be8889f0d6c16184d304d10416305810500290dfe503945684fb138416a426984fa26bc1348a5b26e60dfa226c77d1a9d092e158824a888f0d44434407187ee01c221bc14702d90ff63af83fc886b06dc22b433980220ce2219c73f1bcd07a60ed81e88107079c041441f859e0b442c544178ae6117a202c38512510ff63ab88b087c308ac2d243dd8d3a1f0a041c1db01050ec60498a828737025c04d8a3a8667024c5244251813602620e7c097013628f20e6c465285a073c219888e834716fc1d5416582fa4d320a0c891111e1f2c3e88165039a068a042cb1d0506021458d8afb24fa0e6c1428a25010a2c6c57d948126ae2264195883506660d24590814104a21b2c120439b850a28940428b1b15f62c7c4008e8526ae232c48d8899065620d44b1833395f62bbc48083330ada2c82042c39b050a289405c8afb07622c7c3bd880f01090ec648e80148737121c58c438392a25bac6bf83b107360a0c13d891d0706120c142811716d2246c1ee8ccd15f6330c5e68a6907921de46cc840504a6095c21a8f0487bb4d5c195834712c602f42b68ca48793333457d8cc309722f321d8c9991afd0a660988298873712646bf438389aa01bc6bf4339803a01ec483433788da371c2a485470b2e165400683e0808b3e6402281611f310c26b268f1115aa0be459b42eb8412080c58240c3a69e1b344ac40898112317460f82ef19d50226061808885bb164423a8fc48527143c1c6426b97560bf455842679e8a0e32120c7b30bb20baa11fcab305ee2df2112c7170a0107ee2d385af2191061e3fd881d030d04de20f86a1084103d6078827e80eb2aac8dc40418082198c03981e280db113422a895109cd0106036804100ea40ca020c06d1e9207ec036903f0b8e0e6480b85ff044a00ac1f7804120c2553c70d93790bba010c49d8267061e0c24a8b9021047e19b416e889b28361ea407a829300c901060fd83ef005601b481f85c70732405c1128def0482010470d867100264de40218137204203c41879517047e1e4c135430f87de171c939826b914a5c92133c3ef0b8e1f9a09bc73f2c72497c36b82d70755010603681fb07de090480b903f1bde0cac47988390082408409b937880830adc0204241a07e37bc19582ad05a20b0c70d8041204107ee81e806d9bde01b470d840b05a219c4aa78e29002600940319379217e37840fd913704ae475a0fdc39900860fbc0fd92732a1e0b5c92f824104ae5c84078916e83f71ea40fd424187de010c11183992272448449d899301e202349cb406d80da38a403ac075020b254408b406d848209ac7d791d700da418475082d7020a4de2036c26b227201b411283a92b0a475c7d7802f073223cc41c8843107649cc3d8927b26f24774021950f11fe099c3c996ed01ae0f22135c2410862095c7bf91371ae220e4939830900c610c46b8883b24f620e493983ef0b9200bc1cc9379044624ec021950f11fe035c04680d504d50c2675082d72a1e4de2120c02f048210c412b8f7f226e10dc9bc4241a2de19b489c82251f5e172401783a90732475cac2937923ba010c2ee82410fca226c3d881fb90725bb404b83b2826f49cc2ee950f0b060b5c457903880eb37bcb75840b08760b0c16793791c36018c1118137207e3d2481e9037202e4084b5c85c500520e7403a80f1061104de111802d03f6095c89b8f7f224244c4078866d073a04da0fdc2231f5e475c89c916f2392170407881fa82cf059ca0b42a98dfa0a3419c830e849705dc93982d91c1e001c250403b80764bdc910873a80774c0401d41ed825e5baa0c8c03902e500ee0c88217072a488497b803a837312a40dc84aa8077085c0ba814704ee05cc96792df25fe1d64033803b1e2a0f8c2d7925b00723a843a684b50956092c9d7403ba41e05cc0338fc5007612a4255874d0373105c23b4191822e06440b992cf2a9e3a84901917523fe25d487f4191ac22085c28a833704ee06440ba8217072a1d643aa922125ee019c0f281ed064e18542844191a5be085c1ca87550eae4ee496681e5028a0c94ab9876482bf111c9774137804e16fc1c1412789f2550c9168ddf07ba106450940218db60082082c3fd119d03961d887ff04d9036600d86630abe07ca062c01d0c360aa200dc56900e61d040c8801b01b2173c062873d0e721b0405896d90abe019c142856d1c4e18d430486b72b6a0efc25687bb0ec6162466d851b186d031606c86c100360314033828507361b4c3e640d9850a173c76b40c58e7a1bcc2af80d90c120a1400d87390e3618ac30285b50b5e019c039856d0e820644399873d01621b4c6e395b5018a24b41f1896d00320b8c074954503721da206cc5cf050a585a058c067050a0382039c569022e15b433187410e7a01cc3cd801b016101ce06c866300e61d0439e871909aa128c2c881f30aaa136426080630b9e041476b80e51c7200d4360892d0e9104168209031206640e415f866b02bd036609387410e7a01cc3318739020a5b642b680d91182128c2e78ed70c6a054c30481372acd049e3a0873d00e6198c39c81052db215b400d80d8820b) (q (ReplayFast.packedGroup 6 0x4bdc80e9269050600cc4c8816f085204ec2af856102ff204c1ed906c827710a47e28337027505be2b092f705024074141815f13e215740b7415f8aba0212019c28125ee4074141848d0066102cb7585610586057c0bf808482bf0e6c466403382be0fec240848d043e1e3c14092f7203a49a4141854d0ac200cc334852a806700cc09b415f87f612042468281043e1e3c97b901d24d20a0c1b0836306aa0b442a684e9044a222c306815f0cd205fe4f8816f876202f20afc669010905560be83cc82334bbc0e3928081af1dd44709440815715b4055823b0ac2083c09587ef18b6055467380d7011633a408c8c8b1d864c74392833d0c263074ae08173267212bcaeb8cc92476337a08cc0d7015601ec2b0812b041e046460e835b2c2210dc48c84d7104104662b08ce901ae02ac0aa8ce7041e04ac3f78c5b0d7e022c177957919d20d3c11d88c50fe6096a055c12b1232158409580d700ce29c405581730232322c0e1856d09ae33a416a833d02bd0466b0d8003045624fa055c56102de3324107812b0fde05546738c1d015650540c686f719d205141a7811905460c82055c56102aa083c09587ef0d3e30740b78c5b19ce035c6458725051a33a40bf80ab0cea156c09c8cdf066a0b7ca3b92c282ff00d406b40ab80ce02aa0b7c12b01ae0284052859282ab05fc0b7815501ae04ac107856100ce06c40da84aa82ff00dc06b416f825621da0aac1c301af15840aa856d0aae15ac6748cdf19921bec2b08ce9183a035c195806714e2025c312821b19ce4c6496c88da82ab12f40aa415f8516155c2b58cdf19924b0c04b8625104a05fc414823b047a11a45e8918f19a105562b08c5b01ae0d9c674812b041e05bc66c832b00ce29c4b178cbb0ad6332404b862504c61fd43fc88790f7a217406d93930871035e0958561113e035cae08c1c81af035c156812b1346063c44f820f26da15840cd856d0ad6074c19693010a4e135c26a8efb074a47a40de84312411035e1568561041e04ac9b68c8b07be227c2b68155065a339c2938c3f18b6035c146902282ab1584107812b26da307436b856d1df60cb482784d72091046631287730e320dc42b0820f02562af41e088d9118e1fbc34f8c5b0d7e1b82082c7450b1103b611d918e81af13b434040d585760ac489181992045030e06182e880fb3c1408b406580060a0c00a829700fa041406a80d700ca0b3c16882c3055a237407684c3119903b607690131fd20c6480540ed8bba03b436d88fd0cd62652076c16320d20b644e7950e80cb000c06b806501da046208dc4d51c8104664c784d52c2227c4191904881db000c16980ed09ba41b4169906f02324122032c2ad0452000c1f384bb00ca3d647a18f4b0b7e5c9445288a902ee22cc0aa8f5b0232046a0aad317099e3d1c4788f5282373d047a58f5b257213247a9406587ce08ac114811b00ca16fc27081d50fce05540b082f505e2162c143872119dd05562df81550052162c14386db0e42057a0ead013200a3fa436d872102c2057e3088805167501967fe901102c200a4021806502aa1ea42e0927320ea128498b840682370b4ca2a853d0b7e046c08c8129a00a25d481141198db61c8408c8cef065e0bc44b18c848237404c0b182d90fcd046636d87210c2204a459d40d7800624c206ac105052e09ec00a80d501ae26441fc924881af138406b8027055a138c08c82c30236057c4c883f921a1057e161899102be14c4247838282bf0584013848f0b8a0ab41c1862507a1046e88e81630996162a08cc2590e0618540b5844b0705035e26a8fdc81ab005414b810501aa1384a9082ad01ae177400186db0b8217bc45288a9049622cc4c883f9091e0e0c24b86930586261206bc99107f23dda06ac297002a035406b811905a226441fc91188233046408d84e30775046e086827c82330b2c88f82592209035e0828297002a035c0b0810d0db60a144c884bb07f2123c0b98383012e28aa06bc0d5052e005406b82cf20fe264206bc01509c6035a076c4dd0de5035e8418259050d03560828297055a08ac00a85dd01da1b6c2e085ef114a092c06a80d702325154143825909aa434a08cc68705aa046426e91948233096426a917481af0b3c1618d5c81ab17742e086db0bde2294939950f05b60de445488b3115a206c45587af0f8a0584a7f830501ae035434982e702be0462076c105052e0ab408d82d10586107c0b182d901d9046e00a8297045208ac082802703aa01f4141811b04d2263c26a817312c20c8c900426980860f9c13480650f521ec493988ad2a1e17d416c83f91e0a4c5c8ca426987f2258208dc015052e08ac08281d509c20a5c16a858b002a0a5c15685bf01da0b5c2ee811b0f8249ec3d585ef2e4a23e41f386d7052e00541418285131e095c2b796110a22096436b914523e2197c332803f09de1e7a08dc161004e046c08c80f3033e13248fe40ed82c2009ca8787ed0fd61f143d7881929fe3a3418182ff01ae035436e811b05ce046407681e1033e20acb6741d5855a0b4ca2a816305b2543c3f588071d9a134426e9244820b005426a811680fb0a5c00a82830ad208ac6bf86b30ada12643c08d7f0706000c14284d509c60fcc220832b0586198446640038da215b41ec8285006a182c055807d28b20a5c01b86d103aa022c32f8665002a) (ReplayFast.packedGroup 6 0x3e2060c07105021244242845b020e02740648067050a3ab435984d90aaa0344a18823b018203e619081710109030607382810922121422d80c9003a019c060819916da301438a40d1820e01c43598ead013a0a0407382850082269c060c067003a1214248828102760a140608c9301f20bf467240c18502121422d8067050a4d5c6718b0101a2047c060413780e208a413c80e705020324083845b0456124424283fb022e02c47568153135a14dc2aa813680e3041c03894c8833324044b3413b92ee259a083c281020d04ce19f942d111e1f44ade82572d29041e00e809d00ce389c09981070b0e0a146ab8ce5048e4fcc6a5882d11761fcc9f3866f0df232a409d808b04ba08eca998329043904ee3bb8e5c820f0a142dc8133013a0664083956f2d121dc4446888f16f61fec3f983530276078c23f8cd304f22f4caa8823b05be54ca0f1cc25199504ce04e827902660a142dc8199020e5a24ab78b7b0e1e2f4c446835308fe1fec669955104ae51c40ebc55319c10666142837f26ae33b2099c285003a51b423f849104f202745f78d57174a34dc6728d0b25de213c419882b1952219c3fd94cd2aa2351411d92b50f76114c0204107803a019c142832315622cc49e68b04813b0a142b681e3020e15b404e856b07c902762b5810703ae038c0738281013a15b410880c9033209ac09994630d5e517c44f818b10423294b2c8e410e3a248a178c259130109ae14285bd05fa1c3a0ebc10706560a042b68334820f0a042b6828504d6075c2dc82070b1e226441a82f1020e0cac1c68ced040e163c44c8835071a223c45d828508c5041e178828504f2075c13582070502019c04e856d0b72163c44788bb01c6039c10880c90266155c2b59463020e227c2f9818b045208ac028899b124614dc65288d5121e1c9a178c0e704220e6a0ebc27904d60a0400e828519ca0a0404e856d003a081417881d7066e0d240c78c7e83af0a0404e801d0ada0a143dd8bef1aae063c3bb93e719521d3c0eb43378692288a135c26b0ada039c108833707370d6c0c69462866f0a04033828515d64d5c582426b803a03e2112c5df1c6d027604e80e7008102763d6819b0192034c07382790c2a56ac11291b723ae40fcac291c9005e170c04e83b2844b09e4140826b044a0cac19ac56b033108960738211044909ae073821106ce089609985f283330074142894880e325ac00d86a908de283c3bf845f03320d74074806701925ad41158f032db209e4422832b003a039c1428617087a01c42918deb032d087600e87bb008107467d993691f8106c600e8067066e0eba09dc067050a4624676946919c1032622584e11afe0fcc1fc845b01a6039c09d80c924923f7c926923120da009c2e0864e819304ec1408d7f07f2138408b86f3003a019c14280c911963334695891b26ae16f42b68ead0cb9032609d8d7f07f2138413c81170de61214140801d050a3984b7580b10ada3ab42aa8ce316da032209dc0e7050235fc1fc84e104f2045c379848508b601f4271813b036241bc36d893083630a0408f8067050a0f942b6826b1609047e2178281050a0bf412b81b1023e334a09dc485003a019c0428b6905fa27c412b83c88223021408980bc81f3019c1428b30803b125424d8d7f092a183c2c880f9003a039c24d813a81f3007424d848901f21e1c48e811081f30a0424a80f900ce1254042827901ce0a042448285008208ec0b8cccb17c6347469782051e7104461af851f1f8a4c142be401d892a126c00e828519ed0076088801c822b0a1400d8636803b045400e859109360a040338dad1c82074200ec1150b2a125424d8d7f01ce087424480672b56153400e41158936122424a8335050a126c2c884951afe039c140848900ce14e433492991a22406c1688224803b151c2a484212d1a363c0fb8017003a105a07cc067010a0a1469782fd1995018607c8170805b010c01687af00c21f14157809302290e0e336824b1b4d01ae15b806a86ff0a145d6834719d90d463328790866f019c1428d11197a07d45894225822e508403e86db04490cd6251811684d7019c14282fd04d6026c042433381d2165c255432d87ce10a492e833718150c961ce8628857f139c0f942b392860acc0b182bf213108fe34286e2835b1ac420682fb047d04960d6804f02490c8607395aa860b1c4c19243038172072217fc4d7022d0b9e1d1870b070d064e1a88192810f1dfc36f407f80fe021c23b428d851a08c482742df92e60db216ec2fb022d0a8e10b86ba852f12ac4a78412851b08c4a78427d84fa18747cd427d87d60fbc8c3426985b20fd49414239855e0b6411c927106050196331806484a31e24b6c4225a0de10c4912421fa08209648d541d592be46920e9c067050a2c145bd8113183d071e0d68902837b344417e8cbc836b46142b48cca8363019c1428ac317a60bf45fa41998036190a0c7c35b12c505fe36486af0f12521a0b7c6c90f121d1a04cc09904a20cca081c4350d11034604086db1fc6058486b40818b1605847f34033a5ee0a0c10f9269203a0a0401981730aba157c2b0953d09c61b642d3870725fe005c37387651f8a05fa019c281043e1e3c97b901d24d209dc01981c107fe553ca9e865b09c6007400c81030de616a42af855d0a9a034416e8081090219a43ec40338502))))) (q (q (q (ReplayFast.packedGroup 6 0xf643789205000647d42fe80fd0012103c22e8e5700d3006ca724009801201a496080a681fb0af48d340f9827e0d043ef40e9a1263fec12b90d681cf085c1de40e5812a2eda062c0c501c7006c53e40c582fa066c0fe96e90c8e1f5431d93fb04ee2f72060c37b01c9027602b95f700ce027411582290bda1b8c64f80c5075d027602b8627018e0274057c72b0592054204ec057018e19443138067045202bc39580d1120e0fc40a892f505160b2c32180c1075e32ec19b85930139034e11582c92191030602b80c100ca2c4c03281bc81a31cac1618150818b165c02b80c10f3200443138907263a0ce406395f700ca031417282c904560b0c3b681c50bd22d942f3847b2b2a35fc87189a8818b08ac4ed40c1a69e0b2428240ab80ae14e49dc934f0ece1b34062858108e1019e03280670156048c27f40ab80ce015c29c8149037d019e02b858500ca019c2b681970656258c6a6406780ae019c195893480cf1614032819680af030405580670ada015a033cc6900ce24cc05580d30182153c63480ab00ce158c2f880d11a1224cc1a380fd101658ec243890a81a7188c07e40c198d213dc0d380c12c66056a060d689015702ac5e5827b197902ae6348067126602dc06080ab0ada038c10581a70ab217c4064c097287d03066348067126602dc65f80c90182188c450815a8183157c5b88c6900ce24cc0608cbd197e314c35f8375034e1dcc0738cbb090e32dc32280d30a9a32e2073cb71034e31a403381cd1265038e65c8c6900ce24cc05b80ab0ada069c37d80e301660cac443856b0be1038e63480671266082c045943e81a71bec0be80b7033a0f3c40182db1191034617980d1068e0d245ac856d034d03463bd8067126608241c68833112a03449bf815a81a358cc27b40c98396024c36a40c183fa08245b840bf841212dc9d5927e81630b0cab040af84521c8a00cc019029e0f8a051ca1f149902760968b830fa6325204dc52713a101c60bd81d8803b10a42b8401b8036027493e801b014602fc142801d1a51006e058809d01360a04038801b003a019c2b680af01824d5c22c88ee81830cac1738956817f028c04d80710192039c190855528620102058c09b0d4e0bfc057c09d01360a0400d801d00ce15b450a9357068e06b204ec281003a02fc0338281013a0a14582409d8502027400d8285183d028e2b4809a813b081c1408285013a338405195b316f657640d240a38ada026a04ec5550137026c140801d050a027405780b119ca0a0414280a308fe332a051c281050a16e4051801b003a019c06087cf182a4aec38794690aae331a060c2810036019c1428491114e32f48c48cd304f22f4c1e2815319b5028e14080710036032400e8067050a333c6118ce91612124423f80a305da16e46608cd704f23184ab78bd70bce22343fd9551047637aa058c09d00360a1405882f7188a0274b4480c08163006c033828515aa0d0404e9357018102be04e80af0162030600d801d00ce0a143e440b1815e006c1408904815f0a0400e828519ca0a0400d838701360a142dc80af1996074c4e681d6815f0a041428b7a813b0a04142809d015e02c40608b7b05020a140338b050aa233b2060c281003a02fe1428ce481630a0400d80af070e0074142953b174a0a04033801d015e389c00d8387071220cc3eb953b0162027400e8067050a2cc46ab84470aa6352a058c281003602bc1c38371013a019c04d8085017a044c14380e301d200e438f40af81360a0400e82850ad602bc93e8cca815f332493e8d28813b006c00e8285187a006c140828524fa307a04dc01b050a026c622809b00360a0400e828501a6307c1a493570599026e214828100e2006c064809b013a18941a791a901ce0c841b88a270081027604d8429050201c40648285013a1c3c0738321207e01041969299090a330204ec09b003a0a1493e8d5681370074033809b013a0bdc1a0935716690276140828519d9026e140801d050a027417b8ce5013a0bdc1a7862505020a14103809b28d2155c670409d8502019c1428b05069e0074033828526ae2cc204dc28508520a04387807100360dc41c380e702424132038c4510229006e0608281013a0074142801b1296065a00dc0b100e2006c3d6823b013a019c00e82811c4e041c2378285013633945d28d5516621014b2d9537106635143eb82790c2a034423f95671a5257b407c838b195213e49e58d4a813702c40388281003a019c142927d19d62c14b2d956f04f222343fd801d05020a14058927d00ce2c1404e8b7b00361eb411d8e27019218545e9955119a611fc665809b028204340578922816301c40608281020e027400e8285036202fc05889a726ae33ac6468b7b2cb606d2058c07101820a0400e8067020214bc95a80b08203006c083835d0f5a0324b2880e705e2284207cc0c901ce19a205fc28519ca019c1428d5505fa2cc200dc0bf0036041a05fc071017e039c14080b1008102fe13c80e701820a04083809d0192007403385b7141e03e423f85e7008237ac5b28623126e0ebc0809357275a321c65b888d017e061a07cc107141e039c02080c1003a371c0338281019208ac11481530a6e14bc2368fc5036103465f78d3719ca55449718404818309e407382810192116c248848500ce0a140388137018202c4020823b0c2a) (ReplayFast.packedGroup 6 0x11f460b809328fd016e1d98207012a228405b805a80ab15b4047808b00aa304c60e82e5040e308c92888930c7651fc60b8483183d023e0478c1d05ca4c04195856d1846155c2b58c1b182a1894a34408f80aa1494609405585ca307410383e70766163c449863b0ad6015404593fb020e016e13d8bb080ab155c095820f183a036c0b6814b02e615b461180b306561fbc5fd8c190d860ecc172858f112221e409c84f507da0fac1e3852906f215ac60a820700aa016c4bc897b1836149c0f584b10d3651a44c384d7149e17ec30f88890fc6278404787a081b715ac60e83b305ca081c60a858f112618ec06d8097040d041660e8207159a017c1dc8c1708fa30541d98207159a017c054856d03de308a054c2071692041405443b9983a0ecc6cc820687671de43ba8a4f074a308a082cc1f040e2d2419680b9182e11f40828c1487632b341038c2301261dd4a218c1f24da305c2418c12875f019408343a58a0e147c0e5439d8396141a1cdc06516f50e4e1108107087649820e5c523022b019408a40878d4e072c043438f8a26145c1104105812a04121c6c3412b650e2e4ae913481cb07f407241ef8eea4baa0e4c51925bd00ae2c281c8800300ac00040ff81fe07ba188c37706210a6e14d90c8830f0cec0c3438993b619ea1bec12b0b250cde0218380861715b41b542b38c060acc00483ef000506e648981b8820303cc08042b79ff626fc7f4425f86aa0e4c1c8825e80eb01d42c580630562426483b94911ebd01d615b8163055e01d487b94911f610ade15b82bd00ea3e3ca4890e680a30fdc02842bf842e4ce40b693af0cfd0a0e2b4815084fb40cc81a903d1e92400c2e1864a841b1c440adc45102b507fe82c902b207a23d483941f382763fea037c06f01b1073e97f812b09e106d60da855d2a45072e38881ca81b3114406c9522839715a40ad41b58cc607ca0adc1b502b6148c0da8663066d06d63318106835f291481d415b8cc60afa0a6c1cf017a024c0e5414184fa053417b82ed036904f6ab88891118e20443bc82f5027a56fc1858697291904ee1dc8062826f06bc166412d850604ec0968141041a06f43bd81ff080104b60de813b033215840ad877b092604dc1c5812c83ff06fc1be81bd065620d4141813b2cc220dc0ff81410ac2056a1bfc52100650df60de82f3050604ea096c54d02590a0e141819886f7149447340a396be2eb45a8846116d5006e00d80a2857f006c15f430380360c0a0a6c01b02990a5e00d8296839f006c0e741b9803606e21bac01b2bb5026600d80988697006c2664345803612ca19fc01b06890cde00d838e85c3006c1704335803615ba196c01b06f90ca600d85ac8393006c0e443218036108a17fc01b127d0bc600d863885cf006c49542e580361cba0f9c01b03e50b7e00d8dca85b7006c3b742cd803655b2144c01b2e1d0a1600d961c8503006c4ec427d803627fa13cc01b13f509be00d959284d7006c52d426980364c6a12ec01b0511088600d84a8843b006c1104211803628a2103c01b148d078e00d8a6083c3006c53141d980362a2a0ebc01b151d074e00d8a9483a3006c53941cb80362a120e2c01b149906fe00d8a5c837b006c54f41b5803629420d8c01b1475069e00d8a3c834b006c54d419d803629620ccc01b1539065e00d8a4282e3006c541416b803629d20adc01b147d054600d84a4829f006c253414180362a6209dc01b14ed04de00d8a86825b006c5494123870e000a090c1ff052503d61ab9255080501c61bb8070806f054c24e852e8007000ca938fb2800700dc07a82ad00063d2c09b82871f4200242e18fc10db604847df88d1107e22cc7748fb909823eea090c3a90036198c22895230e32157c0e883e703e503d60018f4b026e0a1c7d0801b01ea3efc33184512546548c7e0856d057a026207ac0031e9604dc14380090b86234441f88b3006e3e840048fc10db60af44d881210de502b61fb801b29f100de26b8fba800704b400d925b08a600dc0018d7f12a21f7409140378de23edc229842b1f6625447dd40039f66114c00485bf1f42006c01b8003015a066c07a8fc10db634ba07ac01b24b60a1c01a9563262e0ab407a8f90826f13647dd412d87b23efa01bd2ed0de600dc00d89f30c7d0176032805c8247075404241219dd213047dc411f9f760ea4b288157086216fc1e5804321fd046613e917f22f60fb47c940f79eae09647f140e386f61fec43a826f0bee25f442994790fda078407b87a0818b22d4ab8405d803603146858a7d0416038c68381191a2612ac928856b111e01745c24119818a04562b48107803612aa062c0e31a0e15845c2855d0abe33dc6898107018a32f2083c1ff184204641a5842f27e5038e2a680e30aaa344a071c0e31a16155c0e68b8481fb3f1c860917f221600c60b08030814f189c395406d8866127492f406b8a763a3c8ec806b22d900c60788268801347fc018828709ae130490391fb00da00247de406d8b9217148f2806d2409002605391e50012029c08a80fd020e4794218842d240a47d43318970822b05848d34107814e479407984290202469a07ec0f323ca03f4472410182c2110a053c68709aa469c4d2889c80db198c036403189b247fa004d04b00120f64378816b2409002600d904b24b60a1c0188035255a20e442192910f8e)) (q (ReplayFast.packedGroup 6 0x105c97b832b038a006c10180990896120402e805f036a0e7c2b0854d08be07ac04a817d272102660da839f0132006c0e2845d0652117c2a6809503d64b84442863b176d026600d855f07e9023600d80e30a3a01bc0468385091a0262071c0e3036b157400d40e38036157c0da8385011a026600d855f070e0dc423f80991e164132046c5610037103c00d808d00aa038c0fa8a4f010e5a241fa40e3882e023402a81c5081e1d8c22f80e30436293a071c20f02561b5c7428899106a4b443f78088811b07142078277089e12a4527808d030a0e7a046c40f038a006c04684170a2a0fd42b5845a81bb082c6189570811b12a4527840f0ef209dc0e2844f016e082c1e083bd0036056c53f957100ba223444987fb10be18ec93380dd00b2014c046847908964f4caa880e304ae094c17a91a889530714207801b010e1e241fa8ea908b7073422f401b8956103c2548277089e071405b819b003608040e693fb07ea1ed41ac818708b512ae0e2840f0952117c1b283f506560d5c22d86fd110e0e7c3ba84ab04ee113c2ac81eb277e4cac41244ab881e082c0e244a98656103c9ab8054894f10a41d744a58a3e00ca251d517008627f2250c0110ce105ae2aa8cef02d615346738557039a2df224dc96515d25a42084c59f02122c2c33380bc893308440e282ed0339125e1d880930349125609d90d089270c2431380e0892343d48db864b237d048e9308122891f0844049840c88eb121417e84748917003c00b874c8913099412e448781160102051c56b075d019603280a285070194141439380ca0e4a1c7c065071d02b603280ac8037019400d433380ca0cca133c06504cd0a4e032829285d7019417541b980ca06e2184c065061102260328088890b01942de448380ca140a04fc065013d0d160328344867f019419f42e180ca0b821f4c06507d111fe032894686530194194400b80ca002a190c06506410bfe03282fe871b01941c6447d80ca1932066c065019911d6032870e88e301944d3446f80ca27d2070c06501c111ae0328e6088d30194b2d446780ca587a232c0652b95118e032958a80d30194034446180ca51b2134c06504d10976032825c84430194110421180ca084222fc06516a1078e03281e288b70194606445780ca2daa22ac06515e511460328cae889f01945da444d80ca2b0a225c0651869111e0328cd28887019469e444180ca34da21cc065164910d60328b36886701946a2442f80ca2e92216c0651a9510ae0328c7a88470194598442180ca2faa20fc065194d074e03281d283a301940e841c580ca07120d8c0650361105e0328ad488270194675440f80ca30f2206c065156110260328bf4834b01940d2419d80ca06720ccc0650331065e032819682e301940b8440780ca31ba202c065189d10060328bc887eb019462243ed80ca351a1f5c06519510f960328bee87c301945a143df80ca2e721edc06516bd0f660328b2e87a301945e043cf80ca35421e6c0651aa90f260328c80878f01944e443c580ca272a1e0c06513150ef6032898c8777019458243b980ca336a1dbc06517410ece0328bac876301945d5415180ca05420a7c065029d0ea60328be2874b0194697439f80ca30ba1bec0651a410de60328ca086bf019459c434380ca33b2185c0651a910b960328d30858b01946ab42c180ca34fa13dc0651905088e0328cb0840f01945fb41ef80ca35620f5c065187106f60328bec82eb181c0de412380ca114c0a741218d6a0b8a02bc05702e504768b18257249d043e1be8408820f16fc3f3410586e2048a072d20d06260b1418540db87f63f1402e40a987ee045a039c2ad24bd005608b801509aa3e8a00ac0151f5e056c2ae80151f5e01cca91401587523dcc7d685dd04463e8c2e38399002a499485e86f11f4e10ac2fe83b71072210c44d87c701523ec43358fa90982045a054d26500c600d4b6b9563262e000c1568f8f01e2095408e8f7f033639b200acfa31f5a3d24468883b24f600542458fa4802b3e8c7a488d1002a20e49488f49022e02b422e846d2a123e9a02bc0650a42157c2b080a9017a1784097810d24ca35fc01986ff00b6043c090882f101a30bc02b80db029a260202bcda500ae0b0206dce25022d02a605484e51b7502a6271855f043205d4097806f0bc24a7c054803301b6374c932866881b70224b3340a9825e01bc2f085610066015c1a180a906e2376a054c39f0d3259a2047c6c70de9016e0328cca80ab307c02a805b0152305c241808e815302a406d856d1845036e10380b901b6305402d8c1d040e015456682030191036e23e8c1701ca123c60940a980b6307402a8acd040e036c5278779020a304c02f80e50152305c23e8c14820b016c60e80db149e2d2402a8acd040e120c2478c172ae2305444980952989036e1d280da81cb016c02a8acd040e017c1dc40db80b630745a480550761023e0828c1280b7081c02a8acd0932304c2438c1701be30641af820700aa2b3424c8c1300be080c2438c1724fe1ed443f87b90f96037c60c8493182a197c3c58a4f0a962fec369845f0ac21be45a493d90a9a306a02ac05500b6121c60b405b840e01542b08b4900b6124c60a80e50f6a21fc2a68d6a80ab016c6118207183a01540e68b4880b7157c02a8b49183a081c1d28a4f1d0a224c31d805b182a) (q (ReplayFast.packedGroup 6 0x254c11b86ef0d8a179408c84a5003203ac15681952ba2013c0ed81f9010e033c145810324de049caeb801d0002000c004867d050e5b341f7889d233d000609a80f7000203bc04c81611e9a3d6c39084f281df0834838821b1eb216647254001841a065412c819f043609fc07980ef1fb6491c0009112826b0834404410380ba00fc003820d1b6e1e241288953046e10444f7839503ba127437786c50bca006411580ea81ef08344f582591e820adc7f840eb8036240c15382b2809f017401f8007023208346db8789094a37bc110847308da013c11585d300361364075867d057a0a1a075c20d057608c2027c4d712a6185c4c44007807e0174106825d020604d40278db701f209741328147041a36dc1398007009603ac8389585244e446c056846d0e2a03dc92782bb003605ac16489eb033e0584112416ba49e033c8cc8183098e491a07bc20d2236010caa785d30dd60e844f5857f0c260ae40b085bb0036175c1658239233103ae025820d04b2403c4bf9059008602b4236871501d641ccaa785d30dd60e8415b857f0c260ae40b085bb0036175c1658239205503ae2e382bb0e42006c2798ffb059240ac33682d90d221e9c119404b841a03da003c25d04ca051c1068db70096005400382590b7e3d347a180ad08da08540b58f5b05761c84075801b09e63d1c1648f4082d70054aa7816b1e81001e00a820d1eb202b42368215000e3f9caa789eb02d70ae40b4c6af0035001e1068fc90b863de415d801b01d63e7416489eb033e4ab413f8839000e5642075c2bb04960e0c16c881706920c02025c25d04ca051c1068db707de02b4236804b20b646dc8869219004e010c2ee9517064a1fac075880702d2065491582bb003605ac1649181070619b416c833d052105ae10691b7010e033c10d89eb0d0605846c98527036a15641914169841a553c262843f13d5012e1f782590b7e012c8034147841a36dc00180091c0e25141f790f92a2e02b43f6845d08da1e8ca8491de809f135409a402384ba0c7c18e829d0c36213413881f70046013c1984135820600fc02e89d1023308344c0965104b22842081c03f00164bb437940f9a31e0e3c02640cf820607aa02ac9dd01760abc08c40498ec21d9c16882c3045616ec2608684807f0e7c01f84d501f100fe067804904ba099402e820d007e000c703800907de16fc87c804b8bba545c93988a50bdd00fe024803f00aa012c3ae816d0432012406783cd26ae104a07cc055019e012c02480f900b900fe02a80cf0096012402e803f01f305cc097837103da594201fc04b0296051c0a48055019e012412e81691ada135c1a880f9046e013401f8c33026903e6024834504b9033e02484130656012c024825d0682006c067856d16da3ab407c812f0ad20ccc0b640f98e1607940a28147265e580c11486b8819f0d240f7404b867e012c0248003019e03e400a856d0632006c75680e0829b0d1c58340f9819e0124025800304d22db2067c0490096000c00a843508260d241978f11017f258c24d404b80960a0c025833f0092110c0d28413017e07ba025c33f04c2012412e826508ba195c067847701f213ac025843d075e157c242404b841a3f447bc804b0bc60f5207cc04904ba463c130920b048a08ec32b80cf08ee01fc19f832b00ba08240b58415038a03e40da855f03ae08141ad814c8413463c32b80cf08ee109c1c940f9809209748c782612416091411d865700fe033c19f832b041202641f6813f01f21a2c9ab801b01c20f340c7835d02990d6e1ad80f900350e4e29783931f890986130833f00290986024825d04c2054c026915f05860a4e058856d2ab5098602480e0829b11ec23b814d084a12140b58261274e0a4a1ddc5e701c10546110856502a10e7e2af811486330d041a68b7c809309dc18c8048870b057c40a4049879a0694204820b016e01241b281ef01920d7e2b583a48093069405b820b092e012218cc5610812125c1d881a503fa157c9fd87b70fe60c642ae848486334bdc195826285d7244400d41318f0e1bbc2508130854b097413285dd1a4509e616182d102c5094e161801a848f11ec1ef4187847a09840c387f0823b047483940a589b24b3a050c0a50142008a10dd21f1f92489c86183192455083e292809883d70b5400d41c5844210541d741b5811a02120b2c1c302c905660ac89dc8357118c00d41658426006c932815f1d521d5c3aa8035045e558c13b85ab020616843b582a500ee1d420aec09902ba026417d8165076206942048155079d05f686182bd2455057e0af83571cad059604c82fb03dd057e72b818d08061d5419380ed8ad609e2071c08d0ad6021204cc08d010a025404c856b081902662118211010a07342b4835e812b057c046c09906be15b404c835f04220234211815b081a1d8c1dd80e3012a021c21a85550ef205941ec4095842202342118763077602641af809706b211540bd809511d1038e1a6833b00361154359890c8133084404684230416025cb44943f0776025605b827708990236108855f06be189404684350ee6158420681ab0a9a0f62046c55f06be18941088097094a097417583bb048e0d24419882d0f7a1fcc5db826101da10e202bd2f1003501562b080a28037006c0e281b500aa1584290845f03fa0264225848100ad015600d808d00aa) (ReplayFast.packedGroup 6 0x7400583f70b221bc4091402d888e11044308442803b045c932800b003a5bac0188ea504ee00b2018c01d2dd6175400595f70dc60ce4140401d806a007498b85d32ac600f401881fb024257dc3b6403daac63a94005403184ee4994016c17301c1007613b926502e61bcc070901d24ca033c0a9801d25f616ac4938e56803b002c1fd912504ee00d411595f70dc60bfc076834a801700b480e800b022e09dc016803105865bac149801c806309dc016800b00021b5c02e8031059e08ac0b9804d01c100c600086d700365bac17c8fc51302457c62f837327ca0a52016c05d04ee002c016803100021b5c01a9265262e05cc01e8fc522be010e0708116807b0174005802d292600c62708118805b002c08b800b00022694106807d04b206bc932849504ee01740db801b005a0eb44ad402da4ca05cc12a86d70e421b6c8ae8fdd050a05842b680bf15d5002e005802d038609dc0168035009e0a24785834b018e027c024402d8016013c167827700160b4402e8001007a135413280670b220d1402182210e3a117409d82c322be00c436d89e108ce09e4887802d2d5d019e02e803d07de010e00582d100ba000401e85eb04ca08342c8834504421c7422e80150db609e47ec8f5b1fce3deca8482d90fd208d201ec4d5007a002c033801b0b220b3c168823b00ba0994000820d05860ebc110843d08521174021917f02c640ac8cc909d23163f3c9564043841a01b4021958512fe01ac031404380da0834021911d11ea4202021c2d9013607cc4f58f6b00f2010ca8487e90465026e113898301e207fc47a8fe5249e0cdc91f406d844e083482c90c1244e442c7e39217130603c419b4067855a013e2c8800b04ee0ebc08a8444809b189c06880c7219100f6005801d2dd600f42ea84dd09b6130c161810b0ece1d8411f401d808201741068deb009a463c13b80010dae088494f83ba801709dc02e80010dae083400e918f09aa002c6f782211b6e0eec94f804c807f0d8c00d401d80021b5c01f801d04ee019c04e80aa803b013c132806d003a000401f8277009e01b4059838d003611c44b1809b068e0e7c1a9834281370e6c17983da807f013c01f96eb00da017403dc015026a02b2036c03500d900fe027822900ba00fc036c07b021d00fe00a803f0159013e13b80010dae1644297815300ba013c03680150ada026c056c00907de13548cf409b8132017c0e88349033101b636b80e0809f164402e80010dae14bc0a9846904ca0a1400e804f135e2b5c1358335002249b4030c5690369013e132805d050a007401fc4d50269007626a814680232dbc4b1849e800f0c3ca8b400180025bac08d803e8003001c000825d007e004401a96d72ba2070c1a54011800e000412e803f00ba004498286f31f8a141c168867106e2003c0a88397231e04c42b582968023001c12e803f0022147c1a24011807e147c26b83af000e000401f801d00221dfc2224011803a001c1d7825d002209c4000803f0dde247c0d98eae803b000416180110476136402e820d003a013c00a958512fe018c1f7806a809f00741cc82ad00020b0c1068007032a02b423683af0852117412e801104e21364195805d009e089c03089eb0b1619b4036807901360adc7a0409b8bfa001c000832b2a12024c3d187e30bae55f40d9839b26ae10ba03ccf6907de432a036c1d326ae0742030c05d007e000400384d9075e10a41068195055a0b0c00e804f0396260c21488f5098215ac95f836d10720c1c0bb828f00c20b6488a404f82c60ad4956883f098222cc774919107de3e5a00ec001058602b423683af08ba136402e80310ad60072018c20d002a56144bf806322d243c48d78029008603c41138380803b000416182ad015a11b422e84d9000e0974132820d01fa00748c08f9321d640948be95170fd2542200ec2ad041a065426c801d0b16443c0188fca803b0ab400384d900020b0c07e803f03960db4183949f116e05dc125873120f90046003825d007e017410680f91bd5001e000803f00ba083425287890722001c93280110cb654f4aa782772ba216a437786f312a6094400e8deb0372093200ec397123e01e429381c680330d5400d401189c6001e0008391007e1e24106800701365bac2ea840b04ee5744379817f06aa26244a988b9108a25a430b4007800e000401f878900ba0834b6b85d305a219c4009801103e20b1c92f806d1bd60c5c77a85e52af9004600380010ce2003c168801b007e1e2402e8055072e2422003c03f00021e2437786c504a2254c379839100ba09dc008801b000e0ff41cb8079123e07a418a81370082083400b858b13d60ac47f58257210d005e15e8658802309dc01f80010f121bbc36382512ba2129402e820d06aa5b74115898900220f8c0dc8289049237aa008c03f2dba00041aa83910c7a09444a995d10f1201741068017059a09246f5861704be1064440400782b202ea000c03f123a00fc0038789072a077424e89ef000249940af82df0022574433b80ce802300fc9768001807e001c3c4839503ba12740ed805d0232013c00085d30dd209dc14c801111f50006027805d007e001c1068db70f120e540ee849d03b627bc208895304a21bbc2f282370d8a006400b80eb00020b2413b87008003017401f8007082227bc3c4839503ba12741068db704a2)))) (q (q (ReplayFast.packedGroup 6 0x58404c405187f2135c01a806700a6057c291802f041a2434020823b019a161416d801500a2065413b8615142656ac2b8858f08f222341fb87fb00b60024877868f233d016e00a820d00ee554402d90f523ae1a3c8db405b8e4209642218b2901ba0762028c20d00a100be033852300a6057c01a83e706560d541ac84d700da0c4c26c8041019a0b6c2c7888f0fe6006cb75802f00b6154c03a82bd04ee05742244075803609dc0ae8f5d04ae3d02017c20d032a05f4131802f076a01d415e80e9210636247b64075841a047488f8d891fcd01b626c805306aa135c00d96eb0a46019c1ac80cd0656161401a82db02be0f9c13b84c10b1e107444785710fe610a403a807f05f601b411d849704b501fe06695990766234c1d8405380ce1614029807f0ad2053a02cc3b1092e114420486ab079d014e29180810132019c02c820100a6143404d809f07da0694228813f016e0cec0bd823d0145027e05581e3030a027a055c77904020cec0bd9185047a11e40b8837d016e04fc051c3110e9e030204dc40908021de48c2847907510166029803507c2148c01a81b100ce01641d8407f80ce00d4292852305b6033403f809b00a6028c1d881b107c201660c2805881470d4ca16888d111e20743e8809d0126035c9ce809f88f20de204ec1e328f6065a04dc09b039a04cc0f1409b88ae06c41ef9417111a1fec13b95c307c101fe0338523006a143429280cd07660664185809904460ddc0bd918505ca11e495382c080cf1474033827707c9019e286806700fe14941738099013602dc0e9409b847a0cec04d874f062204fc219409b847a05ec19d826d01821ff409c96bd103e0b8c145830c80cf0fac033820d058a135c486407f806a10ba033c07f006a019a03fc51d0a4a1c6403f846104ee0f940e9850d0866026409f855302aa10b2040c157041d01fe0e9827707ca02dc0498523079a0d4c106818707d6057c8268355207e006c17d820e80f32434996870b03b61ab2035c56b006a097400585570652463ca18878c806b01ac97b8035014501de106801504fa09642484051843e476a01ac07900ee00d40f281890316014201ac06b006a084cb39407980d600d410981e72ce501de035803504ee02cc0358035042627bc75487572ce608340f2818b031a0ba412481ab1bdd01ae1b0835700d609dc529406b86c2006c01a806b0002010417d80e306fe028a035c4d706c2006c01a81c100d60104036c20d002e162c1588feb210e095c84f406b83820d841ab8db91c6a038c01a84d706c25bac0e083571b720b5c020852307ce08340ca801b0ada0bec1af846b01020af4074908307563db202dc1b505f6121201ac453006a17e40b296c50f3a1d643c780770641016623c80bc80a7002c8c7931d0f1900b64ed85e8805701b40ab825d001601e420987790056119c184849302a63a141dc8891112604fc35e88790c7613d41df8053005a463c32b853f00fe1caa029c3030786024c04d805a80570974005850d00f2104c3bc83c7078a01b40ab82f1077204fc035805b012e3a14062948d1c02220c181802b1122016402980f3016a21e43cb8e692b6d01ae3bc806d02ae01ac22383030126026e2b5839a80f349f478882fd08ca4d5cb16832b12c61142036c25d0016074c0e8852303ea0692035c25d08f2002a027c04f04ba002c28e85250091013e12e800b00d6024c027851d03a5013e035804f24fa024c0e8406b809e01ac93e839a80d7097400580678a3a10ba027c15704ba0014008802700ce006c1b4804f05da0bdc385809316ae28340d6406784ba00442af822b073a0b0c0268334809f09bc0a085db08b101261088093155e4d5c55440278062002c1f38265041a00240018049004e019c88180250946013cb754067800600c40048049004e002c1f382650b7e019c03591dd054a128c43d954f16a901ae03380310012000c02482570022021c2af800b21f2437c138806b02ae0584027821d066a0a1c794930680d710c42df800307ce0f2c71983f721fd019e00485bf0062000c024802700160f9c13296eb009e128c03388e307e643ea033c0090db643fc26d9104809f00c4004800300920044043815702c2013c19a404980160994106904d200a545c187904307f24122012c20d0d9d00460088371070e0024082801b0062002c012804903a2019c049839a80cf002c1f38265041a413480286212afd0126004803100160f9c13282f705f202642fa852d114a125c9399517200900961a182f705f2026429681ee8023002cb178049004a002c7528010804b012400580092c5e3a9401280e1009f00f4143404984560b0c026953d05a2002c3ee89f301c100f631380d3018e02ba012c0030062002c1f3826509be0584251848f2009001602482730ca2002c03386e3000a0a6cafa804e800b1b8c002804900160f9c132801b045e04141b88387280200940048287007a05841578679094643a2033c005009209cc3ac87670062002c1f38265041a174c116822b0dde006c1b8803d051a035404493b91cbd001602486510caa1d9c0028067045602249dc830880cf19543288005009209cc371806701121d6410682a107120da432440678caa1944002804904e6002c14d804fac5e0382024c2730062010201ec1b70012000c143802902c20af425191048063) (ReplayFast.packedGroup 6 0x45c0ea825512c101fe036800d2a9e05cc049825d003a01ee4f8809880ef09dc01b4075a4ca0b7c38280ce80db04540058037016e01b41d78553058a0d4c0498915085901b6049800b006e02dc431800080cf002c4cb803680cb0974030c0610092145429683d301ce4a3c0e48217001a05cc245926503225baca0082a30b4e0dea030c0610093026429681c9006e00340b993e5259e4994aa7807500ca0124b17801b06de0d3403380b7012601b4818893903dd0196b17806480eb00340b992ff259e4f9410b807707620f6c08b82ef00360d5403a4077801a05ccaa79265009201ec0f78077033101ee0068173021a4f941a9807b092e565a03dc00d259e07340ce811705de01c2024c00d02e6553c932804903a60f3403bc093035d01d61ca8ea1096901c6b17801a80db0804036845107da0f240bd82a9028601c4412406d84021a34036841f080a0bbca97406d8d1a21f2033c1a5033a066439281e2809f085c05287ee8093013c246837f010900de0338049006e0974027c37f0119012601b855f040e019c01b825d009e244400d856100ea1a342af80490b1a0f82033c03700ce12341d4406780da00dc033825c80db000401b825d009e244400d855f00da1a34103406d806e157c03b806d040d01de2ae803680db00dc12e804f01b2057c0cb859100da025c312906c80db055c0cb80370ac209740278911003604440364075806e0974252840880db080c12e804f006e157c000804916c201b4a6b83d102a61082036c2fb05d50156720801a806f097401b806d006e0244226804f00aa0d5400d80370f120f9404087470a461b2c08b82ed07a101561f2807700aa01d40bc825c80eb01ec1f2807700aa01fc12e878913de0e540ed83e1089a006c03a80550102064c1ee852301fe0c12040c0550dae000203fc3e500ee015436b8ea5000101ee1f2807700aa104412e407784ba01b401b4075809e0972035c149018605b2027c06b0abe013c2268091006f0f9401b840880d7013c226807500ee0004296806b17e101de03a86d7006e0f9203ac04f00cf00cc290844c809f013c10380670abe0f92036c6d7040e1a9c4f9800080cf019c36b800100da0084283406d809e00843798ef5022e2f141768168809f100403683e500aa1b5c000800d0de63bd434383d110fa045c1f082ed009d01b620084a5032e1024101877300da0ea404b862511be15841f0406d88f612942048773032e080c2ae83a90652025c31288df07c101ae02a8bf880cf102401b825c80b7044c17d8062806f015401b820680a30d8400d403780b6006c947806100b6006c3bc8197006e0bd41b1932d03ba4bc43c1858502b61acc2b4890d0e86190c78595e119220ba4936901b001a2ef201bc05b00360d8c99681dd251e1de40cb8167022e16140288037027a2ef202dc77900b60bec2b683e1069a5662031c11709b2018a02dc05b00ce038c550406787d20f8202dc19700c2155428a832b0ef2024ca3881bc80ab065c204825d00aa016c095803502e5016e02a844d00b6006c1b08035022e0bd41e8818f0a6a100419e82cb1349016e1a788d280ab07341f04053801a045a027d6dd003501263b9820680830b4c00d402b80160972014c029025e00a410b8437072a1d6497b83e7005606e46be402b842e05b40a284370fde0f9c97b82ad00760e543aa851502ae55f42d8872b005658e4155815f2662284c1d78d93085213540ad83e700820004024897f03e61b6c4f08f570202419a024c0490012216407b82591fc6096410d8101248d012636d807a8083162c33e89830082096488f924f1fce56140ca81bb043501068398f5b07de4172015c3e70076135c16a4029842e0e543ac875507ce00ec97b851504ee00a40b687ef028a00ac020957d0b623b4415380ce80834ce448c801b07ce11dc1d7861508760c9c6dc805480570f9c110402987ce136401d402588ea06d2011c20d0012000c012904c801b147426c802104ba01ac0068011002a135c018852504ca0f9c10e8023005200ac2c3804f00b500a619180490051008e12e8011000a00c436b8041009e0cac1c38b6f019e08a41158022808340f480190410b820a92006c5230abe149401080530042097429284d900d6135c006855f0656010411582c3009a013c018826507ce26bc00a805ba07a400c82085c12afd01060358021009e149426b832d04ba136401883e70036010411d825b0fea1fe43fb87cb0fae20c40298a1504ce00a40d08b7880a700ac04c404186120102006c55f043a0974002820d00a6033c3218471001a006c1a0834d03be00ac554400d8e1608a41158ead053e0a7418f86b907e2020c00685e90b75014e027804b84ba00c401390308053083400a9041207a400c01485c5207d00a612e8265054a128c014813a8043149401040178036005cb75858b0562427483b9099137e3d7a010c4d709b20082017c09907620bd417d801b074e0f6a010c52300ce014c106890d019a0144017803505b60f9c067828b09aa13042c788911022008402583a7003606dc02d404b81320ec4adf83da8043083448680cd05b6163c448881102be033c145805b069a0d4c00d83a7013200842c5804b00da3fdc0f990c71fe101b604981752b7e06fa025c20d127900861a68983033e05840258f5b00423d3202dc003050e)) (q (ReplayFast.packedGroup 6 0x760068077002a005c00e8023042100760ad8015002e007408b82f500321b5c0ce81990c4a05c4012802b004e06c2012c00d004a14d41a9802c804b045c03a825300da00a200ec0550349006e12a8093071500660128116802f003400a8077002e00640068061000a056c08b801d00ae00fc1d882f500360f6a00ec00d000a018400e811707ce056c015802f006e00f402082f5030a010c19e82e5004e09ea021c037080a009c1bc404183de0cf4228403d8012480400190ff0062041a01bc00d070a01fc07a4031822e075487f807f05b245d2017c00d022e055c1d983b1005e0bd422b83db067a14d4016c07f03a900ae006811700a201d4129806d076200a624a8161008a3f747bb88f71fc10076006811702b6007402b803f174e0bd400d8b5c803b045c0ad801d085e0f3417a802508c210ac013c00d010e1d5c044853505d24c4403f80a1113d009603e804112c10066006800100ee02dc00a80190ef2017453f8099004705cc0368036803300340028019003a00ec04c401d801a01442174019801a045c000815b00260bd402b805100ba017c21582c50032261200dc04b0033020429a401780aa00560068077004200d400086d7002e0054041805d0052094c00c934f025a074c0d8942d11d6027200ac00d0042000436b80350a5e00440a981d3033a0bd400a8199007e02ca00ac00d002a00d40d8802100ba0d4ca1680ad111a006440e809c802f003401080010dae00d40348077000a004c008808308de01740148253003201b4054934f270a052c217818500ce027c05e808b057d004e05b8005000210bc3bc8a7f00b90046108800508190036008800d002e15842af921b00ca01bc0098172802f056c032848900220034015801725fe4f940b9971f2a9e4994009864327723a8499780af004e0092009d26500225c7c0068c6700860022008c00d00e200aa006c01b00ca00340588116801b006c032806f09121bcc28393050056005c08b85d30c02004caa780472e3e004444f849d001a01cca58401b8056006c28e81170912006c2af85610021006e00d80530055006e00d815b0056122400b807b00d2008c040802d0ada013400e81fb014a0482016c0812a9e12240188011113e0b8c070402380361224018815b0056005c03280230ada009c00e808d16da3c1412c81ae8047006c07084890062056c0158017011a00f401683f3001b0034011809900b33f5c0ea402380462584575401b803600aa016c0690112024403d808501561ca40538097005a029201bc26500b1002e00580368023004401b4031806200da00dcea5003500f601b803d00350276132809c80c309940304027804e00da035c2ad00d501e603c801a816b0ab424c40b3827a006a053c0a7003502c61568308815f0ab41d140ab8dc600da054c26501cd02963b6803681470ab4340409f84ca11f204dc2651921025e063803681270994a544091819600da046c96300350226313801a810f5b1400d4085abee006a041d28f00350206165801a80ff0b2400d407b8456006a03ac2d1003501b6167801a80d308a400d404d8d46006a021d04923c6047c9004025a06200248d4811f233d005e00680170abe141c0128117008615b413780050359010e0b9953d0b56010c072934f0111010e907817304ba073c13a841b2aa5009600b850704ba157c1b3822b059e0b0c0268173022e0076135800509f9005e0068043055a0dc412e96eb07f6005c37986712ac6004c00e80b1229e045c15693e5004a387c3348240804b11e4034401d8d4a1bcc036818124bd005e02182ad2dd60fec1b893e506d60974012835100f602c4139827104861d6c09282ad022e09bc00b8097003a01d203dc2ad06e2066c12e918f029e10a40e0918f2dd6045c56b815323e658e4084402580860ab41b893e5091a209c0da8117004a2582021c00d00360974161822b009a0b4416786f302e6010a036c507260a3cfa032c00d005501660ab825d00ca00ea025d32d0c8659d2024c591094d00e613b8064800b066c72b8004800f09dc024400580720014049815b0336012c12e8265002240fc8018015207a001c1709032809701b400680050126066c13b804902ae27c4aa786f3035e012c1c883ff06ea03ea025c00500da0034049904906a607ba01cc06d03363e24002806d001a024c0ad847900723d540e6809308f20b943b183430096003413b80370092037498586ff08d5012e006906c80730014036800d0126056c230906c800b012c02c825d00fe01b40068093003a1bcc0d78075059e006c002844308260f3405c83d6800b01b400680590096024c03f825d003a01d416796eb07f6066c00283690c3654f401c86f3231e093c0548121011101d6006817300f5012e02c807f00da0034049808700ea09740cd801d009606bc4f88173029901d60cd815b012601b403f80590636021c12e800d00ea012c0d78347082501d619c941880b301641b1801b00da09dc0308113006e0cac04981fd104606a202cc0590a2a026202cc07f0f06056c3a1890d00da00341f3809303360164004815703aa09dc932954519220a340948dee80b301fc0ad87830e86190c3848087121a01b4006809303360cec1ca827703ba0ba408b8075097e06bc02c407f80da0034049815b0336553c03f827700c227c414296d70716) (q (ReplayFast.packedGroup 4 0x9ea00cc2dd001d004e0ab800f80720032003c00d0022008401987190022003c00380130131003e38c8011000e003403b800d0132080c0028003069e0044010820d016e003c621954f0de60f340649469074a154c1e7400f81321c64312800d00060084b8f80db077e045c1768015001e0e941e6848308f222347718442801f00343c4808f13de05bc3798ef50ce2101c0079262802b00341d88ef507b5004e006802105ba000a008c00d0006000400880150025005e00680010006005616e837f0129004e00680110002000c00280150026085c00b836507a601ac08b82ef07b5005e00293e50765005600680110002000c346801300760174001971f032219c44ad40138022000400182dd013100460088521001a004401a80030002017404a82fb00b6018c00a804902210046006803500021b5c00580b7000600140098011042e005c1d9851507a602a4035842f07b6218c1778486802f003401a800b002600440028001000610bc1058a05009e0f6a004c2ed022d001e0ab80070019000e0068003001200ca00ac1b10a160edc06f824680131644001c00d00ee056c00a8017003a0e7402b800d010608443c1803f00f2000c00c800924ca553c80d809b0e8500260ea801b00b1000e00081a703c20f9c19d80092402000c87f80310345) (ReplayFast.packedGroup 3 0x1a001400080210006001c0d24003801a000401080050006004c00480b5022d001e08b8001000e000a004cef50019000600680050006000400481d3002e00d429081b100b60842004c00d00020014001800905ba045c00782108013003400086d70016001400184d9006a06c402d8211042e0044af481990a2a0f4c05481e300d624640ce80a3001100460068003000a0004007c2ef009e0672004c01f000500160068011004200cc002400785f6003a002c00d002200840018019001a00140088021000600240074005801a00140038011004200541b281ef1dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35345 : (runProg 6 (evenMask 217) (s35345,get4 s35345 0) p35345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h56 h82 h84 h86 h88 h104 h106 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35345 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R Z6917 u83 83),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R Z4684 u56 56),(R Z7725 u44 44),(R u15 Z762 15)⟩,⟨Z1874,Z5517,Z1874,Z1874⟩,⟨(R u49 Z2712 49),Z6148,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R (R Z7065 u83 83) u116 116),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4872,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2061 104),(R Z5650 u56 56),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2956 113),(R Z6462 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3976,(R (R Z7350 u83 83) u116 116),(R u65 Z446 65)⟩,⟨(R Z1416 u20 20),Z5007,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2235,Z5766,Z2235,Z2235⟩,⟨(R u63 Z3138 63),Z6627,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4388,Z7595,(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5148,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5991 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6782 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z6959 u92 92),(R u65 Z32 65)⟩,⟨Z810,Z4740,(R (R Z7760 u44 44) u116 116),Z810⟩,⟨Z1919,Z5540,Z1919,Z1919⟩,⟨(R u22 Z2771 22),(R Z6252 u83 83),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z282,Z3773,Z7106,Z282⟩,⟨Z1274,Z4906,Z1274,Z1274⟩,⟨(R u104 Z2077 104),(R Z5677 u56 56),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u106 Z2997 106),Z6496,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z488,Z4052,(R Z7411 u92 92),Z488⟩,⟨Z1494,Z5028,Z1494,Z1494⟩,⟨(R u106 Z2281 106),(R Z5804 u56 56),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3195,(R (R Z6680 u44 44) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z692,Z4452,(R Z7634 u92 92),Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5180 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6026 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R (R Z6818 u68 68) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z6981 u92 92),(R u1 Z89 1)⟩,⟨(R u22 Z1027 22),Z4802,Z7817,(R u22 Z1027 22)⟩,⟨(R u104 Z1954 104),Z5583,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z2821 63),Z6308,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R Z7134 u116 116),(R u79 Z328 79)⟩,⟨(R Z1314 u18 18),Z4962,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z5716,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u63 Z3030 63),Z6539,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4136,(R Z7439 u44 44),(R u15 Z525 15)⟩,⟨(R u22 Z1511 22),Z5098,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u110 Z2326 110),Z5837,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u110 Z3223 110),(R Z6713 u68 68),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u110 Z716 110),Z4524,(R Z7659 u92 92),(R u110 Z716 110)⟩,⟨Z1770,(R Z5440 u56 56),Z1770,Z1770⟩,⟨(R u49 Z2543 49),Z6071,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,(R Z6838 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3682,(R Z7011 u44 44),(R Z162 u20 20)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4846 u56 56),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1990,Z5607,Z1990,Z1990⟩,⟨(R u88 Z2900 88),Z6410,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3880,(R Z7297 u83 83),(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,Z4983,Z1366,Z1366⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5744 u56 56),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z3094 u44 44),Z6579,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z579,Z4324,(R Z7486 u116 116),Z579⟩,⟨Z1538,Z5125,Z1538,Z1538⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5954 u68 68),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3254 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4600,Z7691,(R u79 Z745 79)⟩,⟨Z1814,Z5477,Z1814,Z1814⟩,⟨(R u49 Z2609 49),(R Z6108 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3464,(R (R Z6877 u44 44) u68 68),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3560,(R Z6923 u83 83),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z4700 u56 56),Z7732,(R u15 Z766 15)⟩,⟨Z1891,Z5522,Z1891,Z1891⟩,⟨(R u113 Z2732 113),(R Z6158 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3741,(R Z7070 u92 92),Z244⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4879,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u104 Z2065 104),Z5654,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2966,(R (R Z6474 u44 44) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),Z4000,(R (R Z7357 u44 44) u83 83),(R u65 Z452 65)⟩,⟨Z1452,Z5011,Z1452,Z1452⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z6656 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4408,(R Z7607 u44 44),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),Z5156,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6000 u68 68),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3297 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z6966 u44 44),(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z904 82) 84),(R Z4748 u56 56),(R Z7767 u116 116),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1924,Z5549,Z1924,Z1924⟩,⟨Z2781,(R Z6264 u83 83),Z2781,Z2781⟩⟩,⟨⟨Z295,Z3797,(R (R Z7115 u92 92) u116 116),Z295⟩,⟨(R Z1286 u81 81),Z4910,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u104 Z2081 104),(R Z5702 u56 56),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3004,Z6504,Z3004,Z3004⟩⟩,⟨⟨Z497,Z4076,(R Z7418 u44 44),Z497⟩,⟨Z1499,Z5035,Z1499,Z1499⟩,⟨Z2285,(R Z5811 u56 56),Z2285,Z2285⟩,⟨(R Z3202 u46 46),(R Z6686 u44 44),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R Z696 u46 46),Z4468,(R Z7641 u92 92),(R Z696 u46 46)⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z6031,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R (R Z6823 u68 68) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R Z6987 u44 44),(R u1 Z101 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4817,(R (R Z7846 u44 44) u116 116),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1960,Z5587,Z1960,Z1960⟩,⟨(R u127 Z2834 127),Z6326,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,(R Z7142 u116 116),(R u79 Z341 79)⟩,⟨(R u82 Z1322 82),Z4966,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5721,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u127 Z3050 127),(R Z6551 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4152,Z7447,(R u79 Z544 79)⟩,⟨(R u22 Z1515 22),Z5104,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u110 Z2330 110),(R Z5861 u56 56),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3234 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4541 u56 56),(R Z7665 u92 92),(R u15 Z727 15)⟩,⟨Z1782,(R Z5451 u56 56),Z1782,Z1782⟩,⟨(R u49 Z2549 49),(R Z6083 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z6846 u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3688,Z7026,Z194⟩,⟨Z1142,Z4850,Z1142,Z1142⟩,⟨(R Z2001 u40 40),Z5615,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2914 49),(R Z6440 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3885,(R Z7321 u83 83),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1392 u83 83) u92 92),Z4990,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u106 Z2186 106),Z5749,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3100,(R Z6592 u116 116),Z3100,Z3100⟩⟩,⟨⟨Z595,Z4348,(R Z7568 u92 92),Z595⟩,⟨(R Z1547 u86 86),Z5134,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5960 u68 68),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3258 127),(R Z6740 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4613,Z7696,(R u79 Z749 79)⟩,⟨Z1821,Z5487,Z1821,Z1821⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6122 u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3500,(R Z6885 u83 83),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z6930 u83 83),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z4716,Z7739,(R u79 Z786 79)⟩,⟨Z1896,Z5531,Z1896,Z1896⟩,⟨(R u113 Z2743 113),Z6166,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z257 22),Z3760,(R Z7077 u44 44),(R u22 Z257 22)⟩,⟨Z1257,Z4894,Z1257,Z1257⟩,⟨(R u104 Z2069 104),Z5662,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2987,(R (R Z6482 u92 92) u116 116),Z2987,Z2987⟩⟩,⟨⟨Z470,Z4016,(R (R Z7372 u44 44) u83 83),Z470⟩,⟨Z1471,Z5017,Z1471,Z1471⟩,⟨(R u106 Z2272 106),(R Z5786 u56 56),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3164 127),Z6666,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4420,(R Z7620 u116 116),(R u79 Z656 79)⟩,⟨(R u88 Z1646 88),Z5161,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u110 (R u104 Z2491 104) 110),(R (R Z6011 u44 44) u68 68),(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨Z3316,(R Z6807 u68 68),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R Z6971 u92 92),(R u1 Z44 1)⟩,⟨Z937,Z4755,(R Z7789 u44 44),Z937⟩,⟨Z1943,Z5557,Z1943,Z1943⟩,⟨Z2800,(R (R Z6282 u83 83) u116 116),Z2800,Z2800⟩⟩,⟨⟨(R Z299 u86 86),Z3820,Z7120,(R Z299 u86 86)⟩,⟨Z1292,(R Z4918 u56 56),Z1292,Z1292⟩,⟨Z2096,(R Z5706 u56 56),Z2096,Z2096⟩,⟨(R u106 Z3008 106),(R Z6515 u44 44),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z503 106),Z4092,(R Z7426 u92 92),(R u106 Z503 106)⟩,⟨Z1503,(R Z5051 u56 56),Z1503,Z1503⟩,⟨Z2295,(R Z5815 u56 56),Z2295,Z2295⟩,⟨Z3210,(R Z6703 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u110 Z706 110),Z4484,(R Z7646 u92 92),(R u110 Z706 110)⟩,⟨(R Z1734 u42 42),Z5420,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2531 113),Z6043,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R (R Z6828 u68 68) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3661,Z6992,(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1075 u81 81),Z4827,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u110 (R u104 Z1964 104) 110),Z5596,(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R u127 Z2847 127),(R Z6338 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3868,(R (R Z7164 u44 44) u116 116),Z349⟩,⟨(R u82 Z1332 82),Z4970,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u106 Z2171 106),Z5728,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3062 127),(R Z6560 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4172,Z7452,(R u79 Z555 79)⟩,⟨Z1519,(R Z5112 u56 56),Z1519,Z1519⟩,⟨(R u110 Z2378 110),(R Z5866 u56 56),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3241 63),(R Z6723 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4552,(R (R (R Z7679 u44 44) u92 92) u116 116),(R u15 Z733 15)⟩,⟨Z1788,Z5460,Z1788,Z1788⟩,⟨(R u113 Z2575 113),(R Z6091 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z6854 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3703,(R Z7034 u116 116),(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),Z4855,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2007 104),Z5623,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2930 49),(R Z6450 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3902,(R (R Z7333 u83 83) u92 92),(R u1 Z414 1)⟩,⟨Z1400,Z4998,Z1400,Z1400⟩,⟨(R Z2210 u44 44),Z5753,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3120 u92 92),Z6607,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z614 u92 92),Z4364,(R Z7577 u92 92),(R Z614 u92 92)⟩,⟨(R Z1552 u86 86),Z5138,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u110 Z2398 110),(R Z5972 u68 68),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3264,(R (R Z6764 u68 68) u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),Z4628,Z7704,(R u79 Z753 79)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5504,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z2670 u20 20) u56 56),Z6130,(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,⟨Z3527,Z6891,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z6936,(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4732,Z7746,(R u79 Z791 79)⟩,⟨Z1911,Z5536,Z1911,Z1911⟩,⟨Z2753,(R Z6244 u83 83),Z2753,Z2753⟩⟩,⟨⟨Z265,Z3764,Z7097,Z265⟩,⟨Z1264,Z4900,Z1264,Z1264⟩,⟨(R u104 Z2073 104),Z5670,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2991 u42 42),(R Z6490 u92 92),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),Z4036,(R (R Z7391 u44 44) u83 83),(R Z482 u42 42)⟩,⟨Z1481,Z5021,Z1481,Z1481⟩,⟨Z2277,Z5791,Z2277,Z2277⟩,⟨Z3177,Z6671,Z3177,Z3177⟩⟩,⟨⟨Z669,Z4432,(R Z7630 u116 116),Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5167,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2497 104),(R (R Z6020 u68 68) u116 116),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3320,(R (R Z6813 u44 44) u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3632,(R Z6976 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z941 u20 20),Z4764,(R (R Z7809 u44 44) u116 116),(R Z941 u20 20)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5578 u56 56),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R Z2804 u86 86),(R Z6290 u83 83),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3843,Z7127,(R u15 Z309 15)⟩,⟨Z1300,Z4954,Z1300,Z1300⟩,⟨(R Z2108 u42 42),Z5712,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3019 63),Z6532,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,(R Z4112 u56 56),(R Z7432 u92 92),Z512⟩,⟨Z1507,(R Z5055 u56 56),Z1507,Z1507⟩,⟨(R Z2316 u46 46),Z5833,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u110 Z3217 110),(R Z6708 u116 116),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z711,Z4508,(R Z7651 u92 92),Z711⟩,⟨(R u106 Z1749 106),Z5431,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2537 113),Z6058,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,(R Z6833 u68 68),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z152,Z3668,(R Z6998 u116 116),Z152⟩,⟨(R u22 Z1096 22),(R Z4835 u56 56),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1969,Z5602,Z1969,Z1969⟩,⟨Z2855,Z6347,Z2855,Z2855⟩⟩,⟨⟨(R Z375 u40 40),Z3876,(R Z7171 u116 116),(R Z375 u40 40)⟩,⟨Z1343,Z4979,Z1343,Z1343⟩,⟨(R u110 (R u106 Z2175 106) 110),Z5739,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3073,Z6566,Z3073,Z3073⟩⟩,⟨⟨Z567,Z4185,(R Z7463 u44 44),Z567⟩,⟨Z1530,Z5117,Z1530,Z1530⟩,⟨(R u110 Z2383 110),(R Z5872 u56 56),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3250 127),(R Z6729 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4580 u56 56),(R (R Z7686 u92 92) u116 116),(R u15 Z741 15)⟩,⟨Z1798,Z5464,Z1798,Z1798⟩,⟨(R u49 Z2595 49),Z6095,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R Z6862 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3719,(R (R Z7056 u83 83) u92 92),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4859,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2057 104),(R Z5640 u56 56),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u113 Z2947 113),(R Z6455 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3950,(R Z7343 u83 83),(R u1 Z426 1)⟩,⟨Z1407,Z5002,Z1407,Z1407⟩,⟨Z2217,Z5759,Z2217,Z2217⟩,⟨Z3124,(R Z6619 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z618,Z4377,Z7587,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5144,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5984 u68 68) u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z6777 u68 68) u83 83),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,Z4644,Z7711,Z758⟩,⟨(R u104 Z1855 104),Z5508,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2700,Z6139,Z2700,Z2700⟩,⟨Z3533,(R Z6896 u44 44),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R (R Z6920 u83 83) u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4688,(R Z7726 u44 44),(R u15 Z763 15)⟩,⟨Z1879,(R Z5518 u56 56),Z1879,Z1879⟩,⟨(R u49 Z2719 49),(R Z6150 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3737,(R Z7066 u83 83),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4873 u56 56),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u104 Z2062 104),(R Z5651 u56 56),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2958 113),(R Z6464 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3980,(R Z7351 u83 83),(R u65 Z447 65)⟩,⟨(R Z1418 u20 20),Z5008,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2236,Z5775,Z2236,Z2236⟩,⟨(R u63 Z3140 63),Z6628,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4392,Z7596,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5153,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5992 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6783 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3594,Z6960,(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4741,(R Z7761 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1920,Z5541,Z1920,Z1920⟩,⟨(R u22 Z2772 22),(R Z6255 u83 83),(R u22 Z2772 22),(R u22 Z2772 22)⟩⟩,⟨⟨Z288,Z3774,(R Z7107 u92 92),Z288⟩,⟨(R Z1282 u81 81),Z4907,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u104 Z2078 104),Z5678,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2998,Z6499,Z2998,Z2998⟩⟩,⟨⟨(R u106 Z489 106),Z4064,Z7412,(R u106 Z489 106)⟩,⟨Z1495,Z5032,Z1495,Z1495⟩,⟨(R u106 Z2282 106),Z5805,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3198 u46 46),(R Z6682 u44 44),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z693 u46 46),Z4456,(R Z7635 u92 92),(R Z693 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5183,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2517 49),(R Z6027 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3326,(R (R Z6819 u68 68) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z6982,(R u1 Z91 1)⟩,⟨Z1063,(R Z4810 u56 56),(R (R Z7834 u44 44) u116 116),Z1063⟩,⟨Z1957,(R Z5584 u56 56),Z1957,Z1957⟩,⟨(R u63 Z2823 63),Z6310,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3858,Z7135,(R u79 Z331 79)⟩,⟨(R u82 Z1319 82),(R Z4963 u56 56),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u106 Z2164 106),Z5717,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3037 63),Z6540,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4140,(R Z7441 u116 116),(R u15 Z531 15)⟩,⟨Z1512,(R Z5099 u56 56),Z1512,Z1512⟩,⟨(R u110 Z2327 110),Z5853,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3225,(R (R Z6715 u68 68) u83 83),Z3225,Z3225⟩⟩,⟨⟨(R u110 Z717 110),Z4532,(R Z7661 u92 92),(R u110 Z717 110)⟩,⟨Z1771,Z5441,Z1771,Z1771⟩,⟨(R u49 Z2544 49),Z6078,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z6840 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3683,(R Z7013 u116 116),(R Z164 u20 20)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z4847,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z1993,Z5608,Z1993,Z1993⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6412,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3881,(R Z7298 u83 83),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1388 u83 83) u92 92),Z4987,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5745,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R Z3095 u44 44),(R Z6582 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z582,Z4328,(R Z7487 u116 116),Z582⟩,⟨Z1539,Z5127,Z1539,Z1539⟩,⟨(R u110 Z2388 110),(R Z5955 u68 68),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3255 127),(R Z6737 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4604,(R Z7692 u44 44),(R u79 Z746 79)⟩,⟨Z1815,(R Z5478 u56 56),Z1815,Z1815⟩,⟨(R u49 Z2610 49),Z6110,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R (R Z6881 u68 68) u116 116),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3561,(R Z6926 u83 83),(R u1 Z15 1)⟩,⟨(R u15 Z767 15),Z4704,Z7733,(R u15 Z767 15)⟩,⟨Z1892,Z5528,Z1892,Z1892⟩,⟨(R u113 Z2733 113),(R Z6160 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3756,Z7071,Z247⟩,⟨Z1235,Z4882,Z1235,Z1235⟩,⟨(R u104 Z2066 104),Z5659,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2976,(R (R Z6475 u44 44) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z455,Z4004,(R (R Z7359 u83 83) u116 116),Z455⟩,⟨Z1465,Z5012,Z1465,Z1465⟩,⟨(R u106 Z2269 106),(R Z5783 u56 56),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3154 127),(R Z6662 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4409 u56 56),(R Z7609 u116 116),(R u79 Z646 79)⟩,⟨Z1629,Z5157,Z1629,Z1629⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6007 u68 68),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3298 127),(R Z6791 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z6968 u116 116),(R u1 Z39 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4749,Z7768,(R u84 (R u82 Z905 82) 84)⟩,⟨Z1930,Z5550,Z1930,Z1930⟩,⟨Z2787,(R Z6272 u83 83),Z2787,Z2787⟩⟩,⟨⟨(R Z296 u86 86),Z3799,(R Z7116 u92 92),(R Z296 u86 86)⟩,⟨(R Z1287 u81 81),Z4911,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u104 Z2082 104),Z5703,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u106 Z3005 106),Z6510,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z498 106),Z4080,Z7422,(R u106 Z498 106)⟩,⟨Z1500,Z5043,Z1500,Z1500⟩,⟨Z2287,Z5812,Z2287,Z2287⟩,⟨(R Z3203 u46 46),(R Z6687 u44 44),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z697 u46 46),Z4472,(R Z7642 u92 92),(R Z697 u46 46)⟩,⟨Z1724,(R Z5190 u56 56),Z1724,Z1724⟩,⟨(R u113 Z2527 113),Z6032,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R (R (R Z6824 u44 44) u68 68) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R Z6989 u116 116),(R u1 Z104 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4822,(R (R Z7847 u44 44) u116 116),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u110 (R u104 Z1961 104) 110),Z5588,(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R u127 Z2837 127),(R Z6330 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R Z7149 u116 116),(R u79 Z343 79)⟩,⟨(R u82 Z1323 82),Z4967,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5722 u56 56),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3051 127),(R Z6552 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4156,(R Z7448 u44 44),(R u79 Z545 79)⟩,⟨Z1516,Z5105,Z1516,Z1516⟩,⟨Z2347,(R Z5863 u56 56),Z2347,Z2347⟩,⟨(R u63 Z3235 63),(R Z6720 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4543 u56 56),(R (R Z7673 u44 44) u92 92),(R u15 Z728 15)⟩,⟨Z1783,Z5454,Z1783,Z1783⟩,⟨(R u113 Z2572 113),(R Z6084 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,(R Z6847 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3697,(R (R Z7028 u44 44) u116 116),(R u1 Z195 1)⟩,⟨Z1148,Z4851,Z1148,Z1148⟩,⟨(R Z2002 u40 40),Z5616,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),Z6442,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z3886,(R Z7322 u83 83),Z406⟩,⟨Z1395,Z4991,Z1395,Z1395⟩,⟨Z2189,(R Z5750 u56 56),Z2189,Z2189⟩,⟨Z3109,Z6595,Z3109,Z3109⟩⟩,⟨⟨Z604,Z4352,(R (R Z7573 u44 44) u92 92),Z604⟩,⟨(R Z1548 u86 86),(R Z5135 u56 56),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R Z5966 u68 68) u83 83),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3259 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4616,Z7697,(R u79 Z750 79)⟩,⟨Z1822,(R Z5496 u56 56),Z1822,Z1822⟩,⟨Z2655,(R Z6124 u92 92),Z2655,Z2655⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z6931 u83 83),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4720,Z7740,(R u79 Z787 79)⟩,⟨Z1897,Z5532,Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6168,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3761,(R Z7079 u116 116),(R u22 Z261 22)⟩,⟨Z1259,Z4897,Z1259,Z1259⟩,⟨(R u104 Z2070 104),Z5663,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2988 u42 42),(R (R Z6484 u92 92) u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z471,Z4020,(R Z7386 u83 83),Z471⟩,⟨Z1478,(R Z5018 u56 56),Z1478,Z1478⟩,⟨Z2274,(R Z5787 u56 56),Z2274,Z2274⟩,⟨(R u127 Z3165 127),Z6667,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4423,(R (R Z7624 u44 44) u116 116),(R u79 Z658 79)⟩,⟨(R u88 Z1647 88),(R Z5162 u56 56),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u110 Z2493 110),(R (R Z6012 u44 44) u68 68),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3317,(R Z6808 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z6972 u92 92),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z4757,(R Z7794 u116 116),(R Z938 u20 20)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5558,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2801 u86 86),(R (R Z6284 u83 83) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z300,Z3823,(R Z7123 u44 44),Z300⟩,⟨Z1294,Z4919,Z1294,Z1294⟩,⟨(R Z2104 u42 42),Z5707,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3010 106),(R Z6516 u44 44),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z504 106),Z4100,(R Z7428 u92 92),(R u106 Z504 106)⟩,⟨Z1504,Z5052,Z1504,Z1504⟩,⟨Z2312,Z5816,Z2312,Z2312⟩,⟨(R u110 Z3211 110),(R Z6704 u116 116),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u110 Z707 110),Z4496,(R (R Z7647 u44 44) u92 92),(R u110 Z707 110)⟩,⟨Z1735,Z5423,Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R Z6054 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R Z6829 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3663,Z6993,Z146⟩,⟨(R u22 Z1084 22),Z4828,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u110 (R u104 Z1965 104) 110),Z5598,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u127 Z2849 127),(R Z6340 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3873,(R Z7165 u44 44),Z353⟩,⟨(R u82 Z1334 82),Z4975,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u106 Z2172 106),(R Z5729 u56 56),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3063 127),Z6562,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4176,(R Z7458 u116 116),(R u79 Z557 79)⟩,⟨(R u22 Z1520 22),Z5113,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z5868,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u63 Z3247 63),(R Z6725 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4556,(R (R Z7680 u44 44) u92 92),(R u15 Z735 15)⟩,⟨Z1789,(R Z5461 u56 56),Z1789,Z1789⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6092 u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3454,(R Z6855 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3704,(R Z7035 u116 116),(R u1 Z207 1)⟩,⟨(R u88 Z1159 88),(R Z4856 u56 56),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2009 104),Z5624,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),(R Z6452 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3918,(R (R (R Z7338 u44 44) u83 83) u92 92),(R u1 Z415 1)⟩,⟨Z1401,(R Z4999 u56 56),Z1401,Z1401⟩,⟨(R Z2212 u44 44),Z5756,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3121 u92 92) u116 116),Z6608,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4368,Z7578,(R (R Z615 u68 68) u92 92)⟩,⟨Z1553,Z5139,Z1553,Z1553⟩,⟨Z2401,(R Z5978 u68 68),Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4632,(R Z7707 u44 44),(R u79 Z754 79)⟩,⟨(R u104 Z1845 104),Z5505,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2671 u20 20),Z6131,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3528,Z6892,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3587,(R Z6941 u44 44),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),Z4733,Z7747,(R u79 Z792 79)⟩,⟨Z1912,Z5537,Z1912,Z1912⟩,⟨Z2761,(R (R Z6246 u83 83) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u22 Z267 22),Z3765,(R Z7102 u44 44),(R u22 Z267 22)⟩,⟨Z1265,(R Z4901 u56 56),Z1265,Z1265⟩,⟨(R u104 Z2074 104),Z5671,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2992,(R Z6492 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R Z483 u42 42),(R Z4040 u56 56),(R (R Z7395 u83 83) u116 116),(R Z483 u42 42)⟩,⟨Z1482,Z5025,Z1482,Z1482⟩,⟨Z2278,Z5792,Z2278,Z2278⟩,⟨Z3182,Z6672,Z3182,Z3182⟩⟩,⟨⟨Z671,Z4436,(R Z7631 u116 116),Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5168,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6022 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R (R Z6815 u68 68) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R (R Z6977 u44 44) u92 92),(R u65 Z70 65)⟩,⟨Z1023,(R Z4765 u56 56),(R Z7810 u44 44),Z1023⟩,⟨(R u104 Z1951 104),Z5579,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2805 u86 86),(R Z6292 u83 83),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,Z7128,(R u15 Z315 15)⟩,⟨Z1301,Z4955,Z1301,Z1301⟩,⟨(R u106 Z2110 106),Z5713,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3023 63),Z6535,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4116,(R Z7433 u92 92),(R u15 Z513 15)⟩,⟨(R u22 Z1508 22),Z5056,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2317 u46 46),Z5834,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u110 Z3219 110),Z6710,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u110 Z712 110),Z4512,(R (R Z7655 u44 44) u92 92),(R u110 Z712 110)⟩,⟨(R u106 Z1753 106),Z5432,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6062,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3395,(R (R Z6834 u44 44) u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z154,Z3672,Z6999,Z154⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),Z4836,(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R u110 Z1970 110),Z5604,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u104 Z2888 104),(R Z6402 u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3877,Z7172,(R (R Z376 u24 24) u40 40)⟩,⟨Z1349,Z4980,Z1349,Z1349⟩,⟨(R u106 Z2176 106),(R Z5740 u56 56),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3086,Z6567,Z3086,Z3086⟩⟩,⟨⟨Z568,Z4188,Z7467,Z568⟩,⟨Z1532,Z5118,Z1532,Z1532⟩,⟨(R u110 Z2384 110),(R Z5906 u92 92),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3251 127),(R Z6730 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4584,(R Z7687 u92 92),(R u79 Z742 79)⟩,⟨Z1799,Z5469,Z1799,Z1799⟩,⟨(R u49 Z2597 49),Z6098,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z6872 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3722,(R Z7057 u83 83),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4864,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2058 104),(R Z5647 u56 56),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u113 Z2952 113),(R Z6456 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3954,(R Z7344 u83 83),(R u65 Z434 65)⟩,⟨Z1410,Z5003,Z1410,Z1410⟩,⟨Z2223,Z5760,Z2223,Z2223⟩,⟨(R u63 Z3127 63),(R Z6620 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4379,Z7588,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5145 u56 56),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5986 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z6778 u68 68) u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4648,(R Z7720 u116 116),(R u15 Z759 15)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5510,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2701 49),Z6140,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,(R Z6898 u116 116),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3553,(R Z6921 u83 83),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),Z4692,(R Z7730 u116 116),(R u15 Z764 15)⟩,⟨Z1880,Z5519,Z1880,Z1880⟩,⟨(R u113 Z2727 113),(R Z6151 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3738,(R Z7067 u83 83),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4874,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2063 104),Z5652,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2961,(R Z6470 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z3992,(R Z7352 u83 83),(R u65 Z449 65)⟩,⟨(R Z1420 u20 20),(R Z5009 u56 56),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2237,Z5779,Z2237,Z2237⟩,⟨(R u127 Z3151 127),(R Z6654 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4400,(R Z7600 u44 44),(R u15 Z633 15)⟩,⟨Z1606,(R Z5154 u56 56),Z1606,Z1606⟩,⟨Z2454,(R Z5995 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3295 127),(R Z6784 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z6961,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4742,(R Z7762 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1922,Z5542,Z1922,Z1922⟩,⟨(R u22 Z2773 22),(R Z6256 u83 83),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z291,Z3793,(R Z7108 u92 92),Z291⟩,⟨(R Z1283 u81 81),Z4908,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u104 Z2079 104),Z5679,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3002,Z6500,Z3002,Z3002⟩⟩,⟨⟨(R u106 Z492 106),Z4068,Z7413,(R u106 Z492 106)⟩,⟨Z1496,(R Z5033 u56 56),Z1496,Z1496⟩,⟨(R u106 Z2283 106),Z5807,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R Z3200 u46 46),(R Z6683 u44 44),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4460 u56 56),(R (R Z7638 u44 44) u92 92),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5187 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6028 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R Z6820 u68 68) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z6983,(R u1 Z92 1)⟩,⟨Z1064,Z4813,(R Z7836 u44 44),Z1064⟩,⟨(R u110 Z1958 110),(R Z5585 u56 56),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u63 Z2826 63),Z6311,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3859,Z7136,(R u79 Z335 79)⟩,⟨Z1320,Z4964,Z1320,Z1320⟩,⟨(R u106 Z2165 106),Z5719,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3045 127),Z6546,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4144,Z7443,(R u79 Z539 79)⟩,⟨Z1513,Z5101,Z1513,Z1513⟩,⟨(R u110 Z2328 110),(R Z5857 u56 56),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3232 63),(R Z6716 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z718,Z4536,(R (R Z7662 u44 44) u92 92),Z718⟩,⟨Z1772,Z5442,Z1772,Z1772⟩,⟨(R u49 Z2546 49),Z6079,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z6843 u44 44) u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3684,Z7015,(R Z165 u20 20)⟩,⟨Z1129,Z4848,Z1129,Z1129⟩,⟨(R Z1998 u40 40),Z5609,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6430 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3882,(R (R Z7302 u44 44) u83 83),(R u104 Z394 104)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4988 u56 56),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5747 u56 56),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R Z3096 u44 44),(R Z6583 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4332,Z7488,(R Z588 u44 44)⟩,⟨Z1542,Z5128,Z1542,Z1542⟩,⟨(R u110 Z2389 110),(R Z5958 u68 68),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3256 127),(R Z6738 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4608,(R Z7694 u116 116),(R u79 Z747 79)⟩,⟨Z1817,Z5484,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6112,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R (R Z6882 u68 68) u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z6927 u44 44) u83 83),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4708,Z7735,(R u15 Z768 15)⟩,⟨Z1893,(R Z5529 u56 56),Z1893,Z1893⟩,⟨(R u113 Z2738 113),Z6162,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3758,Z7072,(R u22 Z250 22)⟩,⟨Z1236,Z4890,Z1236,Z1236⟩,⟨(R u104 Z2067 104),(R Z5660 u56 56),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2978,(R (R Z6476 u44 44) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z459,Z4008,(R Z7360 u83 83),Z459⟩,⟨Z1468,Z5013,Z1468,Z1468⟩,⟨(R u106 Z2270 106),Z5784,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u127 Z3162 127),(R Z6663 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4411 u56 56),Z7611,(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z5159,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6008 u68 68),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3299 127),(R Z6792 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z6969,(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4750,(R Z7773 u116 116),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1931,Z5555,Z1931,Z1931⟩,⟨Z2790,(R (R Z6275 u44 44) u83 83),Z2790,Z2790⟩⟩,⟨⟨(R Z297 u86 86),Z3800,(R Z7117 u92 92),(R Z297 u86 86)⟩,⟨Z1288,Z4912,Z1288,Z1288⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨Z3006,Z6512,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z500 106),Z4084,(R Z7423 u92 92),(R u106 Z500 106)⟩,⟨Z1501,Z5045,Z1501,Z1501⟩,⟨Z2288,Z5813,Z2288,Z2288⟩,⟨Z3208,(R Z6688 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z703,Z4476,(R Z7643 u92 92),Z703⟩,⟨Z1725,(R Z5191 u56 56),Z1725,Z1725⟩,⟨(R u113 Z2528 113),(R Z6038 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,Z6990,(R u65 Z127 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4823 u56 56),(R Z7848 u44 44),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 Z1962 104),Z5594,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z2840 127),(R Z6331 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,Z7150,(R u79 Z344 79)⟩,⟨Z1324,Z4968,Z1324,Z1324⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5723,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3057 127),(R Z6558 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4160,(R Z7450 u116 116),(R u79 Z550 79)⟩,⟨(R u22 Z1517 22),Z5106,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5864,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3237 63),(R Z6721 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4544 u56 56),(R (R Z7675 u92 92) u116 116),(R u15 Z731 15)⟩,⟨Z1786,Z5455,Z1786,Z1786⟩,⟨(R u113 Z2573 113),(R Z6089 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3436,(R Z6848 u68 68),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3699,(R Z7029 u44 44),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),Z4853,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2004 104),Z5621,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),Z6444,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3894,(R Z7331 u83 83),(R u1 Z408 1)⟩,⟨Z1397,Z4992,Z1397,Z1397⟩,⟨Z2203,(R Z5751 u56 56),Z2203,Z2203⟩,⟨(R Z3118 u116 116),Z6596,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4356,(R (R Z7575 u92 92) u116 116),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1550 u86 86),Z5136,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R Z5968 u68 68) u83 83),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3260 127),(R Z6746 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4617,(R Z7702 u116 116),(R u79 Z751 79)⟩,⟨Z1828,(R Z5500 u56 56),Z1828,Z1828⟩,⟨Z2661,Z6126,Z2661,Z2661⟩,⟨Z3505,(R Z6889 u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z6933,(R u65 Z23 65)⟩,⟨(R u79 Z789 79),(R Z4724 u56 56),(R Z7743 u44 44),(R u79 Z789 79)⟩,⟨Z1899,Z5533,Z1899,Z1899⟩,⟨(R u113 Z2745 113),(R Z6234 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z262,Z3762,(R Z7095 u92 92),Z262⟩,⟨Z1260,(R Z4898 u56 56),Z1260,Z1260⟩,⟨(R u104 Z2071 104),Z5668,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z2989 u42 42),(R Z6486 u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z480,Z4028,(R Z7387 u83 83),Z480⟩,⟨Z1479,Z5019,Z1479,Z1479⟩,⟨Z2275,Z5788,Z2275,Z2275⟩,⟨(R u127 Z3166 127),Z6668,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4424,(R Z7625 u44 44),(R u79 Z659 79)⟩,⟨(R Z1655 u92 92),Z5163,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u110 (R u104 Z2494 104) 110),(R (R Z6018 u68 68) u116 116),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3318,(R Z6809 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3619,(R Z6973 u92 92),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z939 u20 20),Z4758,(R Z7795 u116 116),(R Z939 u20 20)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5563 u56 56),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2802 u86 86),(R Z6286 u83 83),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3830,(R Z7125 u116 116),(R u15 Z302 15)⟩,⟨Z1295,Z4920,Z1295,Z1295⟩,⟨(R Z2105 u42 42),Z5708,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3013,(R Z6522 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u106 Z505 106),Z4104,(R (R Z7429 u44 44) u92 92),(R u106 Z505 106)⟩,⟨(R u22 Z1505 22),Z5053,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2313,Z5828,Z2313,Z2313⟩,⟨(R u110 Z3213 110),(R Z6706 u116 116),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z708,Z4500,(R (R Z7649 u92 92) u116 116),Z708⟩,⟨(R Z1736 u42 42),(R Z5428 u56 56),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2534 113),(R Z6055 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R Z6830 u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z148,Z3665,Z6995,Z148⟩,⟨(R u22 Z1085 22),Z4829,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z1966 104),Z5599,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z2850 127),Z6342,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z3874,(R Z7166 u44 44),Z354⟩,⟨(R Z1337 u92 92),(R Z4976 u56 56),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z5730,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3068,Z6563,Z3068,Z3068⟩⟩,⟨⟨Z562,(R Z4180 u56 56),Z7459,Z562⟩,⟨Z1527,Z5114,Z1527,Z1527⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z5869 u56 56),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3248 127),(R (R Z6726 u44 44) u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4572,(R (R Z7681 u44 44) u92 92),(R u15 Z736 15)⟩,⟨Z1791,Z5462,Z1791,Z1791⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6093,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3455,(R (R Z6858 u44 44) u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3716,Z7036,(R u1 Z213 1)⟩,⟨(R Z1181 u83 83),Z4857,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z2010 104),Z5630,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2940 113),(R Z6453 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3922,(R (R Z7341 u83 83) u92 92),(R u1 Z423 1)⟩,⟨Z1404,Z5000,Z1404,Z1404⟩,⟨(R Z2214 u44 44),Z5757,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6610 u44 44),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4372,(R Z7583 u44 44),(R (R Z616 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5140,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5980 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z6768 u68 68) u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4636,(R Z7709 u116 116),(R u79 Z755 79)⟩,⟨Z1846,(R Z5506 u56 56),Z1846,Z1846⟩,⟨(R (R Z2672 u20 20) u56 56),Z6132,(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,⟨Z3530,Z6893,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R Z6943 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),Z4737,(R Z7756 u116 116),(R u79 Z793 79)⟩,⟨Z1917,Z5538,Z1917,Z1917⟩,⟨(R u22 Z2763 22),(R (R Z6248 u83 83) u92 92),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨Z269,Z3767,(R Z7104 u116 116),Z269⟩,⟨Z1267,(R Z4902 u56 56),Z1267,Z1267⟩,⟨(R u104 Z2075 104),Z5675,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u106 Z2994 106),Z6494,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4044,(R (R Z7396 u83 83) u116 116),(R Z484 u42 42)⟩,⟨Z1490,(R Z5026 u56 56),Z1490,Z1490⟩,⟨(R u106 Z2279 106),(R Z5793 u56 56),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3184,(R (R Z6678 u44 44) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z676,Z4440,Z7632,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5169 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),(R Z6023 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3322,(R Z6816 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3635,(R (R Z6979 u92 92) u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u22 Z1025 22),Z4766,(R Z7815 u116 116),(R u22 Z1025 22)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R Z5581 u56 56),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨Z2806,(R Z6302 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3848,Z7129,(R u15 Z318 15)⟩,⟨Z1304,Z4956,Z1304,Z1304⟩,⟨(R u106 Z2113 106),(R Z5714 u56 56),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),Z6537,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4120,Z7434,(R u15 Z518 15)⟩,⟨(R u22 Z1509 22),Z5091,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2318 u46 46),(R Z5835 u56 56),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3220 110),Z6711,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u110 Z713 110),Z4516,(R (R Z7657 u92 92) u116 116),(R u110 Z713 110)⟩,⟨Z1761,Z5433,Z1761,Z1761⟩,⟨Z2541,Z6063,Z2541,Z2541⟩,⟨Z3397,(R (R Z6836 u68 68) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z156,Z3677,Z7000,Z156⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),Z4837,(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z1977,(R Z5605 u56 56),Z1977,Z1977⟩,⟨(R u88 Z2889 88),(R Z6404 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3878,(R (R Z7295 u83 83) u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨Z1355,Z4981,Z1355,Z1355⟩,⟨(R u106 Z2177 106),Z5742,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3089,Z6568,Z3089,Z3089⟩⟩,⟨⟨Z573,Z4316,(R (R Z7480 u44 44) u116 116),Z573⟩,⟨Z1533,Z5123,Z1533,Z1533⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z5935 u44 44),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3252 127),(R Z6733 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4588,Z7688,(R u79 Z743 79)⟩,⟨Z1812,(R Z5470 u56 56),Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z6099,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,(R (R (R Z6875 u44 44) u68 68) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3724,(R Z7058 u83 83),(R u65 Z227 65)⟩,⟨(R u88 Z1217 88),(R Z4865 u56 56),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 Z2059 104),Z5648,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u113 Z2953 113),(R Z6458 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3966,(R Z7345 u83 83),(R u65 Z437 65)⟩,⟨Z1413,Z5004,Z1413,Z1413⟩,⟨Z2224,Z5764,Z2224,Z2224⟩,⟨(R u63 Z3128 63),Z6622,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4380,Z7589,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5146,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5988 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6780 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4676,Z7722,(R u15 Z760 15)⟩,⟨Z1871,Z5511,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6146,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3538,Z6899,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R Z6922 u83 83),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4696,(R Z7731 u116 116),(R u15 Z765 15)⟩,⟨Z1886,Z5521,Z1886,Z1886⟩,⟨(R u113 Z2731 113),(R Z6152 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,Z7069,(R u65 Z239 65)⟩,⟨(R u88 Z1228 88),Z4875,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z2064 104),Z5653,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2965,(R Z6472 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z3996,(R Z7354 u83 83),(R u65 Z450 65)⟩,⟨Z1447,Z5010,Z1447,Z1447⟩,⟨Z2238,(R Z5780 u56 56),Z2238,Z2238⟩,⟨(R u127 Z3152 127),(R Z6655 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4404,(R Z7602 u116 116),(R u15 Z634 15)⟩,⟨Z1619,Z5155,Z1619,Z1619⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5999 u68 68),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3296 127),(R (R Z6788 u44 44) u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z6965,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4747,(R Z7766 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5547,Z1923,Z1923⟩,⟨(R Z2774 u56 56),(R Z6260 u83 83),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R Z294 u86 86),Z3794,(R (R Z7113 u44 44) u92 92),(R Z294 u86 86)⟩,⟨(R Z1285 u81 81),Z4909,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u104 Z2080 104),(R Z5695 u56 56),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u106 Z3003 106),Z6503,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4072,Z7414,(R u106 Z495 106)⟩,⟨Z1497,Z5034,Z1497,Z1497⟩,⟨(R u106 Z2284 106),(R Z5808 u56 56),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3201 u46 46),(R Z6684 u44 44),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z695 u46 46),Z4464,(R (R Z7640 u92 92) u116 116),(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6030,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R Z6821 u68 68) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,Z6984,(R u1 Z100 1)⟩,⟨Z1065,Z4815,(R Z7840 u116 116),Z1065⟩,⟨(R u110 Z1959 110),Z5586,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2829 u56 56),Z6319,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,Z7139,(R u79 Z340 79)⟩,⟨Z1321,Z4965,Z1321,Z1321⟩,⟨(R u106 Z2166 106),Z5720,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3049 127),Z6547,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4148,Z7444,(R u79 Z543 79)⟩,⟨(R u22 Z1514 22),Z5103,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u110 Z2329 110),(R Z5860 u56 56),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3233 63),(R Z6718 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4540,(R (R Z7664 u92 92) u116 116),(R u15 Z726 15)⟩,⟨Z1773,Z5443,Z1773,Z1773⟩,⟨(R u49 Z2547 49),(R Z6082 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R Z6845 u68 68) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3686,(R Z7024 u116 116),(R Z167 u20 20)⟩,⟨Z1141,Z4849,Z1141,Z1141⟩,⟨(R Z1999 u40 40),Z5613,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2912,(R Z6438 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3883,(R (R Z7320 u83 83) u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1390 u92 92),Z4989,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2182 106),Z5748,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3097 u44 44),(R Z6591 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),Z4336,(R Z7567 u92 92),(R Z590 u44 44)⟩,⟨Z1545,Z5129,Z1545,Z1545⟩,⟨(R u110 Z2390 110),(R Z5959 u68 68),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3257 127),(R Z6739 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4612 u56 56),Z7695,(R u79 Z748 79)⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨(R u113 Z2634 113),Z6120,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z6883 u68 68),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z6929 u83 83) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R Z4712 u56 56),(R Z7736 u44 44),(R u79 Z785 79)⟩,⟨Z1894,Z5530,Z1894,Z1894⟩,⟨(R u113 Z2739 113),Z6164,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z251,Z3759,Z7074,Z251⟩,⟨Z1256,Z4892,Z1256,Z1256⟩,⟨(R u104 Z2068 104),Z5661,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2986 u42 42),(R (R Z6481 u92 92) u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z460,Z4012,(R Z7361 u83 83),Z460⟩,⟨Z1470,Z5016,Z1470,Z1470⟩,⟨(R u106 Z2271 106),Z5785,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3163 127),(R Z6664 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4412 u56 56),(R Z7618 u44 44),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z5160,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6010 u44 44) u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3300 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z6970,(R u1 Z42 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4754,(R (R Z7788 u44 44) u116 116),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1934,(R Z5556 u56 56),Z1934,Z1934⟩,⟨Z2796,(R (R Z6276 u44 44) u83 83),Z2796,Z2796⟩⟩,⟨⟨(R Z298 u86 86),Z3813,Z7118,(R Z298 u86 86)⟩,⟨Z1291,Z4917,Z1291,Z1291⟩,⟨Z2095,(R Z5705 u56 56),Z2095,Z2095⟩,⟨(R u106 Z3007 106),(R Z6514 u44 44),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z501 106),Z4088,(R Z7424 u92 92),(R u106 Z501 106)⟩,⟨(R u22 Z1502 22),(R Z5048 u56 56),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2293,(R Z5814 u56 56),Z2293,Z2293⟩,⟨(R u110 Z3209 110),(R Z6702 u116 116),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z705,Z4480,(R Z7644 u92 92),Z705⟩,⟨(R Z1733 u42 42),Z5192,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2530 113),(R Z6040 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R (R Z6827 u68 68) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,Z6991,(R u65 Z129 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4824,(R Z7852 u116 116),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z1963 104),(R Z5595 u56 56),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z2846 127),(R Z6332 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,Z7151,(R u79 Z346 79)⟩,⟨(R u82 Z1331 82),Z4969,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u106 Z2170 106),Z5724,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3061 127),(R Z6559 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4168,Z7451,(R u79 Z551 79)⟩,⟨(R u22 Z1518 22),Z5111,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u110 Z2377 110),Z5865,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3238 63),(R Z6722 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4548,(R Z7676 u92 92),(R u15 Z732 15)⟩,⟨Z1787,Z5456,Z1787,Z1787⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6090 u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3437,(R (R Z6851 u44 44) u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3701,(R Z7030 u44 44),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),Z4854,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2006 104),(R Z5622 u56 56),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2926 49),Z6448,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3898,(R (R Z7332 u83 83) u92 92),(R u1 Z411 1)⟩,⟨Z1398,Z4993,Z1398,Z1398⟩,⟨Z2204,Z5752,Z2204,Z2204⟩,⟨(R (R Z3119 u92 92) u116 116),Z6599,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4360 u56 56),(R Z7576 u92 92),(R Z613 u68 68)⟩,⟨(R Z1551 u86 86),Z5137,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u110 Z2394 110),(R Z5970 u68 68),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3263 127),(R Z6747 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4620,Z7703,(R u79 Z752 79)⟩,⟨Z1834,(R Z5503 u56 56),Z1834,Z1834⟩,⟨(R (R Z2669 u20 20) u56 56),Z6128,(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R Z6934 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4728 u56 56),(R Z7745 u116 116),(R u79 Z790 79)⟩,⟨Z1901,Z5534,Z1901,Z1901⟩,⟨Z2750,(R Z6242 u83 83),Z2750,Z2750⟩⟩,⟨⟨(R u22 Z263 22),Z3763,Z7096,(R u22 Z263 22)⟩,⟨Z1262,Z4899,Z1262,Z1262⟩,⟨(R u104 Z2072 104),(R Z5669 u56 56),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2990 u42 42),(R Z6488 u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z4032,(R (R Z7390 u44 44) u83 83),(R Z481 u42 42)⟩,⟨Z1480,Z5020,Z1480,Z1480⟩,⟨Z2276,Z5790,Z2276,Z2276⟩,⟨Z3175,Z6670,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4428,(R Z7626 u44 44),(R u79 Z660 79)⟩,⟨Z1659,Z5164,Z1659,Z1659⟩,⟨(R u110 (R u104 Z2495 104) 110),(R (R Z6019 u68 68) u116 116),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨Z3319,(R Z6812 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z6974 u92 92),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z4759,(R Z7805 u116 116),(R Z940 u20 20)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5564,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2803 u86 86),(R Z6288 u83 83),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,Z7126,(R u15 Z308 15)⟩,⟨Z1298,Z4953,Z1298,Z1298⟩,⟨(R Z2107 u42 42),Z5709,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,Z6526,Z3018,Z3018⟩⟩,⟨⟨Z506,Z4108,(R (R Z7431 u92 92) u116 116),Z506⟩,⟨Z1506,(R Z5054 u56 56),Z1506,Z1506⟩,⟨Z2314,(R Z5832 u56 56),Z2314,Z2314⟩,⟨Z3214,(R Z6707 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z709,(R Z4504 u56 56),(R Z7650 u92 92),Z709⟩,⟨(R Z1737 u42 42),Z5429,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2535 113),(R Z6056 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,(R Z6831 u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z150,Z3666,(R Z6996 u44 44),Z150⟩,⟨(R u22 Z1086 22),Z4834,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u110 Z1968 110),Z5600,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z2852 127),Z6344,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z364,Z3875,(R Z7170 u116 116),Z364⟩,⟨Z1341,Z4977,Z1341,Z1341⟩,⟨(R u110 (R u106 Z2174 106) 110),Z5731,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3071,Z6564,Z3071,Z3071⟩⟩,⟨⟨Z565,Z4184,Z7462,Z565⟩,⟨Z1529,Z5116,Z1529,Z1529⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5870 u56 56),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3249 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4576,(R (R Z7685 u92 92) u116 116),(R u15 Z738 15)⟩,⟨Z1796,Z5463,Z1796,Z1796⟩,⟨Z2594,Z6094,Z2594,Z2594⟩,⟨Z3456,(R Z6861 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3718,(R Z7055 u83 83),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4858,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2029,Z5639,Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R Z6454 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3938,(R (R Z7342 u83 83) u92 92),(R u1 Z424 1)⟩,⟨Z1406,Z5001,Z1406,Z1406⟩,⟨Z2215,(R Z5758 u56 56),Z2215,Z2215⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6611 u44 44),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4376,Z7586,(R (R Z617 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5142,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5982 u68 68) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R (R (R Z6774 u44 44) u68 68) u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4640 u56 56),Z7710,(R u79 Z757 79)⟩,⟨(R u104 Z1849 104),(R Z5507 u56 56),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2673 u20 20) u56 56),Z6135,(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,⟨Z3531,Z6895,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,Z6945,(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4738,Z7757,(R u79 Z794 79)⟩,⟨Z1918,(R Z5539 u56 56),Z1918,Z1918⟩,⟨Z2770,(R Z6250 u83 83),Z2770,Z2770⟩⟩,⟨⟨Z277,Z3771,Z7105,Z277⟩,⟨Z1268,Z4903,Z1268,Z1268⟩,⟨(R u104 Z2076 104),Z5676,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2995,Z6495,Z2995,Z2995⟩⟩,⟨⟨(R Z485 u42 42),Z4048,(R Z7397 u83 83),(R Z485 u42 42)⟩,⟨Z1491,Z5027,Z1491,Z1491⟩,⟨(R u106 Z2280 106),Z5803,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3188,(R (R Z6679 u44 44) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z688,Z4448,(R Z7633 u92 92),Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5171,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6024 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z6817 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z6980 u92 92),Z88⟩,⟨(R u22 Z1026 22),Z4767,(R Z7816 u116 116),(R u22 Z1026 22)⟩,⟨(R u104 Z1953 104),Z5582,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z2820 63),(R Z6304 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,Z7131,(R u15 Z320 15)⟩,⟨Z1307,Z4958,Z1307,Z1307⟩,⟨Z2135,Z5715,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6538,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4132,Z7436,(R u15 Z519 15)⟩,⟨Z1510,Z5093,Z1510,Z1510⟩,⟨(R Z2319 u46 46),(R Z5836 u56 56),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3222 110),Z6712,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u110 Z715 110),Z4520,(R Z7658 u92 92),(R u110 Z715 110)⟩,⟨Z1765,Z5435,Z1765,Z1765⟩,⟨(R u49 Z2542 49),Z6067,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R Z6837 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z159,Z3680,(R Z7006 u116 116),Z159⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z4838,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z1989,Z5606,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6408,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3879,(R Z7296 u83 83),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,Z4982,Z1364,Z1364⟩,⟨(R u106 Z2178 106),Z5743,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3092 u44 44),Z6571,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z576,Z4320,(R Z7481 u44 44),Z576⟩,⟨Z1536,(R Z5124 u56 56),Z1536,Z1536⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z5942 u116 116),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3253 127),(R Z6735 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4592,Z7689,(R u79 Z744 79)⟩,⟨Z1813,Z5471,Z1813,Z1813⟩,⟨(R u49 Z2607 49),(R Z6106 u83 83),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3463,(R (R Z6876 u44 44) u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3733,(R (R Z7063 u44 44) u83 83),(R u65 Z232 65)⟩,⟨(R u88 Z1218 88),Z4866,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2060 104),Z5649,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u113 Z2955 113),(R Z6460 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3970,(R (R Z7348 u44 44) u83 83),(R u65 Z440 65)⟩,⟨(R Z1415 u20 20),Z5006,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2229,(R Z5765 u56 56),Z2229,Z2229⟩,⟨(R u63 Z3136 63),Z6623,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4384,(R Z7594 u116 116),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5147,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5990 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4680,(R (R Z7724 u44 44) u116 116),(R u15 Z761 15)⟩,⟨Z1873,Z5512,Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z6147,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z6900,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35345 ok35345)
