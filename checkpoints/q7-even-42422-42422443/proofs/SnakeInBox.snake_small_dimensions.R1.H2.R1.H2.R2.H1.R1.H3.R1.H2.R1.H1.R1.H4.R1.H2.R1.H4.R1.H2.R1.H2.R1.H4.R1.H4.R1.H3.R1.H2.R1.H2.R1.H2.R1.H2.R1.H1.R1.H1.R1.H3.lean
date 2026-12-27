import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 1099000915765919782) (lf 57349)) (node (lf 4362346513) (lf 138551552344110) (lf 9003001974662858768392) (lf 4362346513)) (node (lf 127008023109831) (lf 7600833263271384809500) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 12885590080) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325703) (lf 3178833) (lf 12818677816) (lf 92919001325703)) (node (lf 127554691580040) (lf 1008923975214694486) (lf 127550328602660) (lf 127554691580040)) (node (lf 132505178595473) (lf 819747494782418984) (lf 132505178595473) (lf 132505178595473)) (node (lf 1080995317913796814) (lf 981902372551442516) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5570453523) (lf 3375481) (lf 1044943978019749958) (lf 5570453523)) (node (lf 12550824083) (lf 1116971880478523408) (lf 990885383758381098) (lf 12550824083)) (node (lf 1777753) (lf 8855274919476792344620) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1004423672310235144) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 1135014318682636312) (lf 1044953873624399960) (lf 6107144219)) (node (lf 68723570860061) (lf 7084324427007554584600) (lf 9002983994349209714758) (lf 68723570860061)) (node (lf 15101304989) (lf 16107044910) (lf 15101304989) (lf 15101304989)) (node (lf 974943) (lf 103360468844580) (lf 974943) (lf 974943)))) (node (node (node (lf 1335431) (lf 3195179) (lf 1098983323848310826) (lf 1335431)) (node (lf 352291) (lf 981891933633462330) (lf 990873288056438804) (lf 352291)) (node (lf 15772278987) (lf 6863008536317934354460) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 8043744292016778559552) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269899) (lf 3490135) (lf 945859282216828988) (lf 1269899)) (node (lf 1417261) (lf 1135039060579942512) (lf 107759387836452) (lf 1417261)) (node (lf 133605361377491) (lf 9297978760649094119464) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731804368) (lf 9298167937122211463254) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10182981044251920580612) (lf 3441023) (lf 990902981514461258) (lf 10182981044251920580612)) (node (lf 1499191) (lf 8264979093723850162192) (lf 972891874627551288) (lf 1499191)) (node (lf 136904298930391) (lf 136350985551916) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283609) (lf 860280997248581652) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478020867438799962132) (lf 1116999920441557020) (lf 1098999268176199772) (lf 10478020867438799962132)) (node (lf 12953559197) (lf 100065759117336) (lf 990907373990936658) (lf 12953559197)) (node (lf 106389051217826615441096736) (lf 1117024657037197358) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9445859000902036996286) (lf 118753631862820) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3326265) (lf 990889780932476978) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 1080971125838446656) (lf 9002947938064399990804) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 10469670940) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465828) (lf 138552290541646) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1286289) (lf 3318163) (lf 936856487451033668) (lf 1286289)) (node (lf 25841409253391) (lf 702640709794234384) (lf 115455969345572) (lf 25841409253391)) (node (lf 64327135158293) (lf 123156577386536) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 860268901815189512) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 864780748316999696) (lf 972891875097378896) (lf 10268893319)) (node (lf 66524279136297) (lf 8265069165716397735952) (lf 7969885255928744820796) (lf 66524279136297)) (node (lf 138003542139091) (lf 8855446056262632734764) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 1004413777510744084) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939732) (lf 864785690951942188) (lf 747672307484622856) (lf 8117414157133615939732)) (node (lf 1581121) (lf 113259898847256) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 12214501430) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 860285396503117862) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 114362027737144) (lf 11208351879)) (node (lf 31338833174537) (lf 16644595832) (lf 93462246801444) (lf 31338833174537)) (node (lf 8781650092566125297806) (lf 8265123215508996046876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314408036) (lf 138553498501216) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3309929) (lf 122608700719172) (lf 13892706439)) (node (lf 7583834157) (lf 6715389541134645952528) (lf 6936777505910978658346) (lf 7583834157)) (node (lf 65426780905495) (lf 1080958476085477420) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712114405) (lf 882780300131205128) (lf 16712114405) (lf 16712114405))) (node (node (lf 84122774184073) (lf 774708756306296856) (lf 1004421478253002834) (lf 84122774184073)) (node (lf 103916399648939) (lf 702645107840745496) (lf 936856481880997956) (lf 103916399648939)) (node (lf 51133398294557) (lf 1008908577555300398) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 81371108990996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564827) (lf 1135001675037114412) (lf 765686710691774472) (lf 1564827)) (node (lf 1663171) (lf 9298122867041077215256) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 105565599039546) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 1004417077253636134) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548869) (lf 3490079) (lf 1004406082405629994) (lf 548869)) (node (lf 10805813393) (lf 927848737836482614) (lf 945837291111481364) (lf 10805813393)) (node (lf 963883583311200390) (lf 9150359765465805717532) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274567) (lf 131954281152576) (lf 7047274567) (lf 7047274567))) (node (node (lf 92919001391241) (lf 3293521) (lf 134148203995192) (lf 92919001391241)) (node (lf 1400875) (lf 1117010368419266646) (lf 909830483788398628) (lf 1400875)) (node (lf 132506252353681) (lf 927833887449923624) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084186217) (lf 1080983764853276756) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161191059) (lf 3506553) (lf 108858899685446) (lf 14161191059)) (node (lf 133603213598867) (lf 100065222246416) (lf 882803390747803698) (lf 133603213598867)) (node (lf 66526963769431) (lf 7600923344060025405484) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 105012488142856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 107212853067804) (lf 118754504335448) (lf 12550643867)) (node (lf 68723570745373) (lf 9150359763266782461976) (lf 8117513259410799607882) (lf 68723570745373)) (node (lf 1826911) (lf 1080977167783411758) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 108864469516324) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3326257) (lf 882810542271004722) (lf 1597579)) (node (lf 1466531) (lf 1135014320964337722) (lf 7305793440084505690132) (lf 1466531)) (node (lf 8634058124478159274122) (lf 9150404801462079504412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860044900) (lf 8855446067257749012544) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476885643) (lf 3227993) (lf 1044940129527726140) (lf 11476885643)) (node (lf 33538124898341) (lf 6346364587667236257808) (lf 108858899480612) (lf 33538124898341)) (node (lf 1089988771729391762) (lf 105564391079976) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679219) (lf 9150666047623862812768) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876947) (lf 878287698908119056) (lf 1044946171204460618) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 7600923328666862616592) (lf 972892974139195448) (lf 93696104730989123407855638)) (node (lf 136354476007638) (lf 8855364991469339918380) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153058410315284712) (lf 105013293023252) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10478164998020038606868) (lf 878296496611885096) (lf 127550597431391) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 9150404799263056248856) (lf 9003002018643323879512) (lf 12684992669)) (node (lf 123709890961617) (lf 837769591886659638) (lf 123709890961617) (lf 123709890961617)) (node (lf 8658067553) (lf 122610311200804) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 105015306715186) (lf 13221666949)) (node (lf 1035927981128999074) (lf 13825761358) (lf 972858890620960788) (lf 1035927981128999074)) (node (lf 43435743043599) (lf 131951865233436) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621449384) (lf 16107044948) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1417349) (lf 3473761) (lf 945863680263340100) (lf 1417349)) (node (lf 3154485265) (lf 8855139796094808195088) (lf 118754504278052) (lf 3154485265)) (node (lf 64327403610181) (lf 1080956277062533160) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867109) (lf 74773166325768) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429642899) (lf 927848735286345744) (lf 1004423677142073424) (lf 14429642899)) (node (lf 66524816023577) (lf 1008885487811330064) (lf 7969930291925018607676) (lf 66524816023577)) (node (lf 120410684874907) (lf 9298239971626505338924) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 945860935041040404) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 13087637548) (lf 882780298319003656) (lf 221207)) (node (lf 96718788228421268288241696) (lf 123155503644696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 7896134305132256542774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248821441) (lf 860290894061338662) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 115455096930360) (lf 13356032135)) (node (lf 2751766537) (lf 963883583041880142) (lf 936842186350477348) (lf 2751766537)) (node (lf 62128917192783) (lf 9298167905236374257692) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788191944845590572) (lf 981897974504915022) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5435957257) (lf 3244397) (lf 909835989198389318) (lf 5435957257)) (node (lf 7583637521) (lf 774698306382430224) (lf 93465736577066) (lf 7583637521)) (node (lf 135804250415315) (lf 7084369473998944649260) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 1004411577682149384) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307817394325) (lf 878307490654584856) (lf 1044950575089516626) (lf 119307817394325)) (node (lf 102816351084699) (lf 6346436649659320827928) (lf 945863681135755332) (lf 102816351084699)) (node (lf 68725987057693) (lf 12885426222) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 1099000914557960212) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826967) (lf 107214866432046) (lf 74774038904840) (lf 1826967)) (node (lf 1459212463387459588) (lf 9150666008041444212760) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1876069) (lf 119859250413626) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 972868785353195558) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 1004411579963850794) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 1008913531129298998) (lf 1098959680723779604) (lf 12953329817)) (node (lf 1663051) (lf 10469359644) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 8855365002464456196160) (lf 16040927463) (lf 16040927463))) (node (node (lf 756688309476966532) (lf 3227987) (lf 1004410481660166204) (lf 756688309476966532)) (node (lf 102815948431499) (lf 1117012567442522202) (lf 103361341259812) (lf 102815948431499)) (node (lf 63227757764691) (lf 1134999473395974184) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584194641) (lf 1117015860944044116) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161240211) (lf 3375485) (lf 936859785985917002) (lf 14161240211)) (node (lf 16443138197) (lf 8043600150440423374864) (lf 972880879511109688) (lf 16443138197)) (node (lf 53332287332377) (lf 8265006130714777223212) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950943320) (lf 1098953083654496264) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627467) (lf 13087506460) (lf 1099000919121363032) (lf 12550627467)) (node (lf 12953559227) (lf 864774695634190360) (lf 1098989367538319434) (lf 12953559227)) (node (lf 778319) (lf 123151745450030) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 111057050353700) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3309875) (lf 1004413779524010034) (lf 1089541)) (node (lf 10773348921001831055364) (lf 105564055699520) (lf 8117450179329202356244) (lf 10773348921001831055364)) (node (lf 1663173) (lf 105563585773596) (lf 1663173) (lf 1663173)) (node (lf 13282196226605860028456) (lf 9298239982621621616704) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11611021451) (lf 3391835) (lf 1098983325056270396) (lf 11611021451)) (node (lf 7315234853) (lf 7084234350616960499728) (lf 111057922768932) (lf 7315234853)) (node (lf 48933972369477) (lf 8043645199630836695080) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 12818571300) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876933) (lf 89619861717008) (lf 122609103372362) (lf 10268876933)) (node (lf 1107989974220161190) (lf 9150449830861283524624) (lf 1044953867785797688) (lf 1107989974220161190)) (node (lf 1117015867454570648) (lf 1008900880974118956) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615731) (lf 882810540257738772) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719730843) (lf 13087604776) (lf 1099005867393450088) (lf 121508719730843)) (node (lf 1564735) (lf 105563317338136) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 105565330604086) (lf 123709622460577) (lf 123709622460577)) (node (lf 8658034753) (lf 12818677796) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 122608163455032) (lf 2617368583)) (node (lf 1384489) (lf 14362001443) (lf 9003056024455457079316) (lf 1384489)) (node (lf 131405666967751) (lf 8855364982673246896156) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 131955757547606) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3162467) (lf 990899682979577924) (lf 5301739535)) (node (lf 7583686697) (lf 7084306408210998558736) (lf 127550597431332) (lf 7583686697)) (node (lf 51132995510293) (lf 9150593959243499175976) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 1004393985495842824) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7896026202252887867526) (lf 1008895936393117712) (lf 114362027966544) (lf 7896026202252887867526)) (node (lf 11511308765289750265880) (lf 9298140877041540218896) (lf 7453376426261984362564) (lf 11511308765289750265880)) (node (lf 9224371956933029675162) (lf 12214255662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 1004421474092253204) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86441664369572614215221262) (lf 1008900880973791267) (lf 990866690986508296) (lf 86441664369572614215221262)) (node (lf 1153027620231151776) (lf 963853888913047576) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 1080963973643927606) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 1004410480183771174) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666230281) (lf 3162443) (lf 118753631862840) (lf 22541666230281)) (node (lf 57727112224777) (lf 1080977173353726030) (lf 1098971775351734308) (lf 57727112224777)) (node (lf 1513271053890756686) (lf 6715389554328785485864) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584210991) (lf 8265105228598277226574) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715081) (lf 3285391) (lf 936857580520210502) (lf 10805715081)) (node (lf 11216124835160998084624) (lf 9297933711458680799248) (lf 8117450191423830261802) (lf 11216124835160998084624)) (node (lf 135804116164807) (lf 8855256905078282829868) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 936853734980976648) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969714099905612644488) (lf 107212584943640) (lf 115455969452114) (lf 7969714099905612644488)) (node (lf 9224227824150619963546) (lf 92369177608216) (lf 972885278900027460) (lf 9224227824150619963546)) (node (lf 12839492374438441861148) (lf 1008911876090232878) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345000124) (lf 105014769303588) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 1597486) (lf 882780301003620360) (lf 1318945)) (node (lf 125357547602052) (lf 6862945485923151052828) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258149) (lf 8855364999165921312826) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 1044940128051331110) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 990896932791222314) (lf 1335429)) (node (lf 15101075617) (lf 12483584058) (lf 9002812830075578630164) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 1008892084880785436) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911047) (lf 981890277923520576) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3391829) (lf 1004413780195098684) (lf 2885804043)) (node (lf 1053944578930204834) (lf 1117015865977405536) (lf 936856480001851428) (lf 1053944578930204834)) (node (lf 102157552558725185994768402) (lf 7896026211044618059816) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731804368) (lf 9150566962934502342742) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 46731190542357) (lf 3539325) (lf 1004418179181199434) (lf 46731190542357)) (node (lf 134153036513428) (lf 9297978747454954586128) (lf 990899676335603768) (lf 134153036513428)) (node (lf 12691792317210438565912) (lf 113261241024556) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 113643749955257345633878072) (lf 122605478903828) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 981891931620196380) (lf 120959097733212) (lf 1286173)) (node (lf 16980091067) (lf 1080947480969199640) (lf 9003002014245277368400) (lf 16980091067)) (node (lf 1827023) (lf 1135026961187029038) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 115461539381284) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 945860937054306354) (lf 2483200005)) (node (lf 56628540203047) (lf 981891934036115520) (lf 9002902902068126203924) (lf 56628540203047)) (node (lf 1810641) (lf 8265006121918684200988) (lf 1810641) (lf 1810641)) (node (lf 136905372803301) (lf 119860592590926) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1417355) (lf 3178845) (lf 1004411581708681284) (lf 1417355)) (node (lf 12617883818) (lf 9150269686876188377104) (lf 114356457701412) (lf 12617883818)) (node (lf 64327672045651) (lf 9298023796645367906344) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 115461539487826) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 837748699420712976) (lf 945870283775557712) (lf 3691192343)) (node (lf 35737953558569) (lf 123154966773776) (lf 127550597431352) (lf 35737953558569)) (node (lf 50033349713947) (lf 8265105209906579554348) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332443) (lf 891794096455729172) (lf 8255332443) (lf 8255332443))) (node (node (lf 12684861589) (lf 878301994438541356) (lf 666607514057605128) (lf 12684861589)) (node (lf 516143) (lf 8265006119719660945432) (lf 516143) (lf 516143)) (node (lf 9445746397716005126304) (lf 8265006136212335362102) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050865) (lf 134148203995172) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 108858027065400) (lf 9597689991)) (node (lf 57727112241189) (lf 15033720928) (lf 882796790993436708) (lf 57727112241189)) (node (lf 113813078204559) (lf 1116978477548601372) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 136354072559706) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3342691) (lf 1044942872669577284) (lf 9731956875)) (node (lf 4362444841) (lf 8855193839290336739344) (lf 972868784883171366) (lf 4362444841)) (node (lf 1761367) (lf 11543101484) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 105012487716872) (lf 16712114419) (lf 16712114419))) (node (node (lf 48932092846101) (lf 1116982327450206224) (lf 1098992666073096272) (lf 48932092846101)) (node (lf 32439015923739) (lf 9150666003643397701648) (lf 7969903274725300846660) (lf 32439015923739)) (node (lf 53332555817045) (lf 1135007169977434158) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 1044940126843371540) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564833) (lf 1080958479508570156) (lf 747672308692598792) (lf 1564833)) (node (lf 614467) (lf 8043744270026546003992) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 8265105215404137693238) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 909818390569893926) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098951421958) (lf 3293515) (lf 122610311200824) (lf 9740061028098951421958)) (node (lf 57728185999369) (lf 123158389325908) (lf 107756703383588) (lf 57728185999369)) (node (lf 16174948559) (lf 8264916056523206393896) (lf 16174948559) (lf 16174948559)) (node (lf 16175194343) (lf 9150566958536455831630) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3277173) (lf 972886377539240006) (lf 1204243)) (node (lf 11289920815357025861650) (lf 9664053264) (lf 8117513241818613563434) (lf 11289920815357025861650)) (node (lf 8191327264458147414166) (lf 102266124582956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 1004418174752014344) (lf 16577880247) (lf 16577880247))) (node (node (lf 972865490711117960) (lf 1008895936929988632) (lf 1099000918718709842) (lf 972865490711117960)) (node (lf 35738222026781) (lf 9297915701458217795608) (lf 1098986069003436100) (lf 35738222026781)) (node (lf 16980353243) (lf 13825065006) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 12818251812) (lf 1056887) (lf 1056887))) (node (node (lf 6509830173) (lf 119859854393390) (lf 8117513223126915891208) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 6715389547731715719196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564549) (lf 8855446063959214129210) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 91266713640998) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 860285396771553322) (lf 90117)) (node (lf 6509830161) (lf 878304194132918326) (lf 765693303332306964) (lf 6509830161)) (node (lf 118211393151111) (lf 774704903452196892) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 117660629778496) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432581) (lf 3211601) (lf 7248535608) (lf 84122371432581)) (node (lf 127554691580040) (lf 1008923977362178134) (lf 7248216100) (lf 127554691580040)) (node (lf 16175079633) (lf 837761893560336424) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 1008923970718318676) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3408249) (lf 1044943972181205062) (lf 10134659219)) (node (lf 16308986035) (lf 1134986279256440848) (lf 9003001993354556440618) (lf 16308986035)) (node (lf 53332287348821) (lf 9150422824656682041388) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440393785) (lf 1044940126038065160) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6107389979) (lf 774708756574732316) (lf 1044953867785855064) (lf 6107389979)) (node (lf 35738221912093) (lf 94568200896536) (lf 9003002008747719229510) (lf 35738221912093)) (node (lf 139103322218653) (lf 16643981358) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 107764957872164) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597575) (lf 3309867) (lf 1098971775352168490) (lf 1597575)) (node (lf 417827) (lf 1008908582051905594) (lf 81371108671508) (lf 417827)) (node (lf 15772377291) (lf 7084369465202851627036) (lf 15772377291) (lf 15772377291)) (node (lf 1908841) (lf 8265105220901695832128) (lf 1908841) (lf 1908841))) (node (node (lf 1400971) (lf 3539287) (lf 1004418178241675324) (lf 1400971)) (node (lf 3020251173) (lf 1135043458626453624) (lf 1098986069003108388) (lf 3020251173)) (node (lf 120410953375891) (lf 7084387486198430908456) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663492304) (lf 8855446081551400173658) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 990902975072010314) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 8855274904083629555728) (lf 1044949469739221048) (lf 31339772796967)) (node (lf 123709622509721) (lf 138550008840236) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238745) (lf 1004396185324437524) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164982626875818004) (lf 1135014318951071772) (lf 1098999263142862940) (lf 10478164982626875818004)) (node (lf 16980123837) (lf 819738700702728216) (lf 9003002015344788996178) (lf 16980123837)) (node (lf 106390194929471084095537184) (lf 1135039055815114798) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 122610042732580) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 1044940128856637490) (lf 13221568645)) (node (lf 100616656707719) (lf 1116999922857476160) (lf 8117513229723985657876) (lf 100616656707719)) (node (lf 61028331806795) (lf 117658213859356) (lf 61028331806795) (lf 61028331806795)) (node (lf 1080992019110461608) (lf 14362001492) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1417361) (lf 3375457) (lf 936856481008582724) (lf 1417361)) (node (lf 91277957943849737030778894) (lf 7084252365015470014480) (lf 1098993765584617508) (lf 91277957943849737030778894)) (node (lf 51133264076869) (lf 131952670539816) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 666607518017028104) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282175639) (lf 878307490117713936) (lf 1004421478118785104) (lf 12282175639)) (node (lf 66524279136281) (lf 8855364976076177129488) (lf 891816087560699964) (lf 66524279136281)) (node (lf 121510733439131) (lf 9150593961442522431532) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 936853735786283028) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 878307491996762156) (lf 765686706262540296) (lf 270363)) (node (lf 4362575929) (lf 10201235480) (lf 4362575929) (lf 4362575929)) (node (lf 876647) (lf 119858981978166) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 1004400584578973734) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 114355585286200) (lf 13355835527)) (node (lf 57728185999399) (lf 16912769148) (lf 846770192460890148) (lf 57728185999399)) (node (lf 8781650092566125265038) (lf 8855419025868775440412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 136355548954736) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 927820697673220230) (lf 3342697) (lf 1098986074036666436) (lf 927820697673220230)) (node (lf 7583670289) (lf 6862963493724590800912) (lf 8117369126630537445418) (lf 7583670289)) (node (lf 103367511432038939215151126) (lf 1116987273641312300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 1004410478170505224) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307280507029) (lf 107212584632344) (lf 990907379560972370) (lf 119307280507029)) (node (lf 103916399583387) (lf 7084252369413516525592) (lf 9002947964452679057476) (lf 103916399583387)) (node (lf 68725718605853) (lf 1080966172666970158) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 122605479493652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826971) (lf 1135014320024813612) (lf 936823494652919816) (lf 1826971)) (node (lf 1728707) (lf 8265123213309972791320) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 864793388674187322) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 945860936248999974) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 90119) (lf 3522847) (lf 882810541734133802) (lf 90119)) (node (lf 12953329821) (lf 107214598209590) (lf 972858889278357524) (lf 12953329821)) (node (lf 1035941177349128326) (lf 9297933718055750565916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274535) (lf 136352327729216) (lf 7047274535) (lf 7047274535))) (node (node (lf 6198790635083801870468) (lf 3342673) (lf 134155384815672) (lf 6198790635083801870468)) (node (lf 32438747504683) (lf 1135024766928781398) (lf 936852081955274788) (lf 32438747504683)) (node (lf 1080987069898670224) (lf 92364614254632) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695761) (lf 1117012562409111636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 3539321) (lf 122608834936902) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 7600878292670588829712) (lf 9002893911361545863218) (lf 8929061901273685835922)) (node (lf 53332287348761) (lf 864785692092792876) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528305946681) (lf 74774039224328) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 122610042896472) (lf 14698127515)) (node (lf 11658630518499585654812) (lf 9297933715856727310360) (lf 9002956974950468698186) (lf 11658630518499585654812)) (node (lf 794719) (lf 1117005965339246638) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 108858027065380) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3162419) (lf 882803389875388466) (lf 1335443)) (node (lf 10773096719422698307588) (lf 12886237248) (lf 7674728321559367811092) (lf 10773096719422698307588)) (node (lf 14027415749) (lf 7084387479601361141788) (lf 14027415749) (lf 14027415749)) (node (lf 108807751488355205487820840) (lf 9150593972437638709312) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624369291) (lf 3277145) (lf 1044957721713770556) (lf 13624369291)) (node (lf 59926403964965) (lf 684626311284719632) (lf 1098987168514752548) (lf 59926403964965)) (node (lf 1089990970752647314) (lf 7600923341861002149928) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896979) (lf 9298240000213807661152) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312403) (lf 756694357259911184) (lf 1044957722653294666) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 864770298930003984) (lf 990907372917112888) (lf 93696104730989123407757334)) (node (lf 123159866687640) (lf 9150512896649229615148) (lf 123159866687640) (lf 123159866687640)) (node (lf 1153058410315284696) (lf 81370236256276) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10478164998020239958036) (lf 864783498371137576) (lf 127558314983528) (lf 10478164998020239958036)) (node (lf 16980091053) (lf 9297978751853001097240) (lf 1044953868054364248) (lf 16980091053)) (node (lf 123709890961569) (lf 8855274924974350483510) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067521) (lf 127556167467044) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3277117) (lf 122607492759602) (lf 1105927)) (node (lf 1035920284480454790) (lf 13826023502) (lf 9002983966861419020308) (lf 1035920284480454790)) (node (lf 100949364644900102929465358) (lf 138548935098396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 16643981396) (lf 1925227) (lf 1925227))) (node (node (lf 1417373) (lf 3490145) (lf 1004418178778546244) (lf 1417373)) (node (lf 7583686701) (lf 9150287701274697891856) (lf 1098997064119549988) (lf 7583686701)) (node (lf 48933972254741) (lf 1116985074618368040) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 122604673597448) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 107212048072720) (lf 1044949475577888848) (lf 12282159239)) (node (lf 66524279021593) (lf 1134986279256752144) (lf 936852083834486844) (lf 66524279021593)) (node (lf 138003407855771) (lf 9298276000423524368428) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 945837291984273428) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 94568939421740) (lf 936823494652755976) (lf 778267)) (node (lf 106115624304800) (lf 131951596797976) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892581) (lf 963870381587464246) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1004406082137194534) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 122609640030264) (lf 7305658333200028598407)) (node (lf 7046766629) (lf 981897981551394894) (lf 972870983906312228) (lf 7046766629)) (node (lf 53331750412305) (lf 9150666010240467468316) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788193594314358828) (lf 1008919572671791182) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10035389081661512728584) (lf 3260781) (lf 909835982755938374) (lf 10035389081661512728584)) (node (lf 7583834129) (lf 8264916043329066860560) (lf 7969840210036866383914) (lf 7583834129)) (node (lf 119311441748119) (lf 100067101294636) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 909832137216704520) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 10939990040) (lf 1044950569250971730) (lf 119307280490633)) (node (lf 7010609527555859234970) (lf 756688303369289752) (lf 9002956971651933814852) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 927847081589604398) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 105014500835364) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564815) (lf 105564055535662) (lf 7748515291257270468616) (lf 1564815)) (node (lf 1459221259480481796) (lf 9298239960631389061144) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315726437) (lf 123157785346106) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 1004421475300212774) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 909820589593149482) (lf 1106053)) (node (lf 15100813465) (lf 1135014320695902262) (lf 765693307761541140) (lf 15100813465)) (node (lf 50033081278475) (lf 927827290380156956) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577798375) (lf 9150512907644345892928) (lf 16577798375) (lf 16577798375))) (node (node (lf 756688309946753158) (lf 3277139) (lf 891816086688284732) (lf 756688309946753158)) (node (lf 129205167038635) (lf 1135026965952036954) (lf 1098981670956531748) (lf 129205167038635)) (node (lf 63228026216531) (lf 7084369471799921393704) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584161873) (lf 1135030259721961556) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161436819) (lf 3391869) (lf 936859779543466058) (lf 14161436819)) (node (lf 16443220117) (lf 8264961079325340647440) (lf 103361341259832) (lf 16443220117)) (node (lf 66526426865689) (lf 8855301941074556616748) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950812216) (lf 1099000913752653832) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 927848736091652124) (lf 1044956072647655516) (lf 14698111115)) (node (lf 106115557187741) (lf 10200924184) (lf 9002956978249003581520) (lf 106115557187741)) (node (lf 1843423) (lf 131948912214062) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 122609103093796) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 936853737799548978) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 107215269298240) (lf 882786898073387028) (lf 10773348923200854310916)) (node (lf 1810635) (lf 7600923335263932383260) (lf 1810635) (lf 1810635)) (node (lf 136905372803303) (lf 9298276011418640646208) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187979) (lf 3440987) (lf 1098981670956818492) (lf 1187979)) (node (lf 7315365933) (lf 83572547584016) (lf 1098989367538040868) (lf 7315365933)) (node (lf 64327403610195) (lf 8265006128515753967656) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 122606687084582) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 107212047761424) (lf 1098989372571549770) (lf 10537312389)) (node (lf 1107989974220161174) (lf 113259361976336) (lf 118754504278072) (lf 1107989974220161174)) (node (lf 136354476007576) (lf 1080958476085788716) (lf 136354476007576) (lf 136354476007576)) (node (lf 8389615723) (lf 882786897200971796) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805813397) (lf 94568939110444) (lf 134153237332076) (lf 10805813397)) (node (lf 532543) (lf 7600923333064909127704) (lf 532543) (lf 532543)) (node (lf 9445746397716005191888) (lf 7600923349557583544374) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8657969249) (lf 7248535588) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 107764957872184) (lf 4764852231)) (node (lf 2751782949) (lf 14362894422) (lf 1098959680724369428) (lf 2751782949)) (node (lf 114912858267791) (lf 981870486714220572) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 136353804124246) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 3195235) (lf 990899676537126980) (lf 5301723147)) (node (lf 4362461201) (lf 92368640737296) (lf 134148204101668) (lf 4362461201)) (node (lf 64327672045589) (lf 819749693805674540) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 860280996443275272) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253401) (lf 1008913528579162128) (lf 114356457824336) (lf 1253401)) (node (lf 11511308769138242289688) (lf 8855446040869469945872) (lf 7969885260326791331908) (lf 11511308769138242289688)) (node (lf 9224371956933029609626) (lf 100061195714606) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889492573) (lf 990896931314827284) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1319067) (lf 1008900885470511148) (lf 1044909887320260616) (lf 1319067)) (node (lf 140750441922720) (lf 981868287690965016) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876131) (lf 1116992771199762486) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 891817740720455718) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 122610042732600) (lf 79790579942186610048679940)) (node (lf 3825541129) (lf 1135020368882270286) (lf 882803388063301668) (lf 3825541129)) (node (lf 1513262256791076880) (lf 6862963506918730334248) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7449927727) (lf 8855401038958056620110) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940553) (lf 3482023) (lf 1004417079401119814) (lf 14026940553)) (node (lf 1466419) (lf 819734300642885648) (lf 9002893906963499352106) (lf 1466419)) (node (lf 118211661586583) (lf 9150404810258172526636) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 936823495659749384) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490711134356) (lf 963859940656201752) (lf 122609640243282) (lf 972865490711134356)) (node (lf 9224227823600260169882) (lf 756688305919426584) (lf 9002983993249698086980) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1080969471201902638) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606779068) (lf 122606955348004) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2214830105) (lf 113262784528430) (lf 9002893888271801679880) (lf 2214830105)) (node (lf 1630279) (lf 7084306414808068325404) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1008908577555513402) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 1044926379995160614) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1044940128319766570) (lf 1597573)) (node (lf 8265006124671490523280) (lf 13087752250) (lf 882786895388934164) (lf 8265006124671490523280)) (node (lf 12175328519691862294538) (lf 1080949679992455196) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911015) (lf 1008911876090396736) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033385995) (lf 3359063) (lf 936852082962071612) (lf 5033385995)) (node (lf 1053936882281627786) (lf 1135030262339436640) (lf 945863679390810148) (lf 1053936882281627786)) (node (lf 102158438002440724053245970) (lf 8264961092519480180776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541480) (lf 9298140915524447191126) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 972888583004946506) (lf 10182728842672787832836)) (node (lf 16376021140) (lf 7084387473004291375120) (lf 1098986069003108408) (lf 16376021140)) (node (lf 103972048137830297584173080) (lf 11543412780) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 136905775554793) (lf 860278798225293332) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237069845) (lf 1008895937198424092) (lf 120953527591004) (lf 51129237069845)) (node (lf 139100906021037) (lf 1116976278525034520) (lf 1098992666073202768) (lf 139100906021037)) (node (lf 1843297) (lf 1080987063388209198) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 115455096930340) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 1004418177570586674) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1008911880586788928) (lf 7748542319452104507412) (lf 88858040197222780681601030)) (node (lf 1810629) (lf 8855301932278463594524) (lf 1810629) (lf 1810629)) (node (lf 132506789388457) (lf 123159127523406) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537279621) (lf 3244381) (lf 909834889686761540) (lf 10537279621)) (node (lf 3154468903) (lf 9297843639466133225488) (lf 1098992666072973348) (lf 3154468903)) (node (lf 51132995624981) (lf 113260972589096) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 120959097626716) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 945870277333106768) (lf 5838675991)) (node (lf 35737953558553) (lf 131951059927056) (lf 7969876248729490063420) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 9298122878036193493036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1004411578487455764) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832345237) (lf 837764099630121004) (lf 7231790284410349322248) (lf 14832345237)) (node (lf 1581247) (lf 8855301930079440338968) (lf 1581247) (lf 1581247)) (node (lf 9445746397715736690848) (lf 8855301946572114755638) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17249050849) (lf 134155384815652) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 122608834625592) (lf 10134560903)) (node (lf 3825541159) (lf 15033983072) (lf 972868784883023908) (lf 3825541159)) (node (lf 131405532684431) (lf 1134992876326518812) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 138553095848026) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3178857) (lf 1044957722250641476) (lf 9731956871)) (node (lf 3020234769) (lf 9150341744470226436112) (lf 1044926379994841126) (lf 3020234769)) (node (lf 48934106587207) (lf 927836086473179180) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549875) (lf 74773166489608) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846089) (lf 1116999919636250640) (lf 1099000918584492112) (lf 48932092846089)) (node (lf 67623924949035) (lf 9298239956233342550032) (lf 8117477227315245695044) (lf 67623924949035)) (node (lf 68725987057755) (lf 864793387331960878) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 1044916484390510612) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826977) (lf 1080971124496269356) (lf 7969741112153366380552) (lf 1826977)) (node (lf 680003) (lf 8265105198911463276568) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 8855446061760190873654) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1004413778718703654) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098951421956) (lf 3342667) (lf 127556167467064) (lf 9740061028098951421956)) (node (lf 128104447402121) (lf 131954482479188) (lf 114354578456612) (lf 128104447402121)) (node (lf 14027448465) (lf 8855211866882985787432) (lf 14027448465) (lf 14027448465)) (node (lf 16175194319) (lf 9298140911126400680014) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3309941) (lf 1004421477447696454) (lf 3422724115)) (node (lf 12550856883) (lf 79170474721296) (lf 9002956957358282653738) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 837764094328520748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 972852292678778888) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 990910678095855704) (lf 1269787)) (node (lf 68723839311931) (lf 774702701878804504) (lf 9002947965552190685254) (lf 68723839311931)) (node (lf 14832853149) (lf 688174) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 6375800868) (lf 1056863) (lf 1056863))) (node (node (lf 2214797329) (lf 123158389325870) (lf 9002956938666584981512) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 6862963500321660567580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564517) (lf 9298167921729048674362) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 122606687453222) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 105014769418282) (lf 155653)) (node (lf 6510092321) (lf 878307492667850806) (lf 81367618846740) (lf 6510092321)) (node (lf 127008023044231) (lf 8264916049926136627228) (lf 127008023044231) (lf 127008023044231)) (node (lf 134155989721284) (lf 119859653066816) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 92918464454789) (lf 3244369) (lf 14966161464) (lf 92918464454789)) (node (lf 127554691580040) (lf 1080981571400237142) (lf 882808885621522468) (lf 127554691580040)) (node (lf 15101206673) (lf 864783491727212584) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946281) (lf 1135024762163740756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3424633) (lf 1044957722384859206) (lf 10403094675)) (node (lf 16308920467) (lf 6863008529720864587792) (lf 972875381952938034) (lf 16308920467)) (node (lf 66526426882133) (lf 9297996777246626889772) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926621122617) (lf 1044909887320743944) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537361555) (lf 878296495806578716) (lf 1044957723592818776) (lf 10537361555)) (node (lf 68723839311917) (lf 774702704428941336) (lf 1098987168515063878) (lf 68723839311917)) (node (lf 16980353181) (lf 16912449582) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 107758515421220) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3359023) (lf 105015306289202) (lf 1204363)) (node (lf 1368227) (lf 1008913531397734458) (lf 1098959680723943444) (lf 1368227)) (node (lf 14698504331) (lf 819740899725983772) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642341) (lf 8265123235300205346880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1663115) (lf 3178841) (lf 972882535489667132) (lf 1663115)) (node (lf 4094009387) (lf 5756068777307456864272) (lf 972886377069330468) (lf 4094009387)) (node (lf 1089990970954113218) (lf 837761895305265192) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 9150593986731289870426) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046451145187332) (lf 3539327) (lf 1004423676739420234) (lf 10182981046451145187332)) (node (lf 65424767508531) (lf 9150422809263519252496) (lf 114356457701432) (lf 65424767508531)) (node (lf 136903762043033) (lf 927836086876094508) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956185305) (lf 860285395295158292) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85837127663781805736280084) (lf 774711505823563816) (lf 1099000919389798492) (lf 85837127663781805736280084)) (node (lf 139101174472877) (lf 8043600154838469885976) (lf 1098993765584830546) (lf 139101174472877)) (node (lf 106390194929471084095471648) (lf 1135043453861691438) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 120959097602084) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1220741) (lf 3391803) (lf 1044932977064927282) (lf 1220741)) (node (lf 127005875314855) (lf 1135012670153392192) (lf 9002956945263654748180) (lf 127005875314855)) (node (lf 61028331806791) (lf 119857237147676) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117020816129425576) (lf 14630469716) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11611119749) (lf 3408225) (lf 1004417079266902084) (lf 11611119749)) (node (lf 3154485289) (lf 85771570872336) (lf 990910671452045348) (lf 3154485289)) (node (lf 64327672078421) (lf 136350717116456) (lf 64327672078421) (lf 64327672078421)) (node (lf 9224480056519836713138) (lf 1004384089891045384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429659287) (lf 10939924496) (lf 990906280049344592) (lf 14429659287)) (node (lf 35737953443865) (lf 9150512881256066826256) (lf 7969903270327254335548) (lf 35737953443865)) (node (lf 138003542139083) (lf 9298167914032467279916) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 936830092729516052) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 11544059948) (lf 74770549080072) (lf 270359)) (node (lf 4362543137) (lf 117657945423896) (lf 4362543137) (lf 4362543137)) (node (lf 942183) (lf 131953610063926) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 105014500982822) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 122609505796152) (lf 11208417415)) (node (lf 57727112241161) (lf 16913031292) (lf 882798990016725028) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 9298140883638609985564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144620) (lf 138554572243056) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187857) (lf 3178861) (lf 1098986069003329604) (lf 1187857)) (node (lf 4362412049) (lf 7084324422609508073488) (lf 846770192461004842) (lf 4362412049)) (node (lf 103367511432038939215052822) (lf 1135001672419229740) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982863588) (lf 891817738707189768) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 119307280507017) (lf 878301993096364056) (lf 990907373118521426) (lf 119307280507017)) (node (lf 138001394393259) (lf 702645110390882328) (lf 7969939303522319876164) (lf 138001394393259)) (node (lf 68725987057749) (lf 1116994970222805038) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245757) (lf 1098983322371915796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237135) (lf 107214597963822) (lf 972852292208754696) (lf 1237135)) (node (lf 1613893) (lf 8855446045267516456984) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 8265006138411358617658) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 1004418176765280294) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 882798991828877354) (lf 155655)) (node (lf 15100813469) (lf 963877534855512118) (lf 990873288056274964) (lf 15100813469)) (node (lf 1035945575395639430) (lf 819740897712652316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 138551351017536) (lf 7449927719) (lf 7449927719))) (node (node (lf 684626317392527492) (lf 3162451) (lf 882810542942093372) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 1008926176385433690) (lf 972880879511109668) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1008898681950552104) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 1135026961187029076) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161207443) (lf 3187075) (lf 1098987168514957382) (lf 14161207443)) (node (lf 12685041813) (lf 819734302656217104) (lf 9002956961756329164850) (lf 12685041813)) (node (lf 66526426882073) (lf 7896071249239915102252) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621024345) (lf 122604674187272) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12550627475) (lf 864780749122306076) (lf 1098997064119550015) (lf 12550627475)) (node (lf 11658900736126696767532) (lf 819738698689396760) (lf 9002983996548232970314) (lf 11658900736126696767532)) (node (lf 778331) (lf 1135020364117164078) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 122608834625572) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3195187) (lf 891810589130145842) (lf 1597587)) (node (lf 10773348923201055662114) (lf 13087801408) (lf 7748515297854340235284) (lf 10773348923201055662114)) (node (lf 1712331) (lf 8264979100320919928860) (lf 1712331) (lf 1712331)) (node (lf 13282160193960349040680) (lf 9298167925027583557696) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624500363) (lf 3293529) (lf 103361341546556) (lf 13624500363)) (node (lf 59927477723179) (lf 6715299469142098378768) (lf 972888576092618788) (lf 59927477723179)) (node (lf 8929206034056095482002) (lf 864783493069537320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 9298276037806919712880) (lf 8255332435) (lf 8255332435))) (node (node (lf 86321931657349) (lf 774708755769425936) (lf 111063493083210) (lf 86321931657349)) (node (lf 93696104730988573316399126) (lf 8265006115321614434320) (lf 1098993765584617528) (lf 93696104730988573316399126)) (node (lf 1117015867454570648) (lf 963864884029325356) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1153058410315186392) (lf 122605479067668) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537361557) (lf 11274616867) (lf 1099005865245966440) (lf 10537361557)) (node (lf 16980091037) (lf 7896044216647034552344) (lf 1098997064119713880) (lf 16980091037)) (node (lf 141302345474257) (lf 9150422830154240180278) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034801) (lf 127550328922148) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 1099000916571226162) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 1335380) (lf 990873289130475540) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 7896134290838605381660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 119861129461846) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907479498884) (lf 3514795) (lf 972885278027612228) (lf 774704907479498884)) (node (lf 4362461225) (lf 6346436645261274316816) (lf 120953527566372) (lf 4362461225)) (node (lf 64327403610133) (lf 8265105207707556298792) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187077582389332) (lf 860278797419986952) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 963877532305375248) (lf 1044949469739343952) (lf 14429642887)) (node (lf 11511056563710617518104) (lf 8043744265628499492880) (lf 9002956967253887303740) (lf 11511056563710617518104)) (node (lf 9224371956933029675210) (lf 837769590141796398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 1004418175557320724) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 107213927120940) (lf 945830694041714696) (lf 188431)) (node (lf 140750441922748) (lf 136349643374616) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 981884780365381686) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 882810541465698342) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3260743) (lf 118753161895992) (lf 1122313)) (node (lf 31338833158153) (lf 1008919577168183374) (lf 990885382684229668) (lf 31338833158153)) (node (lf 62127843434513) (lf 9298239962830412316700) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1135020364117213262) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 3309933) (lf 1004413780866187334) (lf 9731956873)) (node (lf 11216124835161132335144) (lf 8855211853688846254096) (lf 846770195682263082) (lf 11216124835161132335144)) (node (lf 135804250415303) (lf 819749695819005996) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 909801897895477256) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307817394313) (lf 13087473688) (lf 1044957723190165586) (lf 119307817394313)) (node (lf 9224227824150620029098) (lf 6715371531134182948888) (lf 8117540277710028996676) (lf 9224227824150620029098)) (node (lf 12839492374438441861204) (lf 105558753935406) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606975708) (lf 91265840758820) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826959) (lf 107215269134382) (lf 7969876220142187741192) (lf 1826959)) (node (lf 11953940565910645915652) (lf 6346436651858344083484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 131953878499386) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 990896932522786854) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 945860936517435434) (lf 1138821)) (node (lf 12953329809) (lf 864793393975787578) (lf 9002776801278559600660) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 85767544487964) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257863) (lf 9298086860234290741312) (lf 15638257863) (lf 15638257863))) (node (node (lf 756688309946753156) (lf 3342675) (lf 1004411581171810364) (lf 756688309946753156)) (node (lf 129205167022219) (lf 1080987068958376032) (lf 891820483057057828) (lf 129205167022219)) (node (lf 50033618214931) (lf 100066832859176) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192074449) (lf 1135039055815114836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 1004417079669555274) (lf 7748434236364146507923)) (node (lf 12617924756) (lf 8855256889685120040976) (lf 945863679390810168) (lf 12617924756)) (node (lf 66526963769369) (lf 9150449846254446313516) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643491687329514818043960) (lf 105013292859412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698373275) (lf 107212853379100) (lf 1044956066809110620) (lf 14698373275)) (node (lf 12685107373) (lf 927825091356901400) (lf 8560262142076933308496) (lf 12685107373)) (node (lf 1827035) (lf 138546787287086) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 114362027737124) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 936846585403932722) (lf 2483101701)) (node (lf 1368103) (lf 963877535526600768) (lf 9002893894868871446548) (lf 1368103)) (node (lf 14832771269) (lf 864776895999770652) (lf 14832771269) (lf 14832771269)) (node (lf 132506789404841) (lf 13825114190) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11611119755) (lf 3490139) (lf 1099000917242314812) (lf 11611119755)) (node (lf 59927477723173) (lf 8264825971336519286800) (lf 972891874627551268) (lf 59927477723173)) (node (lf 48933972369429) (lf 8855301938875533361192) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 105014501302310) (lf 16846332147) (lf 16846332147))) (node (node (lf 702645114753925252) (lf 819744752043212816) (lf 1098989367538212938) (lf 702645114753925252)) (node (lf 1107989974220062870) (lf 9664364560) (lf 1098997064119550008) (lf 1107989974220062870)) (node (lf 1794139) (lf 1116987273641623596) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1004410478975811604) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684894365) (lf 107213926809644) (lf 134148204101727) (lf 12684894365)) (node (lf 516155) (lf 7896071238244798824472) (lf 516155) (lf 516155)) (node (lf 8302034753247350751392) (lf 864791189650931766) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 8657838145) (lf 14966161444) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 107758515421240) (lf 4764917767)) (node (lf 31338833174565) (lf 14631067738) (lf 91263223513124) (lf 31338833174565)) (node (lf 131405666967695) (lf 1008892084881096732) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 123159932829786) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3228003) (lf 1004423676336767044) (lf 5301723143)) (node (lf 7583834159) (lf 756683907872915472) (lf 6936741474914936373286) (lf 7583834159)) (node (lf 64327135043605) (lf 837764092583591980) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 801715506838388744) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31337759285257) (lf 1080953530431176720) (lf 1098992666072973375) (lf 31337759285257)) (node (lf 1531963) (lf 9150593946049359642640) (lf 8117459212916736180292) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1008906378532012078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 990873288258060308) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319063) (lf 1008900880973979692) (lf 74774038741000) (lf 1319063)) (node (lf 565315) (lf 1008889885857841176) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1135007169977679926) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 1004411579695415334) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 3244363) (lf 120959097602104) (lf 9740061023700435124228)) (node (lf 7046897705) (lf 117660831105108) (lf 972875381952888868) (lf 7046897705)) (node (lf 1513271052884099088) (lf 7084324435803647606824) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7449731119) (lf 9298122896727891165262) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 3178869) (lf 945864779774967878) (lf 14027071633)) (node (lf 11289920815357227327522) (lf 837748699420803088) (lf 7969930282029413957674) (lf 11289920815357227327522)) (node (lf 135804116164759) (lf 9297978762848117375020) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 945860934235734024) (lf 16712130743) (lf 16712130743))) (node (node (lf 972861642219094152) (lf 963877532842246168) (lf 1098993765584617535) (lf 972861642219094152)) (node (lf 1548349) (lf 8264898033328603856920) (lf 990899677409542212) (lf 1548349)) (node (lf 139103322218715) (lf 1116998268757737518) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054572732) (lf 105015306240036) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214830097) (lf 13086916654) (lf 7969930263337716285448) (lf 2214830097)) (node (lf 56630687948871) (lf 9297915703657241051164) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 8043744288718243676218) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 1044957720237375526) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1044928579018416170) (lf 1138823)) (node (lf 303139) (lf 927848738104918074) (lf 945837291111645204) (lf 303139)) (node (lf 99740291233317385788735498) (lf 1116978477548290076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 1080969471202066496) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3408215) (lf 1004417078730031164) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 1135030264486920288) (lf 972885277557686308) (lf 8633913990596238000266)) (node (lf 102158438020455122562727954) (lf 8855256902879259574312) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507124957392) (lf 8855446079352376918102) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 972888576562495562) (lf 83418980732527781374738436)) (node (lf 134153036513428) (lf 102264245534736) (lf 972886377069330488) (lf 134153036513428)) (node (lf 12691900403601495457816) (lf 123156845821996) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 136905775456473) (lf 747678908379611156) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129505521685) (lf 1008913529384468508) (lf 122610311331932) (lf 51129505521685)) (node (lf 139100906021021) (lf 1134990677302951960) (lf 972892975481421906) (lf 139100906021021)) (node (lf 53332555800657) (lf 1117015860944044078) (lf 53332555800657) (lf 53332555800657)) (node (lf 1958111) (lf 122609640030244) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 972882534818578482) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 1008913531800387648) (lf 9002920916466635718676) (lf 88859811120685952419553314)) (node (lf 120960239354052) (lf 9150449837458353291292) (lf 120960239354052) (lf 120960239354052)) (node (lf 136904835899561) (lf 131955220676686) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11611021445) (lf 3277149) (lf 909834883244310596) (lf 11611021445)) (node (lf 3154468879) (lf 6198808649475800924176) (lf 972892974139195428) (lf 3154468879)) (node (lf 64327135158341) (lf 11274977320) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 127558314950719) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 837748700024881168) (lf 1004418179583852624) (lf 5838921751)) (node (lf 66524816023607) (lf 136349106503696) (lf 8117450201319434911804) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 8265123224305089069100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 909832138022010900) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730837) (lf 878304193461829676) (lf 666607518889443336) (lf 121508719730837)) (node (lf 1564859) (lf 9150449835259330035736) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 9150449851752004452406) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 860280998456541222) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 111057050353720) (lf 11208302727)) (node (lf 2751782921) (lf 16107462768) (lf 1044926379994693668) (lf 2751782921)) (node (lf 8781650092566125297862) (lf 8043744272225569259548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126030764498567338) (lf 131956428636256) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892722831) (lf 3211625) (lf 107764958199876) (lf 13892722831)) (node (lf 7583670313) (lf 9297915697060171284496) (lf 846767996659007526) (lf 7583670313)) (node (lf 65426781003847) (lf 94563637510188) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028069) (lf 122604673761288) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054252200188107210772) (lf 1135014318145765392) (lf 972892981051457618) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 9298275985030361579536) (lf 9002920942854914785348) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 12482723886) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 1044957719029415956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269911) (lf 1116987276527599660) (lf 8560036922513145774088) (lf 1269911)) (node (lf 1614019) (lf 8855401009271242670104) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 9150666024534118629430) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 936853736994242598) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432583) (lf 3359055) (lf 127550328922168) (lf 84122371432583)) (node (lf 11342758024) (lf 136352529055828) (lf 118753161838628) (lf 11342758024)) (node (lf 132506252353743) (lf 9150359772062875484200) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 9150593980134220103758) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3342709) (lf 990900776048754758) (lf 5570207763)) (node (lf 12282388627) (lf 1008885487811018768) (lf 8117540263416377835562) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 7896044227642150830124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 1004421473286946824) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378259) (lf 1116982327987077144) (lf 990910671653404760) (lf 1946378259)) (node (lf 33539064438813) (lf 6715389545532692463640) (lf 7969939304621831503942) (lf 33539064438813)) (node (lf 139103053766813) (lf 14362001454) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 14965735460) (lf 1007735) (lf 1007735))) (node (node (lf 4362346521) (lf 131954482479150) (lf 8560262102494514708488) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 7084324429206577840156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 9150666026733141884986) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 1098983323579875366) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3440927) (lf 860290894329774122) (lf 286725)) (node (lf 10805813401) (lf 13087719478) (lf 882786895388770324) (lf 10805813401)) (node (lf 1035945575865442498) (lf 8855211860285916020764) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 123158187999296) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325701) (lf 3260753) (lf 134153237332024) (lf 92919001325701)) (node (lf 15570641032) (lf 1117010366271782998) (lf 891816085010481188) (lf 15570641032)) (node (lf 16174948497) (lf 11274666024) (lf 16174948497) (lf 16174948497)) (node (lf 7584211053) (lf 1008926169741606996) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013707411) (lf 3449251) (lf 108864469827654) (lf 12013707411)) (node (lf 102816619585683) (lf 7084369458605781860368) (lf 7969876243231931924530) (lf 102816619585683)) (node (lf 48934106603545) (lf 105564659515436) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528306077785) (lf 1044957718224109576) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 89620667023388) (lf 118760074477656) (lf 10537361547)) (node (lf 68723839311901) (lf 8264916047727113371672) (lf 9002947967751213940810) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 1008919572671741998) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 122608700391460) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1004406082942500914) (lf 1335435)) (node (lf 1400995) (lf 1080971125435793466) (lf 9002857866071852417044) (lf 1400995)) (node (lf 129207314800843) (lf 8855256896282189807644) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 9298140903429819285568) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3211609) (lf 1004421476776607804) (lf 11476787339)) (node (lf 7315234859) (lf 6198790635077291409424) (lf 990900775847247908) (lf 7315234859)) (node (lf 981902380672499858) (lf 9297996775047603634216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679251) (lf 9298167939321234718810) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 878285499884830736) (lf 1044946177043005514) (lf 86321931657363)) (node (lf 30239992635415) (lf 105562780467216) (lf 1098992666072973368) (lf 30239992635415)) (node (lf 136904298930329) (lf 8265069181109560524844) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445854497302812360920) (lf 1004400583371014164) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478164998020239958042) (lf 774711499381112872) (lf 127556167499880) (lf 10478164998020239958042)) (node (lf 139101174472861) (lf 8855256894083166552088) (lf 990910672525819992) (lf 139101174472861)) (node (lf 106390194929471083827036192) (lf 7084387493895012302902) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067569) (lf 120952655151140) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1613957) (lf 3506491) (lf 1044957721042681906) (lf 1613957)) (node (lf 819747502366670982) (lf 1135014321366990912) (lf 8117540251321749930004) (lf 819747502366670982)) (node (lf 61028197556295) (lf 123155772080156) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664621465768) (lf 15033172052) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1286277) (lf 3440993) (lf 945863686705791044) (lf 1286277)) (node (lf 4362461229) (lf 8264843985735028801552) (lf 1044953867785797668) (lf 4362461229)) (node (lf 51133264076821) (lf 927833887852838952) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 105012487553032) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 13087408144) (lf 990906273606893648) (lf 12282159251)) (node (lf 66524816023593) (lf 981863889644453904) (lf 909830486070214716) (lf 66524816023593)) (node (lf 138003407855819) (lf 9150666019036560490540) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 1004417076045676564) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 11543273516) (lf 846751500763168776) (lf 778273)) (node (lf 8657575993) (lf 119856968712216) (lf 8657575993) (lf 8657575993)) (node (lf 942187) (lf 136351656640566) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 122606687027238) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 115461539381304) (lf 13355901063)) (node (lf 3825541157) (lf 113262784577614) (lf 909820588183601188) (lf 3825541157)) (node (lf 1712209) (lf 8855446047466539712540) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314407980) (lf 963883575726997582) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 2214731785) (lf 3195245) (lf 1099000917779185732) (lf 2214731785)) (node (lf 7583834153) (lf 94567664025616) (lf 972870983906426922) (lf 7583834153)) (node (lf 119311441748167) (lf 6863008545114027376684) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 891787499385962504) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 878304192119652376) (lf 1004423677276291154) (lf 88520954912905)) (node (lf 138001394393243) (lf 8855139800492854706200) (lf 8117513256112264724548) (lf 138001394393243)) (node (lf 53332555767837) (lf 1135009369000722478) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 1098959680724262932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564823) (lf 102265520603182) (lf 1044909887320424456) (lf 1564823)) (node (lf 1459221260487139394) (lf 9150593950447406153752) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8929278100447367282850) (lf 9298023806540972556346) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 972882534013272102) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 891806191083634730) (lf 155659)) (node (lf 10805780625) (lf 981891933365026870) (lf 81371108507668) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 864776894657445916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 7896134310629814681664) (lf 6912794663) (lf 6912794663))) (node (node (lf 756683911430455428) (lf 3195219) (lf 882808887433527356) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 1080983770423492698) (lf 1044938474622779428) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 1080956277062221864) (lf 50033618231379) (lf 50033618231379)) (node (lf 8657969261) (lf 1080987063388209236) (lf 8657969261) (lf 8657969261))) (node (node (lf 12013756563) (lf 3219847) (lf 1099000917913403462) (lf 12013756563)) (node (lf 16443220147) (lf 7896026197850478526480) (lf 9003001997752602951730) (lf 16443220147)) (node (lf 66526963769429) (lf 8043645201829859950636) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 1098983321566609416) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 878307490923020316) (lf 1098997069152944216) (lf 14698111123)) (node (lf 11658900736126696652828) (lf 837753097467314200) (lf 9003002010946742485066) (lf 11658900736126696652828)) (node (lf 778327) (lf 119852807913518) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 111063492804644) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 1004411580500721714) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 7969876226739257507860) (lf 88255274378863047984037892)) (node (lf 14832722117) (lf 8855274910680699322396) (lf 14832722117) (lf 14832722117)) (node (lf 13282196222757368004648) (lf 9150666030031676768320) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10537279627) (lf 3359067) (lf 122608163848252) (lf 10537279627)) (node (lf 4094009381) (lf 6862873421732043227152) (lf 990902974870536228) (lf 4094009381)) (node (lf 51133264076883) (lf 7896071247040891846696) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255332403) (lf 14965792804) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537345173) (lf 878296495001272336) (lf 111057922941002) (lf 10537345173)) (node (lf 855784546461073558) (lf 8855301925681393827856) (lf 990910671452045368) (lf 855784546461073558)) (node (lf 136354006220952) (lf 981879282807242796) (lf 136354006220952) (lf 136354006220952)) (node (lf 2056315) (lf 860290892853379092) (lf 2056315) (lf 2056315))) (node (node (lf 12684861595) (lf 11275624488) (lf 1099005860212703327) (lf 12684861595)) (node (lf 9298023808194401632412) (lf 8855274908481676066840) (lf 1098999263142969436) (lf 9298023808194401632412)) (node (lf 123709890896033) (lf 9297996782744185028662) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658034785) (lf 127558314950692) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 105015977410616) (lf 4764803079)) (node (lf 1035927981061849222) (lf 1597524) (lf 9003001981259928535060) (lf 1035927981061849222)) (node (lf 114912858300615) (lf 8265069172313467502620) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742763) (lf 123159664394326) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3539297) (lf 1004421477313478724) (lf 3154255887)) (node (lf 3154452497) (lf 756683905322778640) (lf 1098999263142838308) (lf 3154452497)) (node (lf 64327672045637) (lf 8855419032465845207080) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681444) (lf 747672311309844488) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429905047) (lf 981891930814890000) (lf 1044957723055947856) (lf 14429905047)) (node (lf 11511308769138242404392) (lf 9150566924451595370512) (lf 9003002003250161090620) (lf 11511308769138242404392)) (node (lf 8191345281055680184474) (lf 864791188308672558) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 972882532805312532) (lf 2072701) (lf 2072701))) (node (node (lf 778263) (lf 981891932693938220) (lf 972852292208590856) (lf 778263)) (node (lf 1153027620231151776) (lf 7896134288639582126104) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 1008906378532257846) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 882796792805621798) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541129293831) (lf 3293511) (lf 118760074313784) (lf 22541129293831)) (node (lf 57728185999397) (lf 1008919579315667022) (lf 93465736462372) (lf 57728185999397)) (node (lf 62128917192721) (lf 774711497971826728) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 8043744299713359953998) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 3342701) (lf 936857586962661446) (lf 14026940559)) (node (lf 11216124825265393434640) (lf 9150359758868735950864) (lf 7969876238833885413418) (lf 11216124825265393434640)) (node (lf 119311441649815) (lf 8264961094718503436332) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 1004413776705437704) (lf 16712130803) (lf 16712130803))) (node (node (lf 720660063086346376) (lf 927848735823216664) (lf 115461539594322) (lf 720660063086346376)) (node (lf 9224227824150620029082) (lf 7084306412609045069848) (lf 8560262135479863541828) (lf 9224227824150620029082)) (node (lf 12839366271999406669852) (lf 981890277923356718) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975676) (lf 122606686879780) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627507527822) (lf 1335342) (lf 8117450172732132589576) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 756690502392545308) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 8265069188806141919290) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 1004423674323501094) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 972882534281707562) (lf 1204357)) (node (lf 15100813457) (lf 878307492936286266) (lf 7748434233061047418900) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 981870486713909276) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257831) (lf 963875879145603136) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3375445) (lf 909830485197799484) (lf 1138699)) (node (lf 837764100167843978) (lf 1117015863829921888) (lf 909834881834975268) (lf 837764100167843978)) (node (lf 102158438020456222141603906) (lf 819747496795750440) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419314385) (lf 8265123247394833252438) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 3506557) (lf 945866978798223434) (lf 1220629)) (node (lf 16376103090) (lf 9150404794865009737744) (lf 972885277557686328) (lf 16376103090)) (node (lf 12691900407449987498068) (lf 9298023798844391161900) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955258445145505848) (lf 81370236092436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618171440365453450) (lf 963877533110681628) (lf 1044957723861254236) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 1008889885857529880) (lf 972891875969794128) (lf 12685107357)) (node (lf 1827031) (lf 1008923970718318638) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 114355585286180) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 1004417078058942514) (lf 4630585349)) (node (lf 56628540153895) (lf 981890282822516800) (lf 7748524305053594992660) (lf 56628540153895)) (node (lf 1712325) (lf 8043645193033766928412) (lf 1712325) (lf 1712325)) (node (lf 136904835915945) (lf 117661569302606) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1286283) (lf 3539291) (lf 891820484734795844) (lf 1286283)) (node (lf 12684992683) (lf 8855121781696298680336) (lf 1044949469739221028) (lf 12684992683)) (node (lf 51132995625029) (lf 9150449844055423057960) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 107764958093380) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 878301992559493136) (lf 1099000918181838922) (lf 1237015)) (node (lf 9076653868811560468630) (lf 119856431841296) (lf 1098999263142838328) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1135001672419541036) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 891817739512496148) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 819749701120606252) (lf 134155384815724) (lf 121508719763613)) (node (lf 516151) (lf 8043645190834743672856) (lf 516151) (lf 516151)) (node (lf 9445746397716005191840) (lf 8043645207327418089526) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050873) (lf 134153237332004) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 122608700391480) (lf 4765048839)) (node (lf 22542605918217) (lf 14631329882) (lf 846767993437601828) (lf 22542605918217)) (node (lf 131405532717255) (lf 1080949679992766492) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 131956025983066) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3309923) (lf 1044942878508122180) (lf 5301985295)) (node (lf 7583686673) (lf 8264898028930557345808) (lf 8117333095634495160358) (lf 7583686673)) (node (lf 102762974726248130400632852) (lf 864785690750468140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028083) (lf 1004400582565707784) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48929945329673) (lf 1080971122617221136) (lf 1098992671106433104) (lf 48929945329673)) (node (lf 33539064487979) (lf 9298167898639304491024) (lf 9002902928456405270596) (lf 33539064487979)) (node (lf 1810525) (lf 1080963973643681838) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 1004423673115541524) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319055) (lf 1008913530458210348) (lf 1098953083654012936) (lf 1319055)) (node (lf 581699) (lf 1116976278525345816) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 8043744286519220420662) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 909832139229970470) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098481635332) (lf 3260747) (lf 120952655151160) (lf 9740061028098481635332)) (node (lf 7046766601) (lf 119859854393428) (lf 103358120001572) (lf 7046766601)) (node (lf 15101206735) (lf 94569274638376) (lf 15101206735) (lf 15101206735)) (node (lf 16175194347) (lf 8265123242996786741326) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233928) (lf 3228021) (lf 1004418178912763974) (lf 936836693155233928)) (node (lf 11289920813158002606098) (lf 864770297587679248) (lf 936842188229836842) (lf 11289920813158002606098)) (node (lf 9076798002144061571270) (lf 7084387488397454164012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 945830694914506760) (lf 16577880279) (lf 16577880279))) (node (node (lf 972865490711134344) (lf 981891931351760920) (lf 1098993770618060882) (lf 972865490711134344)) (node (lf 35738222026797) (lf 9150341748868272947224) (lf 9003002007648207601732) (lf 35738222026797)) (node (lf 123709890977949) (lf 1135012667535654958) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204125884) (lf 122607492284452) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 4362346525) (lf 117660831105070) (lf 8560226073697495678984) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 774704900902060060) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315693605) (lf 8265105217603160948794) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 105014501408806) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 105014769844266) (lf 1204359)) (node (lf 319523) (lf 963877535123947578) (lf 972858889278521364) (lf 319523)) (node (lf 14698537163) (lf 1134992876326207516) (lf 14698537163) (lf 14698537163)) (node (lf 16577781927) (lf 1135012667535818816) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171595) (lf 3424599) (lf 945860937725395004) (lf 1171595)) (node (lf 1053944578863022218) (lf 1117024662070427760) (lf 990899676335603748) (lf 1053944578863022218)) (node (lf 102158438020456222074355730) (lf 9150404808059149271080) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541456) (lf 9150593984532266614870) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182981046451145187346) (lf 3408255) (lf 1004421477716131914) (lf 10182981046451145187346)) (node (lf 16376103060) (lf 7600896307069098344464) (lf 972888576092618808) (lf 16376103060)) (node (lf 12691900407449987498008) (lf 131952938975276) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956283625) (lf 1004393986301149204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569877) (lf 1080953531236483100) (lf 1098999263142838335) (lf 51131384569877)) (node (lf 12953559213) (lf 7084369463003828371480) (lf 9002984000946279481426) (lf 12953559213)) (node (lf 106390194929471084095537232) (lf 1135030259721961518) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1958079) (lf 118760074313764) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122437) (lf 3277113) (lf 990896933328093234) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 1080969474624847936) (lf 7748569341049868779540) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 113260167282716) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 136353267253326) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187973) (lf 3293533) (lf 1004413780731969604) (lf 1187973)) (node (lf 3154436111) (lf 6346382602065745772560) (lf 990907372917112868) (lf 3154436111)) (node (lf 46734814781461) (lf 117659019165736) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 127556167467103) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268893331) (lf 878304191582781456) (lf 972891881539829840) (lf 10268893331)) (node (lf 31339772715033) (lf 138548129792016) (lf 9002893916859104002108) (lf 31339772715033)) (node (lf 121510733439179) (lf 9298140892434703007788) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 909808494965243924) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832607389) (lf 864785697394393132) (lf 9002677715489687502856) (lf 14832607389)) (node (lf 1564855) (lf 9298023787849274884120) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 9298023804341949300790) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 1004396186532397094) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 122609103093816) (lf 13355786375)) (node (lf 7046766631) (lf 16107724912) (lf 91266713174052) (lf 7046766631)) (node (lf 8191291231262545068174) (lf 8265105201110486532124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 136354475212896) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706443) (lf 3228009) (lf 107759388057668) (lf 13892706443)) (node (lf 4362444817) (lf 774698303832293392) (lf 7969876236634862157862) (lf 4362444817)) (node (lf 47834326425623) (lf 1008900880973807660) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582645) (lf 882810539452432392) (lf 16980582645) (lf 16980582645))) (node (node (lf 84628054252200188107210760) (lf 878287699444989976) (lf 972892974609006674) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 6346382606463792283672) (lf 7969930296323065118788) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 927843783054671918) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 105013293449236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269903) (lf 1116999921515298860) (lf 7969759126551875895304) (lf 1269903)) (node (lf 1630403) (lf 9150548914451132366872) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 9298239977124063477814) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 936839988334166054) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92918464454791) (lf 3457359) (lf 127558314950712) (lf 92918464454791)) (node (lf 15570641062) (lf 981902379597906006) (lf 120952453529636) (lf 15570641062)) (node (lf 123709085573265) (lf 9297933724652820332584) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911055) (lf 9298167932724164952142) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422740499) (lf 3252619) (lf 1004423676470984774) (lf 3422740499)) (node (lf 16308953267) (lf 1080943082922688528) (lf 972870985248866346) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 8264979109117012951084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 990866691188293640) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 1116999920173121560) (lf 1004423677678944344) (lf 3959660571)) (node (lf 68723570860077) (lf 6862963498122637312024) (lf 9002956972751445442630) (lf 68723570860077)) (node (lf 16980386013) (lf 15033172014) (lf 16980386013) (lf 16980386013)) (node (lf 1007711) (lf 105015977410596) (lf 1007711) (lf 1007711))) (node (node (lf 6509830169) (lf 136352529055790) (lf 972852293551194120) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 94568469331996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 113262583201856) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 1098969576328912934) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5216112861704910f3e1dd821107460f3a1b8c3bd06e1520e1dd820b079552062f7862e8a3b136c28e43e987aa0fa2a3fc50d0a16397a1e9c7c907a551f62f783eca8f7360c70582d3167951e63c787850e5951de3d3875ea8eb051427d487987b2194443c828ea8e7074c0ee8170851f088404e828e87df17d41f748639182218aa38c1d303ba05daa37d3ff02411fbe46087eea8db0d2c36851f990ca1fc642687f0a3df47e490084bd23dd4f1e31093c6a8d7143c2d154698f9208641e843a7874e519e3de83d0a8cb1eac1e45463842a0f42a30c3d50bea0faa46ec5f3006a23729f0c5f327c1517e39e87b70f4151761ef85990b2e103a2ddc7c90b75516e04e828c90572434415545985a20b9c57b45bb8b2608642dd417982f217ec2fb937882f34a842f992a282eb05d40ea8178a8af044c2564329876e0ca2a2ac7d310b9514e01b83eaa8a3165c9e5802f030a07ba412c91d1049513e2c585a50346513646287fd922a1ff2a25c14502ed512628a93ee8e7b1cfc39e85e68497089412553c7844a4f1aa23c3bb0f860f4aa22c3bb07a5510e3a0857d0ee5510642a88cb919a232aa1fc045020600baa1ec143042205daa1dc6770f4150e62ca83bd0e9a1e82a19c4d501f6048aa16c5f1046150a6307805707f9505611788e980ea1f8640787d3921e1f821b1c5e906c64cc4300927d262e087401e87d3283208ca46ec21d0fb30ad411947d386c64cc440a87d910c6180498b83d524fa00f446e436386c6479493e8271286650b498f85e926661934158822f10221f4c47494150d1a198aa0ad43926665054a149334a8730d8c8f2931724fa09c410e9433285a4c7c1ec85e907d6218c3ec8815046150de3a187a0a86700d493e542da85a0f54a1954358f721db2a16d42d286710c498b5431a83e2042a16c8dd10c61f6440a942ca85f19842e386d2a85b0d8c8f285e924fa08741388230a84f09dc8f25411913624743f948dd8bd20faa3eac271045d1f3e3e6885a86c74ccc1b194150c4618143e7864d28211f3e1b180a5263d0d8ea0a933506c6174c2e8927d11ba4c5c021802f0faa09ac3e747d58d4e1aa4994811326091f3e93e87cf243e00e4a0a9335043a17a411888130faa23e446e93172666509ca15c75509a61b4a3e7d27d282a4cd41b185d30ba2237498b8043005e041c98286a90bd24ccca1687cf02124ca4a1584b9284d1f3e10e906f20e608b415082b50f9e4c42a16c26b24f950ae40987d511f21b4ca14c755284f10ec99754258d16505e326866491bb49f401e83d5043a505499a85e911ba010490f94172815237693e803d043a0d8ca0a93350bd2174c2e8802f11ba505e43187d9102a505a936c21d055208ca46ec3d528160fbc90f84bd02124ca2410c7570ccd1fb643087d50fda048a3e7c1b50372040c07680cc86c71f3c98885d30b9a41bc839882125ce0adc1b1829c9043237493e805d25b20964999821f00be4c74304804b0576208493647cf80ba4b6410f85e924fa096499987cf056a08b2a0ec0cd035a06cc0f748dd91ba507493e436380b6016400981b506c607baa11c3eb0cd2508642f941f91fe23a20dac1b501e20332a0ec05d25b2087c2f482590461237693e93330f9f017496c82590bd2203c3e788dd00be4c74304941b8d1a18b2a0ac5e90c0649f498b83d5007a505440a87d910c60faaa0ad27d0c064c5c01e85e9282a506693e82b12665505e1358230a82b09ac11754138dfe053c199487190e2243442d5411a66649f4a098601266217a42e5809707b210dc990868b282219949ea8418a8270aac05192e6a82300a400e843f0882102c98e540f8d1a1992a06c871121a20320b0c01d002a027c079808d02ce05840f7540b8bf200ec26a83eea813130407e8122a80f17ec11954058dfe053c27d540383f207442d18805123a230aa00c12327ff204c9fec8f10fd94fee38d871f0f414fe609d86e927ef057c38b93f58ff2233448453f388f24fc633d869ea7df0edc09c86eb06561c5c41a891d1201025605180cc812702540098092a7db164c2dd46a38c8219ae38e87250f41199e33585bf0ccd1a7634e87890d454fae3268668a7c717143174103820a040c0f7526d854e4f8a3bbc2ad24d91dd63ba87850eed4fa6033802ea7b3002400193d8a7cf050c0b744618b321182437c8c110dd219e48688708f9b1f3443352678c9e1934933481f921a207a9f2c86910e54f8e00380030c9e0a329f0c7570cd121060a281ee8fbb1f7442048938faa224a9efc00900024f7630483faa7b71f3c46e48698f9e21a29ecc64d08314f5e43a88ff1121206e40d890f105921e620c887910454f56438890d11c92086410823e90f31f6443c48219036243c41053d38f5a1c4a40cc90d10314f461ee83f0a79f1ea43d98660a79b23243f4c8f30fd14f2e0a4814d005d4f260a58147005d04fe0a0813f005d0f461dd83d0a78f01a412653c58b2a11e420f8460a787210c48e8910a78301fc042802e97bf1444287850317bd4ce6349869126714efe11280230bb2093a117c21d045d29063c6878503120dba4abc9571482250c16b89ec92af4ef44fe82d312ad4ef616a82eb12654eee030806503dd4ee616a82eb16014ede9db850f0a0a3a5a9dbcea50a063a629dac4b10986490a9d9c3d509960fa29d8c2050791) (ReplayFast.packedGroup 6 0x516e02c805b03dd51661089444a8a7074446c544f8bf25382a24c67b0d3150ee3d494338ad2168aa16c849119d5076022941ca807162ca01542387aa508aa15c6e9298d501e28794b4a7f3143ca5753b7a96e4eda9f7c1f9289d05860508160a7bb14349fc53b38f5e51aa9d8c34327dd49b62f9942a96ef0d0ca244b6f8b2a5322492c58d2981248e01b947c92431cfca1d4879813a21e248fcb6f16ed24761749458922b0ecca3243ef87aa0fba489c3d528a5243e328945a921b1f1c34f490787ae4f7247fc039280d23ce2fd926c919b0874a1641b5807e06d2460c03b286508ae10e822a851b0884146441d87b210722d2c58b0b490fde1eb83f687fb0f5c1fe432b876e0caa120c21f048108f610f823c847f087c11f423b843e08ea20cc3d908310cb61db832c85870ee41614231843a08c2116c21d045908ce10e823285f3088c17c42f584460bd245ac3b327610f261d983c887d70f541f5485980764eca1f3c3d507cd126e1ed849a87f30f5c1fc43fb87ae0fea1ffc3d707fd125e1ed8496893f0f6c24f449987b6126229ec58d0a79112e2c8844a900f2164403485790b2215a424c859109120ee42c883a83a323340e84801919a2002426c8cd11691fe646687f8802321340084829909a20a240bc84d102d1f9e42687e69067213441947d791821f5a45fc8c1117d22b646088ac91132304444487f91e621fa44fc907113d23e648a8912916324544584899922a2262422c9151089235648e88d48fb724743ed48af923a22ba44dc91d113521f648e887c908724744214835923a20d2478c8f111f122f647888bc915723c4455484b91e2212a41fc8f1107d22ee47f88ba910b23fc442487591fe21d2413c8ff104d229e48788a69107243c441483d921e20f2468c90d11a11f2e48687ca911b24344464783924a1e0a48dc91f0f052366491878291af24843c148d592361e0a2e4c8d50b91234e46985c891a323442e4480b91b21722404c8d70b91074640481d0900f202c0e84805900e07423edc80503a100463ed80108faf1f5c00847d18fa200423e5c7cb00211f6610e85f30fb10d761da835c86bf0ed41af453b8b1a14ea271c58f09c513962c784e4889b1644226441787b2105a20dc3d9083510561ec8414893b0f6c24e45a38b16168a2cfc58b0b3d16862c585a0a76b132c9da54d1840a5342a5ec3bd29790fc61ee83f087a708641e9549b844a526aa3ac59728e9529611394a4a41b0ef490654a187c65282147c651051d515e3619456a8170f54a05542987ae50a2a78c60127a111962cc8464852f089c14b429b844e0a6a14cc227053115362ca854c88530f84214445f8b32117a22ec59908b9118e2cc846286630efc1984335877e0cd219bc3bf066d12961f184a486e70ef41b9436d877a0db21b5c3bd06d50936112824c84930894124424f844a093a14ec227053912b61f184ac894f0f8c2534247844a091a206c3df081913fe2cb84fe89fb165c27e44fb8b2e13ea197c3bf065d0cce1df8332861708a4185429f844e0a7a205c3df0815101e1ef840688130f7c20444ab87c612aa27bc59709ed13e62cb84f8879b0eec1e643cb87760f2a2dbc5930b6d4f1633d93c48aab16542aa45518b2a15422a7c5950a9d154e2ca85528b6b164c2da45b38b2616ca2dcc5930b71103e1ef840ea9330f8ca4c43a784160e9aa02c5972809504e1df9412a9df03dc030824aa9db0574a75c8c70fef241c3fb54e980760fb28fcd1f907d9539e07e8c9e914323344504837920e20daa72c06103dd538e10780f6a9c31b441f694df90c623eaa6ec0fb193d536e10583d0a9b308441e854d78fde23ea207c0690c42103a1f6c3d507d953562ec80230495534e1df86f502860ccaa68c58b0f6a168aa67c7b50a22159c08c8cb1289a53325d0d4cf17422dc419d8c9497430d145d054cf976236c419f8ca889530f8c25454cd83ee0de40bf81a4a99713049b354c9832603640f754c78f5e163ca60848f115e22c448e891511862274a3581c509c553163d7850f0ace32c40fc94c3919e0694401c859100553060c1873b091e14eaa5fc20f02dd52f63a1836ca413482494d920709764a7a2d3c58b0b4d0fc602183f0a977165c2c98528a973185c32254b78a26143c2828bdaa96b080ca5754b38cf219dc2f354b1877e050c19754af8b161ebca358711295b231c482c907120932c62c581f90ace168a5b7ccb1295a2dbc19e8b6ca95b0d241a18c9299630d2c1a08347173d32be6568caf091e32c2a55d24f26ee12fc9d14c9f87aa00ec09091f907d912a636184a896ef327c5bb54a98f721dbaa53cf6922f212fc8735227a44e4d3425f933e8953044c25454a587c2196c2f3436f877a0dba65bc1d303ba05ba64fccb7068a0cec64f4cb7996e0cfc6de4ba983b607a40b74b7797522ddc19c8bbca947525410381dd03814ede5ef93b7091e3a7aa50c1090955527ea4f84b7095e4a72a4fd2bd09864a6aa4ec5970b2614b2a4dc05d049952662ca85970949525e30f861b0f410bde11182f6a92b081c0b7549385ae35d2a48c3e3021212a2906c74306dd4826a479209096e4832a47c4d1097e4afaa1dc7b9287552361f184a897432e8419c8bb0a9171824027862f00ee23843f2c8c10fc952261078176a90f0f7c30a840aa6af4d5c9ae844126c5)) (q (ReplayFast.packedGroup 6 0x1c141a088d5045a19ccafc566385463ef2b23c3ed1f9938ce02494f091bb591c7e083bd077e041c18586c31fc61a947b583111ffa17ec7e28fc90f2a1e341dd8ff70ede1d5c6df88dd102623c436786d3068612f4b318bbe91bb3fdc7b58ffd0bf63f24b3888dd045a38cc76656658c9e59947de4663a83e198ab23cf6b1fee17dc7e496711f8a099c1168811283e591c15c96650cd219943ad86911fda3f7621c8fdcace33dac15a8ff6acdf17dc3324dbb9c5e0d0c6dd5647877a0eec67b96472cdb0ef4b2f566b9a2a0cec6795669854a0d5c68256678d5203ecb3382f7106220ac3f788f528db51b40905667867e0d0409094d70da138ce7e48fc51ffa1e543c683bf0f360eec7fb876f0eae36fc19f8341177e38cc0b5872aaccb0ef4325864d053e02b47eb5663ac823f32b30c0492a9d597e0518296acbb04849ff88ccacb71824b2cc04f07f9595e01c965582424ffc11856418c02079c0ec9640aca71824a40565182d609f2b27c4e72921593635881010935592e11986d12c9323c4409564786ae3ef2b22c04927a1590e30183f0ac834f44b1f804902dd58fe30083f0ac7b1adca50563b877e58e602e8246abfb1434afe5637876a1cdc46a5635906a213a599c8570f0511b6b1a8b331c7611b459c4b3388de11a45995635967638f42358e5cac6700f41f39533045d58c63e394588d831efc31f869a8d7b1b0435e47618e6e1d82b17c305022a1adc18d562d807208aab15c7c5042e12242dc5629842605142db878709f9589e10b84890f8a4fb2b12c5a3295a1c62b11c1dd0aa958863c387970d35112e10180d10896169ab0fc2110795587601a826d0bf6586e03b96198fc208c29f4c1ef2bba4fa2b0bc1950e9a1542a5ac7a9296958563e0872aac27036406d802eac231f04b03560f810601f4017560d8426543e3dd950eac1705fc39b835cac1315fcb0455a78432569ab04c7bb07361dcab03c20d0b6d581610a9446ac070e241459554ac030e241c08d00abff15a40d355fd82761ba427155fb842a0f2aafcc81710150c7617986c7063957de2fe83ec8c9305fc1c08648aa3b0e04a8e46498c925552afac17f0c914b4613a826725a1479e8f3827704d24a028f3d1e704d64712af9d42d0b4557c641d88ce85fb4f2401782fd066550fe0518227287d57be09f816eab93572473155ed83f206042ae9501aa02168aaf0c3432bc10cae1a181390dd60caaaf5cbc928fe393a9fcc6cb27f15766aec8bccabcb579465f55e9829e13faaf3c1ff02bd5796284850b1799578e3748712abc304e4aa155df8742520aaeec111021a07baaedc5111c9557662878bc2abaf0854a2255438f5e07fc28a9542abab0854ae9c7c7288957461d19466ab9f18ec34e55cd8aee16e2ae5c18906e157262348e3eab8f2cf4ae38e62ab5b04f4ad655c788de397aac9d59307d55716051829aab872cf42358e3eab3f16143b94649ab3e069a323c6470b961922ae0c03f019951ae2c5850b027651ac2d355bf809a0902adec659053956eeacf81a4ab730104046487f828e0cba225c44b10fe2322ad9c56503fe56caadbc14f09f956d60a284fcab671444a5ac5a3296a1d7aad8c3e307c2153aad7c189038156b63768328884b10940c98552ab57107cad255a9831e07baad3c7c90b7156963c287890aa6568e0ef8460ab43546c0d3559f9002211aa8ec17f0e6e54740d3559d8bde0faaacdd51b0ebd566602280ccaa4354840d35597876a210c3ed835d026e0bcc199559583be154a411c62100d210323ebc7d71045564e3179591a7b62172ac7c06d046a56363118284ab1717fc9e855898f2a1dcaaa8c20d2aa155ce1de9572ab0f0104a2d802eab0b52d42d1558383be03daa85c7412a1556060ca836eaa3f0a6c14b865b2a3d55fe45888c4aafb54cc1f655118f76544244dc89b1186169aa31c7c728c555ee05d9450aaa705fcaa95579830a061c01755538702554aa33c21528cd55de3c3878f0ee555d637b87a0aae71d1c1b786bd8d7a1e82ab8c20b2adf1f1c1e8556d8c5e55ae9ed880eaad32154ab3c8cb0b4d559602f808caac71d2c1b8556182fe0de40d3555f83ea5576aac955b8702549aaacc5690f521692aabc57f0ee555560bf95538e6e0d7aaa8c7c50b71553e30193d09083165c420554d8f8a52ba428c7c70d4104b647c8850824f04b4093802eaa970a2c1af55498a46512aaa3c7c928b155160c5950aaa87169ca75815eaa834f6c473553f8f7615fca7b553d80da03daa9dc5fd2a7300f4a9bc3e72a6b08c4a99c81710c954c60f2816eaa5f084c2db552d879253d40af552b81ae1132a94c74d0aa9549e0bf85692a4b07e4a80552382860cca184c747031a0c241b95521915e1feaa8fc1950aa554763b0951b90062462a8cc21701ba03daa8bc1430669545602e824aaa27185c1255511841a160c2dc550f8afe16e2a57c20d295d54360c585528a7b1cd429e550b883e154aa84d4310cd1541e20f9505832a1d342a9550382320692a80d44d034d53fea2085a4a9fb17fc32254df82fe069a36ad4df0da953ee40081a6a9f31d042a954f7842e12142dc47f58ffa1fd2a7ac7f910a953ce0c08735091e14eaa64c89310c1531e39a853aa98307940bb54b591f223121e9c3bb07a552be2c085b8a8fb2354461546b8fb6230aa32c20b2889) (q (ReplayFast.packedGroup 6 0xef41dd80c32d760e3458d80e9218210e486e875b21a15aee1de83570702402c14f864b21ba17dc334566f877a0eec5fe8c2b181e030c1ab8ac320160b5c14f864b2cde43721c5c32503320e2c1ab80cb2d752ca659485fd077e0c94a42827b2d820944a9ad53507d52ca65948fb6ad8b17d47d84b2986223dd459483131efd2ca61df8325290a09ec7638fc91f123de4b6083bd0f3e07ac0ec83bb07865b0c2318f9501ee03a458d8b2906ae11047b896471f1d5b0e21684391f1e3e947d8864d0bea1d6c1599422ad8300f401b8ec6ad7f36c41a18e0aad7b0a8415196bb9d9a402ab5cc0fd077a0efc4e0830b0d7245dab39c315063617fc3b596729fef0efca42827b04a23f247c48ec71e2a3edc01b81550bfe5a443f193fd2d6e048426884cb097e3e947cf8f990e46270435b8ff6ad6f03ec07e8f7513823e62b5ad00b2c8e42eab59c03707da515403a56b1ad0608bab57c2a105463b348024673877e521413d8ed91ef200f42fe8617049e012c12881e703b205bc7948673102a08c2339c7e510c601dc03a83ed02ae03a4268906f20c241d43918672ad5b09e401b886510ba1f9c9ed807706865202b55c7e700ed5aa61a1834919d15a9e03a807b009e055479b51b3a366133c8cc4ecd877a0efc14c8ecd052d5a96b5285f10bde3e0ab52d0d70bfa3eaa63acc6f05a631d2b51c31f2d3e0c5ab50d00b05524232b4fc3bd077e041c185569d81e65a6e020816b01195a6609d95e32d2f4fd40ae5695868636c2b49c16b037604d2a6ec4d529b9594e01e965304615a460278076ac3700e40aa826d2c355a3e35b9490aca7203c9ed9652ad1b013cb3cc15500ed59d6051829eaccb3f241df86070c12093c02e8ee4acc720544318912acbb219440b88ccac8f0ef4afcc65b015a0a7aab6c0351199559eab5862ca7c7193c468526d8ca210627fec03500663c5241cd56710713fde18a876b0dc93fb628a8e969fcf1a9c24d4fcd8bda3f327f1c5f12ada23327eec59101ae0742556caad067a2ac27ebc0fb2cb93f3635496869f930efc7dec62100d2093a7b5cf6b1f7a463c38491809f7b1c3c38591ac9ed741bc83d8707210d3c6e01c81552cb93b362ea801d049d0c967b58ff70bee59947e4832510ce23947de8668864b3f9c7e68f6b1ffa3fdcb3281e11fba1e5421885531fae00d476680031fda0c9478d841b0a6e3f8ca5085cf07e13ff67fb8fe71f9a3dac2188fd71f923fc47ded5f905563ef27f8c5f7046650c49f54fc99fba3fb41928f1b0eaa1d6c7e483131ff93f767ee8fe7acc63dac75ac5fd007a5a125f1c15b00ed1feeabe8232886b18241fb43258ff60c947fe84d51f9a134cb3c43258ff63ad47b58039022e079c3ca878d03b2078419284351fda13447e6860307e25a3440a87ef0236159c2b08431086e05bc2a985b917c510d621a85e90c063f34b48881510c63dac01c83ea9fa7139c7e2c05f081910d67e284352d22203c9ed880d10ce1fec08b8f6b077a10ec7e684bf1fc61adc4e083150ed659d43728ff10e0209bcb298fd309ce1294a4685350a7e009400f8fd7081a175414f8fbd1f830274328841a886b1fec7f384cb1fb90c963fd81171f8a055476696431f9a134425f8fed1fc60c944e08314864b0c941a483450ff63ad47b596910ed62034407843510564f6c7f88fc10be24f8a3fdceb51ed600e419283bf2d22205440987ef11e2048493687fb1ffa3f1419d83491ba61b84b234fc1864a0c3c7e28fc106760bda3fdc3250ff61b441a48fc4ac8f5a3c766926d1ed600e4b48881510c60fc4b23568f9ed600e475a968f2d2149b69368f6aad23598c7b5803924da08cab47c8150fde04840aa8fc4ad1b3b347b5966304d258b2b45c86307d95a26079808cad0f1c1c26686d0ad0b08ccb41c8152d03218c1f5567f877e0eec6a7834317210c967e28f6b064a3fc4137879f0f1a0eecb3f96810d3632d2b40c68d1fed59fe192827eacc7598c7b543259ed60c94b31d6632bf30a84b3643259ed60c94936c5f71fed0c96192926d2bf159f61d583ad17f957e67b5803904662044a0f8ff72cca19a2936c74f24da57e2b3dc3811bc159e621d8feca4db0c949368ffd2cea3f342ff9677808e4f42b3ac5ff099612fc7f38fe32ce71c8cb38c6b70dc910d62ff81e70f3e07ac3cd81532ce23f9c39186e50d6e3f8c25f8fcd0a5e4f4421a842f09fe004c2309486ace3055c2658ecd2c7e3f32afccf6b064a00e4119881510c61fbc75a81232bf23dac119881510c610ecb2355f9864a3dac01c878d03b20eec7f6856907da3f3421b85b91c3549b67b58325007208cc40988f10ff657e47f6926d1fed57e67b58325007208cc40a886328163f7621d8fcc8ff71aa43fd8fc09d6b03f407d8fe31f8227061de83bf11bb044c361830a8ff70ef41df86a50d4e0c2c0898fe2864b3dac78d88dd06263f147fe85fb1fee599419282a104ce08b4408941f0cd23dac19282a11e3623741898ffd0bf63fdc3aa8fed1ed63f14133822d1022507cb3286650d223f72339c5a90a650c9678d80451e363fdcb3288dd061a3f041898ffd0d523dac2fd8fc506ea3ad43ca83bd0f1a0ec41df83bb037259b41d78fbd0e9e1db4155855719ae270467b8ce917fa0d6c1ac832503521fec33986cf11fa205ca788233007a3f32339c5fb043a) (ReplayFast.packedGroup 6 0x1a2c316468f8c1237c2339c38b000e0cb42f883250d1e20ec5a18edf2c7609443394df18d2618b25a1c32d000e17c41388673845e2044a0f867290771a3c1c58007065a17c4b418007065a17c4119468f87160c94347883b2c760944003832d0be2241eb2e83ea90770e2c347832505423b34003832d0be20fac41d8ed305563c2241dc865102e0e2c003832d0e6309c4466468f864a5af4003438b87161a1e00382b124cd0e2e192832d000e17c4343963b04a20e2c1164687800e00d401e832d064a3f2476f8ee51e1210dc2188ef100123baa1c5c007007a2044a0f838b0ce7001c19685f121ba503c327864d2d690e2e40793db101a1f34196800704d60c9401a96650be210dc218941b064a0cb400380352cca00047e4910722a244b422083fa865b37c419283bf120e01741278607000e0e2c8d385f7043a19cc7e4910107ae2d0cb1d8251045a20344688811283e19a439886650d0e1a3c2eb85d520f63afc0f383bd07621e6c1dd904313820c2c27f9169004a1a9c355829f235a1e0c187883b057242a41e18d0d19d204f41964df196860e2c8d38673000e17dc19289072c7609441168811283e19a43a783bf00ba093c303821d1f9244041eb880d11a2175c2e5878d0f361aa48d68df10e5a1b92708c159024137c61c58325077e241c02e824f0c0e001c8d385f7043a19cc7e4910107ae2d0cb1d8251045a203446886a9235a2044a0f86690e9e175c2e586e5120e0e2c192963b234e2d0c33980070bee09441168811283e1994348914b0f3e1e3434d805d1f9207ac01f842d01e60234232852709152d0e1c58325000e0a841518df0920f0e2c8d3800707160c9448382a1055637c2483c38b1e0638445a190d7120e219440b8007006a237a5a1c38b0ce638441928fc922023c0c0278007006a0f9421b84312296449c2208b43203602741558f0f08312d0e1928ecd01862d0a787c007064a0efc43d8873102e21a411783fb04a2181c1244e11800e0e2c2fb91a69be33b3480d4907800e00d41f548df84d208ba339c64f0c9a406cb239126801311049ec93e527bd001e0038fb10ce600041c583251f920ef43cf81eb0f1a0eec7d58f892d823e0c483843708623dc42318f950d323e3c76682b70d1611040658f7f1be238441bc8c50800f3ec4339800307160c947e483bf2c760174128824f1f563e2430380071f0610dc2188f951f1e1934220958b083221d446f4007864a58ec7d8838b1f561a342f583bf00ba093c30385d71f923e24128867300120004003803b1e2a18b446d88e127b61f3443183fd07ce1364a488f99092212dc4698fa50c9a36262198f8e8ce73ec43cf878d07161a6c78782510ce60c947e481eb07763eac7c48f830d1a10dc21884631f2a3e3c220864d1b123844163908696870e2c86b8b430862449ab3cc2c905be35ca5a1c79f064a3f240f5841108ca1e341c5869b21ae4404781843722961a4422080e91685562e2f5941aaa830174b4d50878bd61824345862d2a821992787c3bd064a0efc12485d5048e007414f86731ee2012c1c58fab1f923e247c18907886e10c47ca8f8f1f621934220809d120e4f9420c467387ca0e2c19283bf1e1e58ec02e8251049e5a947d586070ce60faa7fec2d705d635a27fbcca905a6321a787c3e507160c947e496a51f563e24763860904ee244c339c85d27b618b43468fb087170c941df94850c2e09ec128824f0026012c1c586731d8e3de478a8ffd02aa01dc3f3886529e23e0ca058ff68ce70e2c19283bf0c2e093c009948504a209ec8438f0f0bfa17ec2fb9267045619cc798958b1ec9499e19282a11d9a0a8c80f4673864a0e2c1df94851e1e17ec33985f704f6421c30b824f0096094440a8f090fca59e2339c3bf290a094413d8ed92d5e19cc3f0962c9e1f0efc192948504f60e2c84382511e1e08c2843c0391ffa3b02787d26707160c941df8617049e004ca42827b102a218c8438ec11e1e00e41f5958b1dbd59be35b948ca10f20544318913064a0e2c93388150fca19cc1df94851ffa185c127804b04a23f24b0d96a71e6203a421b8f42a0c303f40904673877e52147fe8617049e012c12890870ce64182933c38b077e0c94a42825124ce3ff4118838b24ce205443189130fca0efc19294851ffa185c127804b04a259bc830d05300ea10dc830566facde499c1c58325077e185c127804b2c363cc2933c38b064a0efc30b824f00265214128827b1d8200e4118881510c6502ca788ede87170efc192948504a209ec1c592670bf659bcb618edf2d8254d2b61d267006a59bc1c585fb064a0efc30b824f009652141288231102a20443f28863283e01d448996bd01d24304216843921ba42ec868875527d541860749060acdf0efc1928617049e004ca78526787160c941df8617049e00740258013290a094413d966f1efe499ca788f82a4cf3b1c2fc96c107d621943f3807501ca03a40dc8f952b3210b421c82a1056e3ec47d292672d771d54a11566f9d8e53c47c185f92d820fac43287e700ea03a4b618f9496531d6c7f8438b877e0c9430b824f002653c41c5438da10e0c44812438b96520c941df8617049e0074a42825104f63e0c76f905321c600d4b5e8311205208ac40988111096507c189908d07860e2cb5d838d2cdd5aee1de83bb1d9a33dc1ab900a871b)))) (q (q (ReplayFast.packedGroup 6 0xe340b58fb70e563e7c3858dd2871b0ef41df83bb1b6a2e8c6d48313025e3dfc1bc8c24860b3dd4182803b01f6001c191825b0fae00fc64f8827071923ce30a8fd2904f012c02f8f890c1e0904b45881c8faf001c12d8117046a079c0ec83bf1d8e05bc13e87d6860b045c7ba8007064608d40f381d9077e0c140798ec702de09f412d87d782aa2db21a9c23d0b8a0bda182cf951eea001c191879f0f1a0efc7d8869f0d223742178c2f72d1620c2176c9c105da0bc47c18f99060a3edc188830f1e2a3de47bf8f8f097e0d4c7b88f79000e0eec15d83c31ad90e360a98155011a3b1a1a9c03b077a0eecb368edf05423ec432583c307da219442f87f1283e048cb3d8668860b0bb47c182f1060a5a7c78a803b077a0efc18580f913823e6425e86a706a61b44a0588650fe204847878f78860b3ec42ee8edf1ee227047cc84bd0d4e001c3278305001e5adc78a830d1efe1d5c15686d311ea207c1c5c2bb05190c162ee8edf1ee2193c4e08f99097a1a9c1828f15061a3dfc3ab82ad0da623dca0f93e0860b27047cc84bd0d4e3bc447d86d30e9e045c2ee8edf1ee20c142f18229000e08d40f383bd03b20eec3ab87551efe3e940df8f79075e0a8412d82bb01720e2c01f8ec702de09f40aa8b6a8717001c76f8f71057600ec1ea821f005e012c6c4809d0fae243a1a9cef111f50bc617696c51f050bb617685fd0bee4372176c38b05da23cc178800706a60e344138253007a3c22413c9c122d212fc07e803d000e0ef41df91ad0d720c2c83d8017003e095411888150fde04840a98155011a3c0a1c6c827007a001c77a940b071a219277ac03d1382212c1f68865102e3b02775c64f0cc93b0601e8ca59dca08c2425c4cb097e45743919176904f00f44e08007104e12fc26884d522ee458c2ff86b90dca419c3a7876b04aa08c484f916f10220ad4a0f86690c96193c76f9014904f3b94a9c438f87da508433243539eb23ca44e08f49007a001c12a88270462205443183531eca12f41f64353800e095401e8f2f0462204c425883f102a218c4e08f4903ce0ef40ec83bf0d720c2c00b8025003e0f0c157838f0e021c8c1a981731e9e056c0468ec0871f3cbc1e185ff071e3292769c08d04f932963cf878d194a0fb434f84b708723d4a1c7c199071e1d3c3724ca58bfe033432085d51949209e4e0830f000e09547a4803d104d247e005823a85e323cc01e82ed071627040038eeb04aa3b4c7ac8f4905e2209e7b284bd2a6d0bc64e08f49000e095401e830f04623cbc40a881110c6209c1f68007046a079c0ec83bf077612c47a787231ebe0bc40b7891e85e3001c12a80e501e60bc47a14ed3800e3bac12a80e511e600f44e08231102a20443f28863104e3b4ca058fc9097e45dc77a80f322720c3c84f916f05e30f0c1784fc9800e00f476c4f8f81f25ae2787c3bf07760d0c1a48db49dd723cc1768ee51dd53c2611888151de3218ca054eeb9e5200f44e09067097e54da772c253000d23ce17688f31e610bc615a869105e13b4e026815500e523ce01c800704a623cc150822f1022507c769900b056e3b7c84690dd0c9619a43ad90d1000e094c21c832d0d224302769c00704a600e44e090c711e60a84117881311e220543f7880d111a207c07e821f05120aec48790bb1da6130435394090da612742b1843321a13b4e8718ecd861e0ae2479c0072cda402c15182bb19b10bb61c5969f0bba0c341769053211a3b7c80582a91dbe402c84688f3194b3b7c15c48f3800e0eec15d83c319ad0bb6003803d05da23f41c6c81704a608c2176c30d2d3e173c2ee86a50bae041c18889c105e601146528ed31d9a1c0476f838d0da60bb480290070e161d6480b969320310bb6380803d0b9e175c00383bf11e642a482782550e1608c4852881102d6209c320868305460aec176833d06922e32479c03d2afa23ca1c6c03d000e46b41c690b12042095415482311022209c320868307860bb615d82ec9dbf0ef4b3a4ecd93820c440838ed3007a001c7668ed984aa54da769c0451da645dc25884b7231e5a4c8d04ed3808a132425e84cf22ba5a4c8b14ca5808a00f41868107062227047698231194a204c41f8ecd1db23b9425e84cf213e3b7c8b14ee59db200f47698231102620fc0229177216212dc8d08edf837604d40a983c306a53b6601e8ed32a6d3b36b4f86a505e60e3476686d09da7001c12a82571db13296380830d2d3e173c35285d7062227047698ca4923f09f448f4ca5800e08d41de9169235a42a414184bd0da63b7c1bd8ca49da7001c11a8ed29dbf0eec6564ed384fa1912766c9c105e60e3425e90668d0f017cb4e46738e121b421c5c38b007a001c12c89068c5712fc1f6438b800e09641c588cd045a00e41508f312cda0c34b50438b901e4f6c86e868d000e182c12c8623046a1e7c3c683bb0c560e2c871830f211a414c34d827f078632d21c5c70920a50cb61168325a8621992003c007065a17c41c586730d0e011c21b843108760c94766822f1022203ca0f93db1da62d0c888914527d61d54aa791569da71a1c003838b065a17c4766822f101e4f6c1928673086e1a3c8a843258ce610c421b86870716001c19685f1064a3f2488390ef21d21a2c326866511de205c117825104e258ec7724ecd865a09ac0034ebfa7b6506a5a1c6091077) (ReplayFast.packedGroup 6 0x3c3e3a6819506e13c26326838f8bea0e3a781c4832a993bd6357873705f13bc6112827e9dbf162c2b286cb276652b43894ed987324832763c7bf0e593b063dc94369d6317bc245868307ce56443164dd38e1e098c3174dd1abba52326dec277283536be2f696869b5b0d5414e4dab80ae08fa6d4c49b001a0ff26c4c7070a2d354e2f58b43194b55ac1174c9d83161552649c609009e0fea614c1530a55247e3f8812091ef1b8c3b7484b8dfe57a241ec29103220daa40dc10105f2206c1194833a9920fb2417c53f2941209e01e95f68c1b0e04369443f8bfa3b021a9c3c905821c4a11ec05105da001c306843f20523cc4405803901f6402c4138353057608f2416c2f7103720ac4064353800e0954829423d86a6203411885c10b7a0bdc40d823c86a720644158352904f0bb481480070646414a04cc099201510fe306805105da10fa3fdc7db109d10fe00382350f3e1e3440587fb087e3c9480184bf09a2132c81c903f207a4094b39904904aa410c34d882e887f1fec2fe803d000e209c416843f09a2133c25b84c31eb23d947a48f4f0bfe1adc39186e50e9e3ca47af82550556193ca848230887f1fec413882d000e0efc21f84bf0996135441991a12326458c8bd85ff0d6e1c8c37283ab20ea466419182ab0576334a419c8270bfa00f47728231101a207c415831b037e001c10f8235077a0efc1dd876b075e0a8415d890f106641ec13f8323190120ce26a84cb097e03ec00385ff1066212c83386e506461a9417b4833ace610cc88d443f800e3d4c41e8f6504a613247a784bd1e9217f401e8007046220cc40685c30c0e183c4338f3709ce101c206843f003e129c29a853f1e7a027420e483d837e17f401e8007077a0eec3b583af054208cc7948f5f101a0c8c12a864f0576207c40c891f051920ce2fe803d07aa001c10f86a904622034468865108663cf2416c00704b217f401e8231101a2064003860b105a1e7c3c686230d36001c11a9081105f09fc15d868d191d20b60038323057608f2413c80b000e08d43cf878d077e3c8425f84d10996405480c90172ce6401480d901f0d3609fc19182550d1a32723fdc7fb1016400c1829005000e0efc1dd83231aa636d41638cec860b17f401e830490170adcb3647ff834e1c5c48287fe8ff71f743fd85fd007a001c76c90248ff7001c1df82bb1aa60c8c840470582021c123efc5fd007a08ca3eec2ab0faf17f401e87fa8e0b1ac424e46cf9fba2362306c2ed06290ec6b36900a871b00f42fe8ca5102a218c1acc5fd06a300f41f5430585421fea178c64f0cd10b0642b890a855b17041f6423b85f220cc40540ff84ba3b1a04cc2bb000d01461768f8301fe3de2008c21f0132014400840ff85e203fc11d8f99097e12f478a83131f6d08ee07f823b1eea001c1918235077a0efc1dd82ad1e2a13442658fa51f3e06fcb3983af1f560adc1c642ad800e08d41de83bf077601140dc8313021204d41d78fb7056e13247b88f9f04b60aec0b5827d190103fe07f8f75000e0c8c1de83bf07763dfc18a8317055a3e641f181090d6e12ac16083051ee10b060228007046a1e540f083bf0776089cb2380a30aa600bc0dd825b078604d4649808104f90ab600383230d62040417b882d107a096c1e1834e847703fc7ba800706460ef41df83bb04763dfc18a8317055a1b7c7cc8dad1b7a12dc1bc8fa5037630a2156cf75062a0c5c36f882684771d3c11d8f99075a0ab418986df0fad0ab607f8f75000e0c8c7db831b0bf21aa426486cf008a04247cf88fd026a1f740a9816b06a20984763423b897a12dc7db876b1f4903fe3808f75000e0c8c1de83bf07761f5c07f8153069259fc6d3823b055a36fc3658fb7104e0c4c7cc8f7f096e0e047d281bb18450ab67d88f750e9e0eac7bf831706ae209c7b88f9911ee1ac408088e510560bda11dc3bf07760ef46d3966d19d20a2c7b840ff8e021f5c0228fb10bea3dd4003832307aa3ac41568fb70d5212f426484cf0d961c143818f991f3e3e9408481bb026a0c5c0b58ec72d820134130882f075659b47b8864f00ee001c191821f0fbe1f8c40c882b11a220fc11d82f70c1a0d3407f82f5000e0b041d883bf06b20d6c14588d917f207dc0e8482f800e08d41df827d19410ab67d888271f321ac408084b705ee3e9441781bb283e0ab41898f7f16da0d5c7b88edf184317342ee86e496db0ef41df83bb1b4e36bc1c38c20855b17d43a7876b1efe23dc7b8864f055a19a247bc5f52cda3b7c150864b0cd1209e7d887950f1a078408486b70956209c7d285532c8e3dc447b83130ee523de1de83bf06263dfc3ad83571b5d209e35b810909563ec41de879f0f1a0efc1898f7f087215e47ca86e50b9a17fc76f8fab0d323dc434583571b551f5e78a84bf09aa13442658f991f6e3e947cf87d70ed60c523ebc6b71eea001c1918235077e1b94b3985cd1f563b7c1c6c2631ee209fc15d8c80860b0d5c1e18da685e35b147ba800706460ef41df83bb060a3c5417881531b6a36a41a48dd3071a0c4c36f8f7f06f637521c6cf75000e0c8c0228fb7062e1aa436881b911ea04d441580f905ed0bc678a800706460bc4002800d000e1f5c763826107da515403b42f19e2a001c191882705e20e347db42f1800e0c8c35482f0904f001c19196c10faf1e341df879b1746)) (q (ReplayFast.packedGroup 6 0x5202366c7550d99405635386d08a77110429d500589b6416a7f6d0031f193f260cc874f0b0d1f562f887d4837b06f42c9859509bd3ebe30586091f573dbc2078f8c9e3f165c2cc860b0c123c7c2078f3a9d173a2c748855d18b13e962ca8599088238e27aec01727a13c1e7ae8f0723213e562cb85990c1618247ed840f21d936a62e385c31b513dd62cb85990c1618247afcfd1081e42e27aec7090e0e41ca79bc04f0c1217bc2c985991d620394b594f258b2e16647f5840f21f53c1e387908a9deb165c2cc9001081e443a75ec5970b2a3cda744c78b0f323eda742c5970b32182c3048fef081e43fa46bc5930b2e05ac29548b78c060fc45d48bd6916714dc382484986223dda3f6c7ed07d1201642f941f10c222f4402856f0ada07cc3a98448900b07fc9e78448892b1c4448288d68827164c2cb8e4f08d2394206ac0d5092a436c3018fc9092a436c06a84132c863c1c0aa907e892b0354798916d0b26165424a8f5f096e3d748cb880521561dac79248059f5e17f401e91ab056a5a1229dc0570c1e0fea24ac41302a6164c2cb852b1c86391c285918489271a9c742940881ab0354249918481ab035486d91b10f261e2c2c985970a7610ec21b84948a771e643c585010e4e104c2c9947e892b465c8a791ab0eda16743aa8ea08927104c0a98bd681ab46c47ba80d5007a3eba0cdd4ad0e2d03568d8841302a6066c380949d01aa46120cdd1b103361a9ca27419b833646c42fc83ed10c223c442d882b10ca104c75e85970b1216548b683e328ae411c7d280118d521fc42fc83d5118203ec36986d103e6060477a82f905ee158c29d8381027222cc45b88371092201c19580112aa9066e8d885f907da218447888650fe2216c41583d508263af42cb8595092645b41f19457208e088c3548495232e3cbc7ae88c101f61b440f9819b05ee20142b486d2900b164c2cb85890b2a166474b8e77027a57f4069889f10092f562c985970b2a3a2224ad1b110c223c443287f10bf212543a78bd49d1314347f64bd58b2e16541f19457208e164c79785871eba06644604495a362165c2ca83e328ae411c35486d2892746c42fc83ed10b622343538413092e054c3c587991f561ca4a4e44139f2a44ac8d5864d202a436c2099197092a45b429b84b70f96124c8d886a7093a003c002841b123f21c41f74493892a45b420991971f2a44ac29b901521b612dc8d587cb0e0a411c24983111eb91f2e3268891112621d4430841b00060fba249d01521b6104c8cb849522da12dc8d5803b01fa124a24ac413232e46ac80a90db0b2e16541f19457208e3cbc7ae803b09a203ec249c91f07dd10ae02f945c882746ac80a90db0bea165c2ca8439229e2f547448413085645b479784a71eba03e464f442ba356405486d85f50856125424987cb1e0e401442d83e6a00b46ac80a90db0bea3e54895864d07b2165c2cc886708321104882840f00be3fd4a2e821f0c0e23423e5d1ab202a436c2fa8f95225619341ec85970b3200dc489885b10ce10642209105081e3fd410f804d0f95104e5ea8f95225616642098e3497ab46ac80a90db0bea3e54895864d17aa10ac7af907f1eba3cbc8b6848f096246140b58f07006e244c802885b10ca219c3f3841b001601da7bac4d5097a3dd47ae501588764052744c5990b2a39a42c98e870f3a1e2c8a786991d11405680d916d202a46c48d58f9522561e4c3c58595232e1db429b87551cb5407e32685370829406e2cb8595094e526480cc0170b9e4f4280ac60317aa0fc4b308ba8a00b09b47d750038b2e16647904e8988d23a227e4d6451eb93ede39494ba9f57164c2ca8e870f161e648c287270a123a2a7d2cf2f1eb93e662ee84ac9f2b165c2ca8f9522da16647cc8429004a129a7cccf9522da1774a4c4f95a35610cc218919721b617d425b8f9529ce3d727cac4310866465c86d84b70f162f543c98f950ee60c4c3b64f95a35604bc7c7875b0eaa42ac18991b09f1f164c2ca8c5b1d1a15747494f898b2a1664056865b08513dfe9fe886107d1137e3b5858689bb00ec48f940a8893137c26e8449088e514a7acc01d01992f565ea918517af164c2cb852a97ab2f5c7ac87990a021e2c3968bd497af14043c5879917ae1c9c7ae8bd51eeb3cbc8b640d58e1641fa069c0d301aa1f2a5eac42b0b26165c2ca852d230a4edc5ea4bd7a36210ac3c585930f32461439384cd17ab2f5c2848bd4969b164c2ca8b4c9e93165c2ca8f289d0b535c3694bd386660cd417f8b65848a179a5a6cbd317aa15745b2491f923e2192215c79d0f16164c2cb85951ef23dfc8cb8f89169a3a5c7428f2f22da14dc25b912b21b610ac7a44e859eba2ea426984d12362590c86d4b4da32e1e4c3c585970b2a16647ba85590ace3a147378c5d01822d34235914f086e436c3b98f5f03723d727c4c5930b2e16545ec855917b53dfe21c879d0f163d227a9c12f0b0d3d268a786991e923d4a7bcc5971c853dd62cb85950ab615947404e858b2e165474285591d353dc628c8f65914e21727afc4d5097e46c47accf3122d93d4e2c985971c9d3d262cb85991e92165c7284f4988d238da7a1c12d0ebd3cf602e80909e6f04242564f2f8b2e16547974f318d6e5262797c109094d3ca61f194569e4b06f42c34f2180be102278ac7bb0b06581a629c55b18a5) (q (ReplayFast.packedGroup 6 0xc6a418cef5007217c46de811707b6164c2cb859509aa132ca53900123220f8ca2b84a72932413407c801f0bae1a9441882f70642093412896531e371c042944831ad0220c277acdbd1dea3e1c26a8fba9deb3bd47988f9c9deb36f425f8f869b7b36f42e794990c0610ec78d4dbd88763bd46de8117116e3c6e78d91a50982459a78dc4d3097645e277ac5970b2a3d742534e8990de20526decdbd1e623a248d284cd22fd3a2626984c7232136f66de8e49898e12ec8b04dbda2ce12d48bf462b80665a321edc3db081f165c2cc8faa87b70f6c774878b0f32188c2f882711ebe42ac2078ef50c563a2483f8729050e1c24665462b8d4e00d431584c104625954409815302ae23c479286d11b5b1c04a4e48e3806a17c46de82b111c6205c3ea440f8c461e743c58dad07b63ba41388e890d36165c2cc8f1b081e442c3468e489e37188c3ce878b0d360a047fd868d199136b67af90ab022e3c6c6d684bf1e4a22dc75e4f1b87b63ba4138862b1e3641fa7afcf5f1e623bd27afc5970b2a0f8ca2b8f951ebe3dd426a84a72932406475e4f7587b63ba4138956d102623c47e68f25006a1aa42f885930b2e1b447eb870102a614c27afc62321ad3c8e325864d21023f6a75ec5970b323d7a744c62306a217c41ed8ee90ce6165c2cc8f2f21563a242078ebd217212dc87f910b20fe10e483390f29d7b188c1a88f2f215616642cb85f11d12103cb308ef5097212f487f843b21713a2631183511e5e42ac75e8ef509663a247924ebd8c460d4479790ab008a0f6c77486732a9e3f4425b8fef1ff641fc21c90671fc118ae07e80fb0c5642ac3618f949d0b4ffc7424dad899a12d47ba43dba0060f6c87980f320060f6c87985930b32122c3ce878b120f188c34d43dba0063e3480183db212a1a4c33985f104d60abcab3822c87b7400c1ed8f8d0ce6188c189835100723eba315c5970b2a03e407e84ad215510ae0dc959887b710ac2ec8ef50c56400c1ed462b8b2e165435386a92156515c7ca43db9f1a08747ea805d1dea17b421585db0bb2175c2ea86730c4618ac483835104d6010475e9081215643b41ed88d10ca24044051802f01f2041c6d68f94920f3e3477a85ed022e00e483f870904de08c418d88131e9223c485890aa8c5717b4406862b007208c4137907e8c5720342f6842b0b96188c1a8826b008208c401e93d1217110ae2158f8d210e3e5483f826f0be208747a490ab07b610ac33986230c56404448390b9086243b432890db06a20c4477a86a711a20c344069095055208b2483d07f04de3c8a315d0871f2a41fc13785f108563f5402e82250c4618ac1a88041020e028c01783dd217200f4483462b8856421c7ca907f04de17c47a490ab007208c440a886321b618ac85c50dba10e3e547a490ab20fe00e413785f1046220543f78e111e4a188c7db4e1181fa12d470850b189821b42843c42b1faa01740f4879905e60ccc1274dad9f1243b41ec82230146421c15b882b0446234417c864b1b59421e7c490ed07b24254157822d101a2344326910a9f5f17c413585c92ad608c27cac5970b3242c27bacef51e6242aa78fd64904613a1601c812091eb1b7c2c346738c12182c78f8f2521b642ac33984af09623a1421d8f748ce7182c30490db215641fc31190871f5e09bc1a880450b7a1714a9c8f7508623e54aa78ef50ce623d447e888d102e08c4002849d0a6e10ec74250db8c46421c86bcf2f06a1431e01e94e0a16340bc2078fc2a10f07a40ed8f1f022e05cc304860b1e4a41fc0ac87990c461e2c396870f17993c7e2c985971e3e421c08b8ba90a5542ae2cb85991fca103c87b5087a152421c311831106a142a63118e88a13f164c2cb8117175214c278fcbd7210e3d24304900321ee235c78f909f215603f42de862302a604849fe88611f6e42a2339c5bd0b8a19ca7dbc78b0f32590c7db509f8c12182c25f84c11eea590c77a5087a10e3c7c84f90ab80723eba84fd087213e2f5a854c3ed1ee9427e78f81e90f320ccc304860b0c0e1e2c31181531752400c7ea902f293609447d78fd729761ca4798964321ee12fc7ba508783d21e64199860b0c1241fc2de86070c463ebc1378bd702a605ac7748035046220543f290871faa01dc025828704993ba62cb85991dd2103c76850878b2e1664203507f8b2e166482d840f1f8d41ee138956ca0eb09641388ed09f5f165c2cc8fae9f4b450c7d290fa9ec712dc25790ce9eaf39a42b28e7a9e4f202406a8f238be2234e01e9534901309ac06a435186a23d8a2e4c5f104d637c21a8c0d51e3217c483f907b1ed20d447a08f8908623c8c2198f3505563d5c01e96ba86a33c6410e907f20f63da479380d51e3e17c41ec880910c617247a3843706a23cd22e4d07f1e3e3da479383d90b92507c46993db0d1618a433090750eaa3cd421d8f56a10316542cc80a5085141fe326864f1e823e24791507ba0f63cc47a6507b9e3203543ce878b0b2a41ec79a843b1eae10c47a08537086e1a647a3868b1cad41ee2f8803d07d6219440b826b056208ba83ac5c91012507c43186610d960f9a793c5970b2a1a9c3548f4d1e523c9a833c2791226564441d504f91b618a2824c59922e644f488c90f70d16411e2208e3ca08705aca4e503f844217ac9f15039a26214dc8b950258ac615a47435021ab22) (ReplayFast.packedGroup 6 0x1a641f9914922ce44948ce868b0882136c73943f387fa1e743c586230d320fcc2cb85992092136c29b8e37082644521fec5970b2a0ff426d8e4c87fb1e743c586230d32164c2ca9173227a1a2c2ce8ea281a7034c08e843b22fe10c488f8f3122c214dc1ed83f30862447c21b8fa482e3192c3269081223d047631183fd06a23cbc069817102391a2626d964c82e305c41ed44ad8372028c15b959882e31e64311878b0e5a17bc2568fa323164584839803d04de1a248a1817128c11a2633985930b3210e48bf8f631e6e3ac40798efc895b165c2ca84ad0d121c3c83584db085a10e4726905f0a6e41e2344c5930b2e394c72f85031c9512b63ce878b0b26165c2cc86230d3212b43878e531cbe572426d913c895b1e743c586230d32165c835908520ca136c3458e5087fb04742f7883100760fb4432881707fa12b47a4868901fa3e74466826f20d51a2641885ef193d12b61fe811d106217bc64f80f9095a18be07e80fb207512b62cb85950d6e12b2316c15300ba02321fec11d1062034c2f7803b07da219440b862d07fa3e8a316c8310b26165c28ece430a16391a222c15902ae3b7208ec11d01a6165c2ca851d21961adc2568f8701f220c42f88039088a433c0ac90568a3b04741ed80d3219e136c4188f78888b09acb2a411d81a6433c1ed862306a23cbc86584db219e1e2c2cb87990c461cb482b870f1ca5034e0698445023a4382248c039280208c208ec0d3088a04747c385f1092220c401c8f31219603f42c9859718525952248c6730c460d4446b88e31dc511163018623088a1126b228350888b045c45b411d81a6047413782791f0e590c76540d387b63cc40698445106200ec22485ef07da21749ed867304ea18b434691728893034c798906a888b17bc2c985970c460d447978f9d20d600f413782312ca6598c3808ef902d614b2069c0d307b617bc2228251089220c401d83ed10ca205c1188fb4889317bc2c985970c460d447da803d0462594c40a87010fca14b40a9816b2d223c32222c0d307b617bc3c5859703b61654311844506a20c4c1888fb5210a0f44825803d04de32bc35881010462594c19e882c888b034c2f7883100760fb443288171f6a0ff61358230833b1ebcaf640d381a609d408ec26b1ef9034e1ed85ef0ce6188c069811d06a200ec1f68ebf10b904762f79539023a00dc46b8eca82e321749ed8b42823b17bc33983ed10ca21743f393db0c5e1c04a4e88d702a65a4476540d387b6188c41884b706a2034c2c98595006e00f47658fa9208606ec47a40d38bde0f5c33980d3023a1f340b888d1043a088c42441718bde19cc24886b107fa013c1888ed71eee410c3809652823b216c1f540d38bde192c32690811f26594c11887012cc6410c777409b87b60f5c339862301360d447b78f2f043a17c47f280d3023a3f1c13783111f861ac40b88fd11eba08c47fd880d1e4623420b8c62301363dbc1a88f2f1fca034c08e8fc704de1e743c58595086210dc21d96431fb63f8434c8fef1ff60a0c29b868b199d047680084bd097236f47e840d381a63dbc2f88fc704de04747e88f5d2a6d04763118f6f1f8e09bc3ce878b086e590c7f086991ff60a0c3458cc881a7034c7f586231ede17c41ed878b0f3240043948fc704de1c24b298fd11f6e0a0c665409b823a400441884451fa23d742f783ed10ca1fc477a80d31fd6164c2ca8c9f0246054c0cc809b293a23d47f7409b823a026c800411d906211147e88f5d0bde0fb443088f102e23f9477a80d31fd61a9c64f86d102a636b204dc83107b611147e88f5d0bde0fb442f941f10ca1fc442d888d10ce05c47f28ef51d66162428e8fdb0a6e126424e85c70d5a106c20a809b1ff6201408e819d08921a243a986608a3b20c40b88fe5088a3f447ae83db0bde0fb442d885f283e0f5c3398f89085a42047df8fe11ff6192c81f868b0cc21ac43ad8fc3061e3f2a222c11701a63fac45b80d321523faa0b8c83101a63fac80d8fd10bde3d7480d8fd10b2e164c2948f3129321c0480086a529c1034e1ed81e903b6188c28080d31fa2111408b88310e4e3b440b88157178511162cb859906a23cbc2188fe51fb6136c71b8441086e3f82069c3db0ce6188c2f78f5d01a60d447b7821d088a3cbc7f2444587ae136c25883ed10b61f344468da911a21a9c358900106223f0a069cf5d0bde0f6c75983d70ce6164c2cb85890b3220c41f6885b10ca21843e6888d0fe223c44558c431dea3c6c7f284db093612645288e371c9e0ff4355873901a6015422281591f8d111608e851d0e1a06040fc81d10fb6236446184450b493c6e2cb859507c6515c7988f1a9deb165c2ca80fd01f63f947948fc298873d741ed85ef10620fb443287f110b61f3433985930b2e165477a8e4d1c9e0ff42ae800d0096013c621811d1da2031c060815301193bd67ae83db0bde20c41f6886111e2136c77a8fe49ebb00f47b74f2580020fb277ac5970b2a188c1f194571e5e3cc47e18ef506a13c6e7e18ef59f9a40026dec43b1fdd1c9e02188310a021e2c3cc86232a9e1c9c72590010e0e3faa418c8311e623bd401c85f11b7a12fc835826f2a6936f64188f311dea00e42f88dbd0b26165c86584b5219e415c13782311e36203c9ed85f10ce618ba418cdbd022e165c2ca883121ce130486583e328ae))))) (q (q (q (ReplayFast.packedGroup 6 0x138a13bc1390fee24140af8277215155fe9928d46aad755ac6a0557d83fe07ec56b544da89a168aab6c30b063555ae5a982c91b3555a656482c91835559e02f845eaac30b2c1718b00aab30b2c1718af2aaab1fa407555518ae616caaa6c7970f121ca2888c18d22220dba6eec34906763772aa4c569070e44020a4c149095547de8fb827704d6472aaa2c1390651537e0fc837d29bd4ade2a9854d031e52328fbd2b704d247daa7fc7b529fe22d2a9bc7af107153d6a7a8bdeaa6b213c45a483983fe20e2a96c7b30b4d45a690a82a3242141e61b98cf6a09315d42a948398656145441c4ce1a092344a63dcc7b22d241e468982cd19c143be8778d1eaa17542c16582e11721542e5dd82c717315426b0c8072a9e700f41f654e7a28a539ca2054e98dd60d0c38b54e78f125386aeb9266a9af144428a8d34a9a3043c0f7519381ba02840528be72326117aa5bc5d30ba257baa53c4d90a61527630783fea93306540c684aaa8ff03a40af546b829e0cd2a2ec64d0659515e01e8230a8ab007c0465441a1b6461468f90dba1b650de17182cb15f150ae1e9848aa84b00f4b5846638cc62042855d16d21554f369e680ea9b57183c6d550aba156347aa11c1f7070e245263dd16918f5506e3c495d6a81f54fc6a441aba0f2347a0d4c1a9038606aaa00c039045d31ee83c8c7aa7cb549c7ae53e382fe53129efc1c903494f3e2b48f5d289a06aa896d199225a31ec57682cf19c14ede00083ea847f183c02b881d047d49861539260a76706349e0436186c20c6a99cc7b127654c966d082c916b14c8e99c93250d1a4c8a8e0c27304b647029d9c1fd2a5946966d182c916b545b68d2916c835f02840d752bb80b613fa8ccd19905c60b2c16e8acea4d745a48a25267a4ce0b841658d68a4d349a466182c51b0149a616582dd190d45a68b482e105ba32a2933cd81058e382292dc19506e54836034824aa2d345a466151d3a39e097492d51c3a5920a9c93551b1854e470a8d6d5c5235544563d881fd222946ae95c82a724d1469e1e482c10e2d469617182e1164d46863758ea2a333466456c82c515fd466616482db191d465e55b82c91731464e03384ef0819461659d82c91b0145fe7d595d8a2ef1b2c39a8fcca2df1ed4af6516dacf22cbc1638afea2d30b641628d7296df2dbc74851678a2a0672883c7910f12441a8b1d3950d1a4e5a8a8c6eb0272514a8a7d1d701d24aea8a5c7af03fe14542d34f5980263d628a2d1311a3d06be0d780cc96d32dec1688b68a1f7081487d445188a201a420551318f1243bcaeb90daa07f005481f4605811a010c302824f061e0cca896cc7705d22b9a895c5232b69449e69083491a0d4456195963507912df619e8b7c90df03a4b59481d903a21bca14510583fa4412888c10b03dd436e86d8ae6a21753b42d351078afe1db2882c51521f54406a689441116943ee3da9569116943be68382d519b143b60278074a1d31ceca3e50db85ae336286bc47b01ed42c601280cca15742ac16b82d515c942ae66b82eb15bd066e0cd85a6a1531bac38b4075806e01d284ac1950aa9421e02f9486a1031f3c489507f88d634a283ccd0705ce31da03ac07520cf5154489506583120dba824c2d319c140fe00e808ca077017c205501988a2332a7facd491a023fd41bd94db1a2523de3c8878911ed40461688d1e9feb301cb008d4889271304249432d8bee0cb240dc6b1103537467988dd09fdf1434b4c4feb83fe51aa7f0c5f528451aae2ac86aa8d9b17cc366483b8bd620ea751c7a51d453f762fa96629faf17f4b19444b88d6112a7e8c1f92bfd3f363d495b29e371424a154f0d9e363c324bac1f912e92946a5b8a50823b142408e4fcb807208c27e3c5ef29d13b061de8ec09f8717d49f54fbf8bd650927dbc3a32cf93ebe1dc8fdc9f571454aed4fa58ac253ca7cac58b27652dde3d78b769d6709ec7594c438296310a3eac0350fa93de629196289eeb0e04b054f638e8658227afc20d2b993d760fc95589e6f15e4a854f2384265522491c57b2a89243e1ea892291ff0884487421d843a23fa45ac7b51169235e23b88d6879f1ef41e7409b81363fd278dc2cf059226924d5c9ab058e0b344d249ab93560b144df4f0d92560b144964ef58032006ca594eef8bde244a76fd1e704ce09d48e94ed18bf20fb275fc6ff2b6d3ace2ff872329713ac630886130f413a8e2878ede86531bac1944e9f8aee554259bce55166e11ac71c4e7383161542728c20d0b6936f63cb87910d8a52ca6d6c5d90ba219026d4c0670811333e3298428999718642054cc98f3e1e5c2cb814d09fa32be03181ee9887090c19a443f887e08b480582ab21b92f9e2cc80dd03dd2f7e0fe815c92eb15742d1497392e625d42f34b6f8e0257aa1fec50907f92a5e45d8890950f2a1c2858a969687162c2c78e9e94a32f7c5f38bdf0a0e3a7a47ac3a528cd238e33e85e691af15cc20f88cdab5616e40e981d70aa6226e3c88460909308643e485b6905b1ae437248058f121e443b64753841e2dbcb0785952b511ce63e194588e4f081c04480bb015e57ba386cd310d96350a356c4b5099a132c8738f3121951aae28189252afe1682209c1f72ac10ff63d795e287e71aa417b411d8f5e07fc44d95fc81a7047479883db0876034c218879d0f16165c2cc8623086e) (ReplayFast.packedGroup 6 0x11364f089e30bcd112e24386230d39047608e8ae6882307fc68194ad16bd0c6639b88b5027b1ba4599411d8e1a2e1c5548aeb03fe2b7c12891310c0a19b4670867b19b603442358d03118e230c482887d089a0474b26813d16be0b4c674411d95522bac0ff913119c219ec66d846b1a06230c3d7866d0a2a112c20880d10b1618143c887972d6a0c641a48cd713860ee4a599609026e07740a787db1a1a047424685392cd50c663cb96b515522bac0ff913119c219ec66d846b1a06231c41b85150f5e18143c883fd05a643ec4da95eb19ca0dd4a59960905fe1b6c09b8319022e442a1fec7972d6a07fc68188c7120a1e444e194b32c120bfc0a78d0d023a0ff4246967295532dec5544b8799c6345241cc6db0edd04f60ff8d03118e14543d789b51366334ca598839027a08fa5c2cd0b2d9e33a25bfcbfd05a62fda5afc5150f5e563a577d60929652b963c4839113be074c1e849df8cee1e441b7837104520c0c14d802929651c363c494650e3244c43c49445079a07c41ba870d1a8e2bbc5c48d351a86302433d81191a5611ac1c88ae48e1b1e241e68375288a07c44ef8b871a62301408c8391074633fc6a2817f0e6e1e9438681a58ad606924efc789079a0dd438c87af13be2e145af8cb107220e8c5bf95271715277e3c483cd06ea0f044ef8c031f6e0e446058bfb0d965ae24efc7af0f120f341ba913113be535e2b38119196223143fe81a8a7cb0bec19949df86ea34cc574867b07220e8c6928cfb1a6e11ac9f247198e322e24a6b8d428e331c644ef8d30ada734ccb678cf0ada333d469b96cf827253b2b66c6790c895b2e127827cad9305d4a4a96c7828a14a20a0c20f0f3e1e443ce8789292e093c030814103de05bc0bd811703455b163749636ad87177c340559f8f221e24acf56c183ba0dcab5ec1ff1d455aee6778ced2bfe33d286dc7892bae436ab5cc7371f995ade0c4839705f60dbab5ac22504520cc2b59c6552b894f7e9ef815cad631e443c483ad0edd226628995fd09ae226444e56afac6e1cdc1c089110ebd5a9e2c78fa50e6a5a96458891aab7715ac99bcf75070205fcadd5327a64e4cd42d49336ad43215440094ccad3f1844320569985aa2fdab49ccdd05aa342ab46c2ff2825238e33f88e2ad1705fc40356878a665012b41c30306dd5a063d286cb0e2559fe1a483d31a2553de2c094f6acfb1e7c3ce81030269578e10c9446a257144c68d4f23a25640ec791477190a61dc41ba83c8827b241409e86c72bc559ee0228134ace71b1c362566b8aaa343a376c7890f2e1bb2b32c4fb09ee0534205565387c60f7c27b564dad5259aaaf0c22907c61b0c2f3558f90725784ac790a8ac6b0e8c1e649df8e32535c5c249dd93ba277c2f349cd93a6275c2f349cb939627342f3560985fe0ccaae6c33d21511de62b985b88ddb1b64394413d8dda04f43c88797113e20dc3bc55ad85fe548aa76c51103fe0464a768cb0a9cf4f2c27e477989c656b424682f30d891c66289850f170d1c5638c87790e29479e1c88c72925f24bc49685e69dbf3b7c13991e685b30b646bb52f7acfa0b1ca9251adac6a31e2671caef05a6338a575d5cd15d546ae97b91aa959b57bc1648d708c0b1814a7391ad159a594cb04964d05a65994573564d88ce573c6374acd8c0a341cb2694e70c0a46b4683967308ce573c56651adacf6539c8d6967f2cf60b1c3029524acff59eca7391ad2cf61814b3ed52505922c9ab3dc6052c12539cb3d9665acca31dab3dc6052cf3341c66c82d315cd59ceb329648a35b173424391ad2b8a4bdab32c63b2c31598e07181eeacbb15e42a9565388ce5972a92cd6905be2be2302cb6b0c0946b62e6848723591686a9285a0829313f40a484f6ac33121c34e551bab8a470a97fc55503ba13fa8e1d2ff238554563fe94de991b1cd40c081a58ebe546c0d242d99aea1b2c6b642c585b20b14b2942d99ae20b6464646058c0a5454b0c94e72cbb573cb245655870a0d2448a5585ab0a1d8297bc2a305624bda882c3492209594e1638cb2ac93592416c964d858a35a2b24cc87058e32a297fc2a305624bfab1accdf059a34428eec26b04a64772b19c733047208ea228c45120760a02b14c38718095866b0c94e70c76545434e56198c0a582e63b96099a0e581e1668cd88c0b506c30255158c0a121ca7354efaa2a53bab00c17f22a154360bf81392805478615191e08c0b1814a868b2715ce0b1c57c55ff83fe3a8c365877d1f9957be59682c715f92ac655582c715615436302950d05be0b246b455ed823206a2af5ccd7069244141ba837b070e33545fb818906de0bcc17d954519a554363028cd905a6341a2bec57d2a19336e68482d319b557a667282d31a2d2dee5bd82d31701573668882d319bd530eb4b87128c0b539cae6863b0b961e243cb83cd288a0a1c13f81d500ba1812681c5150f5e169a63ac4830d392b9669a8d030ace05fca6185a095bf31d45668adf05b20b1457b4adf95ca0b3456f4acd98ea2b3456782c715a131d663a82db2bb70b941678cd698eb31d416f82c919095736ad995cd2bb145a608c86cb22d1576657c82c515a55736ad982c92b930b6c6434337829e0cdaadbc4830432543aad9cc772b532b9c1678cd8aae30e84ab85591a4a209ac9084b6b8f1251625b4cb6905ba0b2c5b5558b827a)) (q (ReplayFast.packedGroup 6 0x33dcb4588a2828f0c6408e844b2a7e051a194c39906d9051e5c3867b0c0a2ba428987710232051c19487b10fea1b6c40285570ff60dd41bc836d15c60b4c66a47fb83e62ccc1e447f58cf219dc302892f0ff60b4c4d9432983e6335c6848ce90772035c2c8813902ba1fcc41a87db065205ec0bf82f31db233da3b8cb7f157d051e3cb96b515d2144c30287910f1207cc08c87f50f621fec36d960905fe04dc0a781470d8a2f7c25387f70aea1dc23fdc6790cee181449794b305a626d23fac7910f2e270ca5986db2c120bfc09b814f0d8a0574686848d13a90c6608e844b170e18143c8866d0f2e0c641a496a919ae26fc4e18bfd1a16345c1dc94b3023215ac36587a52c1207740a78d0d0dd25a9c44c8d0f091a15cc2a843198f221814225811d170e19dc33d866d0f2e0c645bf8bfd17ee30044c289831816300c55f83b30f6207f406b85912966144cb1395c513a22fe409c86eb0ff65a0218cc7910c0a112c08e8b870cee19e433d81f30632278c895962b0aae57143fa8375075e2e2c68b8d3719ea1ec41e4811917f52e2e0f98b8b0232342c66e8d25139633b41d9891501ae1644181813910aa0dcc0bd81d0971707cc5c58d0b19da24545fdc13929e9278e5788ae90a2604645c543198cf219dc08e86050f2e5ad44f18217225658acb1384890aae571418c844d13a358240a7852e863319e433b87970632046468589cb070e582409b81e52a7a4ce218cc1f30cf219dc3c8879713a2272c18c960905fe5b024e8c7a503e61e5c4e843199a160c6467d96a11229278e3cb96b503e618145788ae90f4a144c08c89d18d962dec7f789c31a1a2744a5947fb921224040e888352c6e05ec1948bfb05e60dca3fac6790cf619dc3fa81191a16272c69b838706da1fea3fac6790cee278c68b844d19ea0db409c8d0517be1fd4a6649e383e619ec4f1836d17160c643fd4b8b8f4a07cc5c547fb83e6342c66e8d2519da33ec1d9891501ae164409c817f0ff52e2e3658b7b0e1a33a2574cd0b19ba0b4c5744af1abd22bc21b6c6770f220c0c1b64b87a262344c6708c072cfe34cc5768513281e2dee08c81fd070e15ac48a8b3390a621543fb880127bd0cae4dd89bd296505f6375813907721e940f988350fb62354195832902fa58ca4f1c6790cee272c36586790cee11344f087a50e1b04e437594c288970f4c08ecb83023a348209ec1d509f50476386811d2262181409e844b1a82344466f89e3018230124f1c67b1a4e035c0fe83490766274c4eb94b30db619ec69385910e3234c408c89e319de04e40ae87f3106a1f6c194817b02fe0bcc76c8cfe93c7274c4eb94b30f2e0bfcb048dbd282604dc2468d3902ba2756a0895fc88970474060813d0e1a1814225964d13aa2ccc3d787910f122dec2f286db07fa278a5c2c3032b012dee33c86771396278409c94ed130a260ca594b338f5e44c4b698c0693ab1ebc5c28bfc889744c430287972d6a112c4ea87910f12278c1ba8b7b107219e433b89cb29662614a6789bc93c70d2428a87af116a440442a85571196277c36d880493bf19e433b89cb296632c44c249d586921e5c3d79131180e34cca6794ed1a0204dc9f2444b8a2a1ebc3c887971a26270c5fe94b30db60bfc362848d1a1632c44639413113e57f468643fd86ea1dba09ec70d226218143368797027a350468889d313ae351433d87b1069207f4a598d270b22112c1fe8cff06f60f2442796370dd61ba46778d3913a3053cb04444b8b221a9468881fd06921ec41d98d4519be27444ea866d180a0e1c1e4885310aa213c41b8905104a112c67781390dd644541948faf2c6e235411c817d0e6608ec36487190e25112e06b87910cda1e5c17f9609066204dc0ee82351f5e0b0c0bf828906e633fa0a5c3330662052c125435bac1207540f2814701ee02cc9e0413d8e1a44c4302866d166604f4b26835b07fa348c0ff844b06323a8c3758ce906f6339a225c7af0b165aecaff86eb1a1633ecb1b953487fb06241cb89de86b714543d781ff13c60a665c38ea30dd633a4aa48bf8827b44c43868b330f5e07fc2c586050f2219b43cb844b2d6e04f41a496b51386345c6858cf72966159417f8f952826230cb628d0c827b44c43868b330cee1e4422596b7053219e428a86050cda1e5cb058c43027a0d6c22682ff282614b4973966926090d6e33d851503fe0c6436585651d463e5437488c7120a1c54311869d08ce0ff42998ccb06f63afc67e43199a160dec67d413d8a2a1ebc2c58b8b05fe504c296906d25ce4c1418c8d171a0a34ec45a835b02790c663d7858b2bfe342c67d83191a59112e898870d166619ec28a87af03fe162c30287910cda1e5c22583492d6a335c4e18d0b1a122ff41dc94b301ae32c417f960911860cc409b81dd104a08d43ed82c302fe0a2483c444ba2621c34599851503fe04743028cdb06ea2dec2258d1718163414a678d3688972e1c36585651f2a231c482844b0e29336e33c86770a2a1e443cb8b8b05fe5824a0981dd0a5a4c445af83ae9717272caff844c970f342caa48c0296f719dc3c882fb06db277c1b6819105352d7eae28372966714540ff87910f12344c6a48d3306925524aff8ea3180e0dd47fa86eb2d6e33c2554c1e501ed278eb688c0a93c326e44db94b284ef15a413b88c70b451c363c495d70239) (q (ReplayFast.packedGroup 6 0x27544ebc2c9058e2c9a4ead525023924c62898b7a84ef0474302827722da19ec4eb89e112620b7c6b589eb13da52cc4ea8acd0f5e14544f188c50ffa1b6c1948d5b2d622014607855729bd27564f589ed158524c64f0811d04ee275c8b686050f221e244998af7126252cc1a48ac72bde145436d832915ea0ddc4ea4ac7926224cc56149e1823a09dc4eb916d05920b1c4f08b2d0c0a25044a18ac3a9661b6c88349e18c0a047416382c9128245b44a194b30db60ca458d89e12d622b0a4f0c17f06fa1bb459549d793ae2c0416f8d7493af0b241638b3093970f4c42249698a262cd249ed5c915f124e62898e4692371e241e6484584ee05f2364c58b21d225d213bc7892c6905f613b878902fa1b24aeb867b023a0b241dc86050f1219b43cb8b5712a625445a087a529661644a328ae5158e511459081d52c061cdcb04884516261bac48d46c982fa26a43c495d72ad505f608e827705921e240be95d70f125194562417d84ee26a43c495d70a2a1ebc0ff811d059218143c489cb15ca05f41a1944503aa1abc58c8b050ad257ccb0146af8f2e582419996b529660bcc4ae893f1eea15a4af9417d8c0a2b9433d811d059219b44b489d7169614543d781ff0b160ee42b485a3118e230c41b89051086580c49c893d160a2c7c375954501ae235438986af0d9205f24e5c11d05921e245ad85690b460f3446183911086580c59149c38aba0604a01415f80da057a4dcc3e32c2e2a4a13bc7892c6a09da208d203054e483a13bc7892bae26a408e86050f121e5c13b8343288a07541058411181a55a44c4898715dd10463c483cd06ea51140ea81d303e2181420889b91aaa35643d7851515ca2afc0bf8d4c937319dc1ba879f0f221e743c487972d6a0ccc19a94972bc25824a5983e10aaa27e48b389fa88230dd46cd8da30f5e14541c88abf02fe358a13bc9a9023a1e244e5827713721044ab88c18882319ecab88ac1181a270c2088c1293bf58dc46142779396047430287890cda07cc4ef867b15ca09dc57e8d9f1b0e35546b087a50e6e164406883b72c0109de0f9858b0f5e145413b83cd06ea27845818af315ea15a439b83b70dd651f42d149e18a2a1ebc0f989e102fe2afc6ac84111b192afe2b4944d1fa127866a68d5f082311ac20842778a2a1ebc0f989e1159e2c0c13b8af293c30b6c6488c891902320c2b480d1076e54324efc1f31b36368c8968aff1aae1ebc28a85690272168c46384110fee51fa4e5c789139626e44ebd57113ad272e0cc89cb13af18143c48797288a5ad40ea96091dea52cc01480cc939707cc08e87891b36368c3d785150ad2168c1e68391118a54546b149c395820b6c5f749b9a8ca306a4b4c7af12d126a6341811d21b6499a4b4c51503fe159c08c8cb129da23140e487fd03451fee1c181190ac21fea497d6970e2d1c363d281f30a260464365870c916b22d415982a525d122d697282a72625228e1539262906b0ac415192128ee30e5c393c30320c91bb608c94c4889b25a41a18a0488971e5c6219413029e332caf084fe85ff14445c1411d8c0a04748a282ff0c7e19e433b86ed065727244e285e685ff56cc3c495d72c1505060448143291104768a28679023a050410988a32c160bfcb1584890112538c0f280db01b205bc08b81bb026254fcb6586790cee18143cb96b52b5a548c17e89cb089a0bcc17d89c3130a26f40fb95ba85ff228cb3c429989064fb20a0cd211a3620d408e82ff1146346c302814113a6275c5758d11235a022414c877118090a663cb86770cf22734ad68cef067a1bac3d881f7028e35141948cff06f20f2442989052b9a188c1434141823a0bfc4518d1b1a0e0a6419e83c3028204bc19589b9136e2afc39389de828308143d78797089656b45fc8abf13be159c6588089118a1ff40a0827c8feb04a40b7444b8cf219dc30287970fea27844d4820f0112050cb5a952302de52cc17d8117130a4f8c4de4299823a0bfc4518d1b1a0e081414c812f0656112c2f185e5116a1c9c55f86eb1d462b8457848b581822b7a225c11d025e228c17f86790cee18143fa89a901125b221fed6c702e90cae09782070cf219dc3028797028656b40b787f5011226a214cc6051a0e08143d787910f120cac14c88b508961b6c1fe87910f1224ba1fec3fd2201277e66982cd18e1112e33c86770c0a1fd44d48089089626d6112827c889727843d789df2966231c9df8905089526ce31195cc935326a42f389ab136526a64da82cd135122d633c8677089a302c2b3910106ea0de41b68d04865718143cb81432d6a56b419989df29660bec46789850656215c1bc88b495c31b6cb584abf99a60b4c57049e3840611ac2d349d5a20224be2ab876c91472dac08e489984d2476a41ac50f1a390bfe08e91310f1227644ed8d471a8234cca2c8c7b19c22bb417f8c070ee304bc39342ff8112083c3c494591a26081428787af0f2e32c42b388c7118a24143fe82ff19e20504225d58d2b990bfe0a1952302de0bec08b94cd1a01047608e8b82828f07dc1c3891505825a0208ecd21023a051c78191310f120bfc67094f715d90c662eb85dd0d010bfe1d09468828f112c08e86050f221e5c5c3867b0632051c1a496a92d6a335c4e18bfd1a1252cc1dc80d703e6164436d82ff2c12504c362813703ba34342468ed92bfa) (ReplayFast.packedGroup 6 0x4ad47ee87d495873afc4f54abb8bfe5a7a55bc6012d3d2aa65548be8956b195415c4ab19b620b546a84aaf973e0b545c64987930e30f2554cbbd05aa2e6a552cbb105aa2e4a523cbe517720b545cb4a39a56a4e5c9af8a358bee5092517c3ab0db652a250bd65329cd28060ea8aa893db00f478449eb94a245fc5b7498f931e382a4f3c5091af9275e2848e028503184430d828093a330ec7148e31135307e49e7498f85aa360a4c3cc1d05aa31aa49ec79f0f221e743c48eb12d3e173434040758bea01d2480c5d92d8510963cf87910f3a1e2421248b59d5238ac16a8d9c908b1e7c3ce86ed8142027c0f7418780c6102a0bec18702fa1bb43c4945915bd20e649e82c92bb11fee8f091d48feb195414d46ed830e1e24aeb8605ac920472194c0a903dd061e0be8187023a1e24a2c832922d91096a4b824e86db04fc3fa802e865318140c3817d01125a7c143418782fa04740c3878928b24bda13bc6790cf61e5c791418782fa061c10986770cf219ec3c49459023a18143c8866d0f2e571404484892c56589c07b85570a46079413b96b5066605bc17982fb062256b408b830d025e179c45a876f06520db45214329823a181416383c506521bb499b8a0086db291c5178a351466263c50b87a50d96164437496ae84ef19e40c3848902fa084c044827701ed061e0be8187023a1e24a2c95250f1251644eb811c830f18141b6817c830b081c09794a30382021c0408185030e00bc114831486db19dc33c867b0f2e02241b6952302820a1c62181432bc2521c27f852886db19e4243808929c609de06d96ca82fb047413b817d17260b1c5d842778f12575c13b435b83a6560a0bec17d023a1e24a70827686130bec76c82d983ba0cca0bec17d023a0b6416382770f12575c705419d9f56397a0bec19d023a0b64163817d06b619dc08e85332a350b16012813482fb05f4a9f8276833b05f4adb884482fb09dc3c495d7023a0b641638e0d02fa047416c82c704ee18140ce867709125714b1383b90f1252bc28087a50cf61e443368797186a30cc4c6898f0d961644a5989d118460d0c375871312022354b1b873518560c2461b419d823a06741bf837505b20b1c0be82770c0a03044c6898f18560db4a59419d82fa047416c82c704ee06740608c35187245dc61b419d858a047416c82c706b609dc3c884252a3e06741aa828b0a664bac3f9c0c1075d0d6e28a85131c35067629a811d058e18143c8835b033a52cc1848de0858b09dc0be811d05b20b1c30282c50182161a162c6770f2215ec61a898d131e30e436594b313aa30acae2830882fb09dc3c495d704ee05f4b1385012c5607cc33d811d05b20b1c1dc86050f2e0b145238a451c2a387ca59859101ae04644e88dbf068604e40ae87f30fb606042b98e2686130c0c92d42c5823a0b641638605058a07cc13b817d2c56155c41c86772b8a15cc18487fb0cee57140cc811d05b20b1c3028ef50dca52cc0158a31026a45a23fdc7a503e628e451981190d963232184d6270f2e0c246f187fb0e1b0d0c3864839abea580a3fdc9d11b4d06761f183e11472425450b417d8c0a047416c82c702fa0b140ce435b844e08a451b925b14290b1633b867906ea0df41c48a47148a379c1b685e6833b09dc243817d03e6047416c82c70c0a1e5c0ce8e2d147628f41628e1b0f4a15ac36594b302323234712835b0e1a3fbc6dc8e2309425a1a1adca3d14760d0c1ad8db8833b19dc08e82c70c0a1e4428a87fb146228cc70f94b313c2378c0ce83031c3206545af47fb8a2a1ebca6b42d985b226a46c047158a2a0d24aa442d984ee506c16c8d82865327a44f394b285b309dc16c83288ddb261c4c494b28653030460842d985b209dc243869d0c4654fc6bf81f3023a1e443c487af0a2a0ca41a48383079244044298557120a1db43638714865318143c8878913d627b4a598d6d06520dd441c43298c0a27b44f594b30dda05fc1948d5a85b3360c3fd8277023a0b64b158f030aae15cc60f8c0f182a305c3d281fd070a595436587351e850b666bf8d850ff6047430282d906920e14aff8d7a85b31e444f589ed05b235b460794b313aa1dc46ad49d58e6e0dfc7e647fb84ee04744ea8aa52c56589c28085570ae62abc6bb8d951b321ec41a487fa955f07cc1c48aaf1ada363cb2a818129f62152557c7a503e604643658931191a35ba184c5e50bc6122410b86790f220c0c184837303be064407b93c10c8a1a72552cd711b3e3644498c349126127566c2811d03e61ebc28a85690b46233c42b9655118a1ff41c495ed1ad909de08e878904ee272cb1a89d504ee047416482cb156e272c55d9571154a2abc1e98ab4955f09dc08e89d505920b2c55b8605139627845728aae93c315a4b0188471002537a4eac277023a272c4ea83d3172d2756302811d15560b8c5cc89cb0f1258d45ce89d52ae22d824eac67b172a11ac2b48f5d118a1ff4a6f8ae5171d272e55882c905be2e4213bc9d507a627544e5811d13c20b244d4957f04ee55c4565427784ee27544e5811d13c20b245ae89a92afe04741648b550cf6570c5614761a7861d82561c11d0c0a0b245aa8f5d1186210cb018ae5164927864d4827713aa272cabf8b0107a618146d2811d1b3a2784ab88c1c93c319ec6c5846b0ad23d744628ae50ffa537c6b249d5823a)))) (q (q (ReplayFast.packedGroup 6 0x2c9c566863b02be05f455887910ff20b0451783ab0572089c5a742c18cee1a5431d817d0c22188c55887910f1225a413b821327da16e42808557167e0b0456283b3970a112c2f186e485831ec41d9867b0f2219b40fb838705820cf449a893716162c3c58694b30b221ba436596a72d5e25624b4c62316b22cfc4b480cb158925a61c38a43067a2c224accb1116ae2c123fccab116791eae1ca956c88970ea4097831e85b31e443cb839504370bec16c836e83431e4410d415f83421e5c566863b0d2a1eac0af96b508962ad45c5415f8f562b3433b863b034205f4308862315621e444ac8b8512d2057c5bb430386060c5238bc6eb067a291a0afcb2d0ff2057c2898e0082bf5a540fd8db11c1a1bac09c87a50e2e057c9d847f985a61fe42898d7a8ff30b4c1a481fb1b0a354455d8c108f572ac45598acd0f561a5431d81a10c22188c558817d0f2e1fe4b5a844b169e2ad63c487972c120754556c52f27d91fe633b879112b22e144b487f9164d25a63c887890756555a3fcc1fd160e25a459f8b0915762b120afc235121209f43fc815e92b3008c9df893d04f91eae33d86770c7605f43088ab10f221e5c5988ab912b62c045a28959076607f4a598b850b22035c5178acb16ba0e1c3d58ab516261f6c42783c9108a2ab2589c1370272582458b4ab5830205fc5924943875623da22ac5fd28490f1602b949c84370ea455a8b84834305f43088ab1054209443cb84551886086c49e8943162618ec34a8677089614c44f58b2d03420f141ee8844834305f43c88349034228b45c2494395621e5c22a8c43127a086c3088b130c7619dc2258b55156605f45588791069206844a18b8496ab05f455887911572256c5c281a096272ac43cb845502fa2ade4ab8844927b00fc0464845ad6a02e4589421b88aa2adc298821b0897184431d86770cf6112a10dc455156e14c4a0982fb0f2e053cb5a817d1562255c49e867d2cea0ae41d4821b108a2c4e06489de956f2ac455b8ae888ab14cc0be86111562094457486830c7619ec5898b6b08aa2cb45aa8bb1067a0b4c5c64b1395622ba455b8aad96262ab4583c34906862c1a589cb3115720cec58b4ab78cf618ec341817d0c2209445b5845585421e44999927d065a1934327931f25ce029466795f9056e1152521c1f72a92291c3758b1293ff290c16989fe85831ec458c82c1156d2e460e985b897172e1ca59495192a2254ca594b8793e20b4c5164b8587520ae411396750e4e179a5bfc20d27d92dde5c98b6f85a62ec25a7c94729652c965928b57169d212642484390b752b364028ac795622b1a55dc6eb070e291a49cc939159a0bac55d493992722d4a5b5cab128f62d645b58e0705a635fa5b5c50f16d60b4c7004b6b8a1e35ea5accb390a1e2cd2596ce0b15ef0b4c6c14ae9958e20167fe8804959b38a41698d9a958f2cec59382d515f1246e48d8ac71c5e0b4c6d04ac7a772524a48dc91b16b12aee16b8d70956f1c5c85486e9161d263e5598bcb05ae2e4a1e2c3c5156524e657e82d51659246e9dc8b30833b054c8bf8939033906860be81a102a627ac2988ab1131e0adc1cf828702fa1a0c12882a10d2a18ec48d8abb01d247fc8e78ab723bd2aee9cb92b525ea2ade327832c9237251448d498f8342054c4f585311562263c1434aa59afe0b4c59c498f8f120f340be82b9044e094415086950c7659dc48d83c5878a03a451c491b8f222cf45938ac51672251c1a49549296628bc59f4455970a52921e3c69316ed068622a81a102a627ac2988ab104a205f415083c715d22b1c59d80e907890f1e0be83c7073e5a7c0a989eb0a622ac41b1891b131e0d246b482d7164d0f1e1e3828692372cec402cd8105a638221e3c17d2d3e0ae40518acd0f122aec0a989eb0a620f340a98363062e0bec1e34455956e0a1a0d0c17d03420e7c48d81a1956205f405c84390192122c22a846702a627ac57b8aa504fa0a1c311969f1576173c4028235044a0dd45588957043605f43cf879d0cda1e5c4ef8395084a2bbc00f81ef061605ec18d811703412a960a9853113d62a9257bcab112ae054c10d817d0172032424584550f3e1e7415c8af704fa0a1c1138acd005e019455d81ef06d20c5a5b1c7910f2e4bfa161c0d705852d7e226833d12c92d5e1ca8b8496ab0d0c1a48db09683044c4254b338ad2561241ec39505f620f2590c79f0f3a042ca68468183224eca30dc93d0d02186c13f4b1f8452043c9e04b1b8bb617843404b198f620f22480c3df12012bde3cf87910f3a0ae48888acc95e730e46f283811c592abe084813492030f844808aa981ba117a43cc35710f1291e3d891a6946b00d4a0a49d1974e0cf45dd49879bba36ea45ac5f521d90f168e791ff146a47b20d0c1a1078a27420d0c1a1116a291c3d693b1069236e20d0caa90f6654b446287fd0342261c55793b1220a308a578d27d266628d498b4aef80ca1092575c3df0f2e09f44ef806908492ba68b186930d224eaa1e3c3c71c12398c1a48bca9563030c0be4aa9840a07e40ff8b62954b0a1c1b1969e878f2a9455883430676382a1e2c3c5078e37745544aaf955e0cf45b149df98860bf21e3c3c70692291c5ee8beb175e162c2d386e913bd2b9623d893c95c7144c2868e4295c32f0c5e2850517992b3632a829e958f47d49af9395272e) (ReplayFast.packedGroup 6 0x2e0678180c10196551c85549c5938a27240174b7d80be023a5bbc7910f0a1a7a5b5c6390c661cf25b2c6350c761cf2069c0d301a92d7e109852716bb1f049f64b598f7e1a82092c5fd097e03f4b2b411f824a001408f4b5786f62fc230cc3df0c312bce5f98cb90702328a464c8c915e52d567308e07070e311a148c5591e3506461488190956f06ec55b4b4f8e824122393c7470e4d2d163de963496630d0caa24b2d8cea54aa3b8c7470ee115f63a0857c964b1bfca354b0d8c42483211dc3df27d1088e111823a956b017c95d4a87964a2ad472f85031ca525f601d8f0886832c344be8341068e36c24becdc70672382a30cc6190bcd14363d785a28a131424543897c8a1314244bc850d1501142628a850912e52ad6592850f15692c967238e4b0a12390a542ca85151e123c53d4a5d88d22972590c05f19952c5e6688ccd0a1a2dd2558ce1b186a157470c42e795620b9c6c082cd1c110b9e16882e71ad12c4e1f6856d117722ec42f48d38bfa234a0c8c19106e11b562fc803b09aa1b52588c3a328c5239e44188e70ccd2c3ea139330961b32a4662833d19292c2e6548cc506922dc2583c6df0a652c1626783ec960302749364af7aa661f7a577c4cf096e47ea36ac6d507d52bae11382b895cb04fca5f4ae3a436489425e921c95c303f425f8c9e959b12f4a274acb84e2095c96d4ac7806e513a55ccab909aa12fc9964ab9a636130498a4ab7808a2aba4a1c6a70da518162478119247d06860d095d115722adc4a1860495770b1c64449438c221e441d5894329521b7c3224ab9ac322adeae881a1018649aa2d0c1f90b412ad62828e4e9563321c65482d51985290e2998529028a13fa4ebce4f0a0e2f2247bc7910f121dbc47b86db296525ae6628cbd0a1e33020d0c0c3034205f43c4879712d524d62fb88e89237482c0aa927c91d300d44748230920304fc0bb46c38d864dc49bc84b326d11b0e36184b109924e92361d3ad097a4e72212c22912690686a9f87910f12030405980bf0342022407680f101e614ccb3e86df13ae1db45218229164224049e0428180761354a2741a1850202fc05980c10f221e243cb828704fa089457581a10c7e1b7c3b7876d073210e4219890106b62aa44ef8319084a246c00f820f026a55b20d0c225016602fca9f828715d608943cb85330a52083c1fe81a1025213fc1f1961301ee121c57242c18d860b02523c5f70461290e18a876b063528f62fa81788e6300dc77795330e61275e31f89d6946759345c04a2f83ee1c5a1fec3fd02dd2816b268b7d171127fe5708ae31c96141c72949e7a24e2e0a4f1d243097a48c20ced17f033a2f22226cb5f069211324ebc7890f2e1b7c394496b8dbe1caa4b4c41f08bd256eb5a8bd292b35ad40a7946b2c122d92464c8c906f60e1c61648c99bf60de463448459eba50b4aa947e98a021fa23d5c7ab063d2016365850f0aca52d23fcc46b1bfd015e02b82408ec315aca8143b38f4a1454a19415f8ec2554a075c3b302be1a74241815f0f122564a2c80eb156205f4422895313f60b4c51e47e9942e27aa228d3ad273616a49d743b382fa0ecc3c4827710090ece3c4817d04ee2b1a1b8c39506e103ae3c4817d04ee25a40af895b13c60ecc228896902be05f44ad89e30ff2080c1d987af0b4e23243f4896b13ae03aa4b5c67b01a2033c4f9884492d30ecc4b485150b36057c4b5895a92d3057c4ad867b13c61fe410183b30f5e169c46487e912d2275e036828692d3080c075896901a2033c6b5834917291146280867b0cf21e5c34e84512b6a279c16989d692d7140433d867902fa1e5c05c80c90d3a27ac4b58451142d25a610180eb12d203440678b9493c725640af8ab102fa251c422495982be2ac40be80b9019225641438023127925a628a87af0b4e550c46481cd2aa9256e0be895b0f1209da4accef10f2e277c4ac495b9562057c0be8797156e2566143827f00ba10924a8c8f90eb924d6590802e92530a1c13f8081049d2116143827f010210943cb884492371e7c3ce8aef29ca093a3fcc4670d390ece558878902fa09dc48d867902be1e5c3fc89ff07651abe9e685a487670a1c13f805d108a093a16cc791145e250ca59419b8f5e1ba4284819a8583044c255415f82fa1e240af8277873e0f320d0c14315dd057e0af817d15621e5c566863b0cee0684a8b95ad02865ad4a9182d904f652ccb3a82b907520eac186817502de14040f88213170e1e5cb5a94b312a2256c49487af0d5d0686566869502be2564b06866d02be2b344ac82770cf60b043c4869504262cb431d85b90aae068433b817d0c221e441d98c31170e36c45158e0d1bfe380470183b70dd652cc3d285910d965a9cb57893492b306841608acd0c7605f431187910f122dac4ac8a2f075652a43b982b90d8e155c11394b3140a28f44ff8a330dd6501a4acc17d159a18ec16081a11c1619ec3c8866d1c1a1e945c38e071b6228ac6ff858b13c60edc37594b311862354b1b8735126b37845ab8e0483430b04566863b02fa1e440d08a2f07560ae41138b8a8343057c566863b0d2a0b0457b820105a619dc0be86230f221e240d0821327da14046c28d510e2e0dd41c382b92cea304422587710dc906863088acd0c760b0457b82d302fa188c6c28b87034230445b58201070e1c5c6a842c19562)) (q (ReplayFast.packedGroup 6 0x239e2c7858b1b1115c630484350e0e1f34827447380de18047d691a90bd217ac2c8858d0b16011c21d8431232a44a43aa8cf510ee21cc43388bd110623942b8847327d6066407282a10556025480e406f91ce01bc2c8858b21be343c4408cc29a2b0ad49f04d0f90ce33d4686c433217920be2c7858b0e0e145c26684b31e6620bc86448e780de17ac86f8f8521a61d542c8858b0d220ac4473847099b722a44428cda99d316442c6858b0d2611c4440888910ce238420a85c30b9101c62c8858b0d1615b423890c91102221c3e688bd086a33ec85b84d3098a3cccb2790cc80df17ac037807119d133fe21e841f17e1335e2c8858b19ad33a62f485910b1633a46514cf18b1a163c7264ca386b20f9c2678fa697e316442c78e3680e317ac2f48071097a3404449821d90c20f9a001c86b0f9a21d442d841700060faa038c5eb00de155c2e785e90b22163c2c5821d086a025c03884d52816217444184710d1645c48c4910909ce12943ffc5731d05025e2c7858b09921c1c1f38f650a2d01c62e785e90b22162c03883e710ba220c04b421d8bd216442c6858b10d61f34442887510b611c41f5868b0006105c68140718b9e16442c58071012f11c434591711ec24624b27910880e3173c2f485910b1a2204441886710ba0fac0018417043a343c21991172c9e43aa037c5eb012e33c442d8bf110ce01bc7858cf508663bb2037c85d1106216c43385910b16328c67a847308e201bc2198f9080df01c403788d2843b10cc79f4071806e219440b87d90aae218445587f10bd21e040e581c70ef6163c2c58d0d09aa0874b0d88d30cbe01c436a8cff0a321ffa686c85b01ca219c67a8865102e3454b0e8d0d1e561f7c1508d13014a028c8094d1580e2234a689c1bb2b31343643288171a0933fe26a811e99e317a44898f0b1d9200f4a304bf190c222f45f88f0b1dfe133c67d4bf190b61f342e785e90b22163c01b8cff17e2132426784d522fa45947aa964f196a43f25f8c5e917e1328e7d980e919452fc60748bf0812f025c2f54c958b1a391204bc0970b9e17a42c8858f192a012c02f8cf107ce216c43087cd10ce223445e83f919ea340467d90f521d643f44178d0c99e3325402f804b012e173c2c8858f0992133c26a84bd1a26216c3e688671a1a0fe467a8d0f1f1633c487a4d1386b23e847d38f1719223e6a64ac097192a17a4689885b06b251841f3940b0062132478b808d02d63e82689c88d1a2612f46804d13812e219c67a8c950b9e17a46868041011a054c0b58d0f07ce344c4304d0f8992133c6874d13917a22ac2c7858b0a3233ec687d17d22be20bc88e4d0d812e16442c58d0d1e2e502c42e8883198533ee2c6858b19f5343604b869117f5341615587de812f17a47d9803d19fe328c1ac8bfb10b6219443388170f9a45c468680971a0a3d8204bc5d30ba216442c68041021200bc04b8417014a44ba686c5910b1e012c02f83f92211342612888d29a0b0b8c10e4cff897a341264ac0e50b9e16442c7858b1a12132426a84bd192a328c239888111061f3442e946100020fe47c58f171f36593c7d04c9581ca17a42c8858b19fe32541f54d0981ca17a45f84d0587da53246804d03a33610cc8974d018b1a163c353849699ff00f47d94bf18b22162c2398bf107cd2a5e0788be68adb16342c786a7097215b454b84968adb16342c58755097215b267ec0a5005d33c601e858d0b1633c41f7885b10c2219c45e8cf521d610cc87e8cfb8eaa15b2678c4cf09aa43f479c8c9182d62ada3f3c88d114917ae84487e7235e09d42f547e7992243943f3963f1e21330e34884708bd7330c7b385910b1646d434585eb08e2222c40b8fcb1f711f9e2c8858b19e242246618f6702aa222c3f380e904e601e267bc09f014a118267ac5910b1a193420a4cf181d211ca21ac5910b1e10d2677c8ab0a3133a642e888319b5339e1378fca99c75324670c58d0b1e03f424c4cdd90ce22e2661cc9121ca330c71991ae99af1a2c2384cc3998644d466b88810b22162c66dc69308e1335e2c8858d10ce105432691b499a304240174ccf8b16164471d4cc3992210c48724cb5809e0fe2651c5910b160d6464acbf108e532467dc85fd0b22162c1ac8bfb10ba220c23982e305d250925fdc5910b162fea647c6b105ed32362a184ab094e1bdcada441b8c9a106a644c60b009a216cb5688192b7d321e10294fe990b0efc37a87a0985b01a46164c83842616d2640c3ad0ee930f631c86330bcd30de379872898674eec1274c2d8c42102a615c6fb09f90d961b295bc984717542e686448d7f17ecb2546bb8d7e1aec3d04c1d8dee1e8435f84fe982712e494d4c01897a4afa5fed23326ea12ec9b44bfb86b22fc42384bf9a7860d7a5fbc7a50e6e554c9e1875e97e3221442f4bef8d6a1acc3d04bdf8e6a157c3ae4bdd9d420dec6fb46f1a0e641bc0f746ef8de21bbc2f34bd38f8651925e5c2170f92511203dc7b3040611bc2d3407980f6000403c4bbd872e572a5ddc04729e12b662e585cf2cca0524255801f08152b3e5678c8f15b20b4c65a4acf97760bac16a8ace9777321416b8ad09773094c13392da974f14dc72b4b9f93922e6e16589f0823700e411893ff02352e362f18b8c972b03048554b8d8bca58bc0174b8b87c20f7421e4b898bae19025c2c6150c81) (q (ReplayFast.packedGroup 6 0x179a04bc42f0b1a162c04b8e548c0345ac25e84c10c0116ae22e845f0f2e079427f409790ee10bc04b806f0b1e162c37b888507c622fc4668ea1153616aa466c877012e119c46685791115233621788850b1e162c2738e4e917f163c2c5846708c211740ef84e71e6e3a82442c877012e10bc37b8467110e162c2bc8e609103119c443858f0b1615e475046f7885e163c2c58e4f012e22fc233806f085e21dc2c5888107be1bdc52c88848def119c04b8877117e220427683df105e17ac37b86cb085e01bc0e3858b0f22327452c8e5f188e37ac47185250d8a2f2417981192b7522fe233806f012e10bc43b858b07c622a427384a108ba296447148a98b1e162c727488b88ba117c3c89594910f15342a787912b4521de2c8858b085e38ea417c1952a511de62bc854c8def10bc314c58b1c8d16ae25088e2885f025c2c8858f085e20bc31485ab11ae399a314c4670dee16442c788d71ce916ae31487c108ce20bc7af8b5f085e025c28085910b1e1de40e981d503ae16ac10c85530a9e1e3c3c884a908c20ccc5e78c4d1c1e372419d8b7a8ef320bc31484670f821de2417c42f19e11bde3dd88868c5310bc2f586290ae616342c78e990afe3a043658e9a8c5310bc678809708ce23345f8842f8bd61484314846700de01c404b842f105e222c37b88a90b2221da454c46108ba075c20085b90f8a1902445c4670bd601bc03880970a4218a4217858d111520be23385eb00de01c404b85210c5210bc2c6882f0dee222e2b98544905f18440758644885f15fca8786f703ae20bc445842f08c1222e2c888898b1a38e2443c57517222d3a442c45d08c2139c20081df0e8a155243bc8771c7d22065b1845c8c53163431485731c891d163a287490bcd18a603885010a46148423395a70c511f9e33d84608c53392c2c884671c6a2f0c70083490c5201b4074951916691d662fd84b90eb2250a04bc58f0b221f9c20f8e370fce107c2c880971102148471f48818b22162c3f3841f1c75025e3f3841f199e1f9c20f80970b2238d441785eb0b2221de3658e40905f1eec3a0876c8fcf025c280858d19e21f9c3188523192a2f1c23395a700e217ac2c685451cb23814a888349188a04643c081c7039e1dec49747ff81ba118a3f3ccf10b1a162c2908e548def465426784d30c034364b228f5a812f16342c780971c9a16442c7858b0ae6107c7384097812e17ac2c68601012e18c62c6858b1ca918a63c081c7039e1dec9fb46018a4215fc2a2ce451cb61b2c72c442f8cf65a7a04bc09700e201bc2f5842f0a8a14fc1f085910b12162c2b98579083e29b47358e7f09aa12f4365916b22e23ae47a58e7d0bda1d5c39290a11d620c3436285e6885f151429f809707c201c403785eb0b2216242c5842f0ae615e420f90d91d6e432486f8a6d1cd639fc26087570bda1b2c799908f1cfa0c3439286c51d62179a162c019005604d200ac015058917b630986f70bcd025e21180968adb1ee434f40978bd616442c6858b084239dc290857f1cd239e43658e7a80e315b403885eb0ffe025c68684738d1611ca2b8c0f92cad15b621d807180e215b43ff806f07e233fa2b6c7ff0d1617ac03785910b1615b43008471110e22f467d84d327a2012478b456d80de17ac2b684d307e221da2b6c5eb0bda1ffc345875519f622f445f88eb11f650ba038c5eb0ffe025c86985eb0ffe025c2b690c90c5215c434585910b1601c423885d711163f4c40b8ee120f63e12314c5eb0ffe025c34585910b1618a441790b68c531ffc345806f0b22162c1f8847111021f3421a8ee70c023e2a2b8c5eb0ffe025c34585910b1618a423986310ae21f9c417c435105e21aa3f3d0b7085e43aa318c68b0b22162c2388881110e1f3445e843519f6131487c45718bda45f42b890fc8c5317ac3ff80970d1616442c7858b0c521f9c44286310ada457c38384c508e222a428b47e78b1e162c86690c90e0e12cc3f38516910b18a43ff868b08e62214217911c910b1ffc34584730bd6336c259842f222d20be44284708c6345f48b284b31a1d18a62f587ff012e1a2c2f6806f0b22162c648870708e611c444388891156238447386290c6213143058251105e0fc46518cff9dfe18047d34ca38bd617b43ff868b192216442c584710e0e222447086290c62094404b8473110e22ac305843b105f239c26684c5217a434c7998fcf105e14fc08493c72d1a129a648c5eb0ffe025c8668c91087645f2648c5eb0ffe025c866868b0bda1d5433084312239025e34585ed19ae11cc04b888310ba502c1f38913099e12f4648843319451ffe2f585ed1a2e437c04b91890ffe133c26a84bd23363d848b88cff09ce442421a80031a0533fe084858f0b16129c2b98e4e8fff17b486f80972312163c2c5846707ce216c3e6888d086a3404884917109ce33c43ff8cfe800716442c680029a57133c8be4d258082559243bd6451d8515be43b88bd0add345e218912f19d333a47d94cdb8bd616442c58cdb11cd22a644288a89a1f45f48b288e70fcf1f9c6804c91a246445c776911d19223cfa328c5910b1a0274328841c8cc3193467a93d50cc1337667a8cdd19f5180634585910b1611c4445881720f511ce2c8858b19ea11c4441887280df01bc239860108ce1a7434985910b1a162c71e8e5d11ae395a661c01f0269) (ReplayFast.packedGroup 6 0x10f222bc6b50d6e39ca0a4c58f0b163a842c4856b1d76115c33d8bef02921b9222bc58f0b16163474b877f0396071c74e8ea10d8e541c6fb838108ad0d76038858f0b1610bc750858d1d2e01bc363877f0396071c233845b0bfe512474e8557083e15ec62f845706ea0e046fb8195105e12a41ae445b8aae0914380806f085e01c42c7858b1d42163474b86c70efe072c0e386e50d6a1adc20f857b0aaa20bc62f81df1bee4f141c08e9d08af5684a3b442f8b1a162c2c780711d2e01bc23385790b1a162c2c78e970e82107c95b86b7110d10060ca835d8e9a0dba122c0970b1e01c42c5835d18be09145ed8b4300de1b7c750856b085e10041c394d91c45100603880971686162c2c7835d18be01bc36f8ea10ad61b1c3bf81cb038e1dec200442f8b1e162c03786df1d421b1c3bf81cb038e1dec1ba8401ab421d7a1aec0970b1601c42c7824517b62d0c0978bd31c460d741d48d39058e365a1aec2070b1a162c2c78e97031615ec0e0424580e2025c5a1806f08ce163c2c5842f18be2a04541858d1d2e1b1c3bf85890396071c3bd86e10dbe1b645e98ea111c6388c2008457287237dc22d89111232210c42b835d122a0bcc1a2833b199a37646428331048a1d1222dc75f0aae107cb3b843c88af1e3c49144018b1e162c7508a811506163474b837517ba0e14200442f8b1e162c5408a830b1a3a5c363877f0396071c3bd86e10dbe1b6475088e308e60dd41c083891bee100669c8f0f05261bbca1c409791ae025a09ec6151f89025e67880718b1a119c03881d7027a025c31893ed0a42396204bc13d0b1a162c04b8e54829317fc34c409780e2075c23393ed0a02148c3808097027b01c40f5858900de04f45f781e503be119c20f88d71e6e11741ef84010292115c29286f30f4213ec3a48541085e10f222bc06f08ce1b942ff869900de17fc301858b1cbe39740c790df23523ecc31388d2831f01bc2ff86030d1613dc86c4149827a107c03881df1e6e235c0f5858900de2fbc0a4819d0dca14cc30185ff219a13dc8c44149827a119c20f845d08020f7c03881df1e6e07ac2c4806f17de07943bf81cb038e1dec2c586f328721e843a4842f029213ec2a0843c829310041ef88d7083e1b1c27388870af615140a4413d80e20794037858b0f2e19fc33e845b09fa13fc1f186b7027a148452c8148827b1e5c03881e508b613fc251806f07c613f407080df03ae077c46b8f370c3200bc022803f07fa14ca038c13d08ce21dc038813d0bd61d8420184ef09ce01bc23388810cf614cc3c884570aaa063c0c981d3110e0f7c2c585790c3200bc098816f2c1e511449c4881827a1e4403885eb0ec2139c22b882f08ce221c64e85791101151654d89791336151451148818b161dec0e381cb0efe01bc36385251cc22f2462385451bd51d8623389688c33174c2f286e48bd7235c09e44738ad611ca2a2c56b070211ceacd8760827b01c42c686310a4204f472c442f8c064f4400c85e6827b14842918501012f01bc2c68bc7012e04f210cc5ff0dc9025e04b83491c0a086418783d0827b163472c806f0d8e1e040e381cf0ef6119c09e41498dc2179a09ed4c3023252bc62240978686504c6e1407180de16342c5846700e204f43cb80970d6e13ec0ea93ed1ca9025e3cb96530cfa01bc0a48457012e180c9e880190c31025e33d806f0b1a17ac47185ff08e613dc04b8e56827b01c4037858d0b12162c233846108c6109c200854508e617ac21785ff0d3239542d98b7f27da084c2bf84670b7616345e38e05188a395c72d81190d1624c47ad8e59294204f2217c3e1085d17ae2c68a548a8b0f8430193d1003210ba239d0df2312132c2588f61294245c2038c46700e221da213cbef0d6e1acc0f384fa80e301c420f8426812f1a2c86c407180de119c04b86b70f2e594c33e867f00e2179a213c06f0c0617fc21384f7217a11cc86c44f789ee33d48948f910d162fea27bc86710b621cc4418cd706b23eb2213c06f0bfe44bc67491a8812f1e5c27b84fb08ae226a038c58b11ae2962037c467012e151421395510a8a109c2b9806f08ce025c2a2842711c21e142f585910b6a074c2a988811c6901be23380970a8a109c473878711c201c403785eb0b224f442b98013009216d40ea84fd290e233471a48e78b22163c71b88e1884e235c2a248cda30613347ad48bf831e00ba440c8810992131425990d30a7e4322440d0cd097a133c8af853f22f918063db872a884f16442c58e3b0a8a025c03785eb0b12162c233860107c622a42508a591c8e238c44084f108021d142f3842708c235fc0f580dd0f422ce445f82d71cb922fe2c4858b12421efc73086cb1cbd2206471845d08c6109c0f28c2b0bcd18062a2841f0b1e162c45f8545012e17ac23388810c0215540ef84610f2e1e2474186cb0e562d0a300c4670a8a163c2c588bf15022a0c038806f0bd61e443a2845d0c2a1804741489b83ba079444d8554917f151404b846709ee22fc3cb879108ae588c27d48bf88ce151445f81e510ed22fe233809709ee151427d878f110b1bdc43bc41f08c11bde0ef84590aa913de27c84f703ca1e5c231413d96ba1bcc09e45458c62025c2f5858d08ce15142d987c10ded15162a28631012e16342c78e4d0de658522a2c6310afe17ac2c685448def1eec2a2442f8842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7847cf828f06261bc4191918700920bd4155838a80933e7c00381d903c2079c0f5828f0de209541918313231e17ec119809900920a841d4822d101a206441583f3001a0404120915d0c162abc8c0963f02ed0bd63cd878d0e560efc1dd8cf30c6259047b5428f8466026402382f304660264aa7831a846708cc8c3423986921bda119c3e504660bb481e42339f3e08cc40f880d05ea341480b42339f3e0bd480b82ab0bea00f41198811283e0f9411e8239231e0bc41558313214a0d5c3ad881b051e45ec8ae911b0a7e58f217ac2f5007a3e7a17ac80b214a0ef4afc911b0c9a001cb368f9f05422ca48bd8253065a1a4421c913e847308e485282f50717202c80b42f59f3e00f43ee84bd22ba270481e85f5000e193c1558233101a207c41582f507e6003c1c542f5800e079c0f581d903c20c8c37842399f3e00f43ee84bd22ba270481e86a90d8e17d41ea8007043e1e541de878d06ea1d5c15a87d90ede2034408882b283e3f0c88d9647202e193c1ab82f511a208e46b348e186462db23eec7dd202e59b415087d71f3d1f763ee8f9e919b165caba48bf8bae173c32243a5874a55ba35ec6bd061522c63e284830d3d12263e284890d3d22a64c38be8913b0104668489b876e04e440340ff81fe001a444c1dd06dd221e3e183cc91031f1c1e648778e8e5a0a42bc39f079520262c28c8086530a5c053832885eb1aa41ab82f48fab2ae457147c98582212a3c0c101191d1d8631f869c8e9318dc31e85e68e4f176c2e986408e43186418b46f7868636d43658dbe8c6318c451944ef89de4d4a34cd341269211049a246698baa1734320443f8b0239421d8cebf161a2c92153c63f1d8d0a36a59869a813319a486e8f830bee0a9c1d882b9047a0bb4814900b0c9e0264150800720a60c8c21f880d0626207c41590e3051a003c1f94693889e421a334c00704a63e0a1d8c007054e3e0c129880b211a0a8486e85f7045a2044a0f83bd2bf242ec326832d0cd21a443ad90c108724342153d0dd0d260a9c1d846938d26414c00383bf19a60c8c17690288d2759b404c467d800e08d413f463187822812300c72329f917ae36f86008b131c8c29444f79f52162486a86310bd6035427b858921aa19f487f90031e021f54408941f086244947df919c8cfb17ac40480d50b124354218912509ee467431880091aa517ae2f5858921aa10c489284f70b26166421b9149083e43fc220919d08da030c3488d28883f165c2cc841e8c6310dc8a445eb8b12435421b879d0f161a7a2c4c5fd007a13dcb4245758e46290a2a2c5fb1e3e250a27bc2b1233913be9c084bd26f9127607e84c108e71a9c24e445b88b6486425e921688b7135425f930c88af1f1c34d442f8ad207e4a5a42458abe24920e7c1d528890526458889c828f0c4c0b9407183f25402037c59100de01c4444406f8b2201c423381470ae6569c6ff814708ce15ccad3806f1d3e032c5ca406f828e0914217852300e216440a481cf00de30fa0e7c0710b2238d20a4c0710b222f02037c147048a10bc290806f00e21b1c3c08591038e073c3bd81491c7d10be0388bf0883f1854203414986920522122c0710b22163471c8467028e16ec0388591048a107c217821308ae16cc3e08e351c8237fc71f89311781115e2b98146885f119c0a385730b69107e23380710b22051c61f85771ca109163dd85750b65064e0c988be831f00fc67e41498232144ca614147999e01c60378467028e17fc34e8149083e115c0a3842f08ce01c42c58e5d00de180c0a487850d8e1dfc0e581c70ef656942ab87671c8e063c730892323121d7486f8c47122e132c40081a2828f119c038845b085e05240a387890f0a01bc2c595ab083e248c3b3845d08c2091437284f303be075c3e18e471cc2162c2178071188e1e1403786c70efe072c0e3877b08e6045c1888313034a0dbc46444738b1610bc22b8c4702e62f24217806f0d8e1dfc0e581c70ef6162c5aa847288b710bc4544457885e05240a380710f121e1403784670e4256ac20f876708ba118412286e503ae037c273964f0b9614b4a468fd3002e52da217c8d7029316342c58e5500e21f142c68e5700e21eec0a48701028e01bc37285ff0d221a4c8d44149829218c21a9c2170b69052603887c10b1a39620a3c0710b1a10bc22b87c11cb2115c22d806f0d8e01c435c842f0f821eec3e485010292148c2c6814728260d4c1a4833d17490d4e5db83431b6d051e03884570f7601bc22d842f0f92140464a87c50b1a38142c68e5b0f021dec36387131216215c0e38b1906ea16340a3837b06a61c9c63182d5182d0d4e2c68de882931e1c3c0858d038e1dec2c78e9b1c423a6427783530b1e163471084f70291116e217845b19e113de19e95231bad13be2c6858f06ea0e1c1bd8c5d148237d2096c75f025a2c6222dc07108ae1eec3e287c1085e01bc35b85cf0bae1e1c23384fb280a51d432081d50b6a155c03786c70f021dfc2c6877b1c8a396472b8e5b1b862f1c1a185130e26460c481868b12a1115e318842f80de1adc03887890f0a119c20f824588ba1bdc2304071848a01c4314435dac5a00e407d946e848b01c42c688d71c8905262c6858f1c420d245ec4097867a051a038c097048a1c04038806f0b1a163c2c584671d2e10bc1ae814918be115c3728603083e) (ReplayFast.packedGroup 6 0x4ab465188b308e649d418892ca8b7708ac22f853901e60f8c95e834f00460f74905895101fa0fa443287f10242054c49e45399d6a0d3a22fc34f1d6a2f7406183df254a0f8495692b508820d3c5ee845f129214e434192c90bea193433288e511da219c43193d907d514e61ef92a507c24ab495a844114e22ee453785bb05d628b222fc3df07c22d8c22e845f0f12075c4ab839f07a10d3e01680230052006c4e283dd253a0d3c29c8267136114e61ee9316869f0f7498b83dd253a0f749b8825107ba0f849ac83df26a608ac2e885d90c9a17dc196822d0d061a34406936f1032190413d8c8125be4cec6d5839f05aa28b2115c5d107ba17641f0853926b23254128822b069e4a7414386410d0651749b8434f8a7200a42ef83dd05424a74151829b25dd0c9601a85f7064a08ba115c22b050e3252115c701192a14e41ee863f253a4c5c13e8c81267608ac158937084570f7429c91ed006a3254128822b102620fc34c834f06424efa34ccc9504a20f7429c91ed006a08ac40a87e5101a20ac40f83df26a6013c1f1936507c24d6434c807305d60b4c4ed88ff056e4bba34cc155067648bc3c0830d260d14e629c89f1145a00b4011802900361a644e282c90596251caea8a5e8d331a6406189468d3314e451689f105ae2ca452f4539992a094429c869908aa4a341e1927c8d330f7c1f082df05c2251c52f8481090e292c34c80c10706264229ccc9d17b20dd464a825107c20f8c66689c908aa030c06591cf255a4af44a389910a72318a666c2df05c2251c52f80c12c4e26448b78a5a993b00b40118029003632744c880cb0182271416f894699470f841f192ad0a6e4af264ec3551946473c64a825108aa0a8464e4ca382fe0d541ba8c63128e030c64ec02d004600a42ef801b138a0a748e14c6383ee32541288c6307c20b7c17580e908aa297c95692c9256a120c3268fe114b62afe3d48abe992b26c4a6a889899230b244f84c8f859e27c2640c3750786221c516488985f60cc4197878f11110a9e37a82a68f831f04a974c63806e00f48e749138bea244a44cd1d304a6226262fc5fd045d31763e783ec989b419c03b4c3f8f1e1e1439540578c1e015a60bc3c1170d284e509884b15152ff61db83b913c92fee23c8b6387be0f845b14be3828a2f8a5f8c47b1551067e46287fd033d266e108814313360cca5f4c3df07c6162c2c7859114de25bc534852317292f8e1ef83e30a4613e25eec02d004600a400d89c497b725dc417896697b30f841f18a1b105e295a5e7cb4514592f1e508884b150524de49b884b12992a7e5e38a990f662a7a5e3c7ad0f5e2a520fdc1fb22a12f061ee83e108ce10f25dcc46b08de29c25dbc7c304ed057e1c0815e974b2e942b5856914f12e964ca856513392e560a284f897231bccb294b7f97fa493425f93a096f70bec18b45778aee2d723bcc3e107c61d043bc4b6d83ba07540e045758f721dcc3c887752aee15d434d477796da1ddc966457587be0f8c2ba4b6d85520ad49804b638cf611725aec18b2b612d3e28a850b169e29f43798a7496ab0f7c1f181390276282a5a7c5010a16594c53a4b43840e04bc0e04a0b9416212c53a4b2f8dea0ccc0ea9446851b172c2eb863305192cae0ff83b32be22cc2594c39f11010d861b0831e9643576c5734b19a78a161a58bc37b10092bee34888448a8f1e842a38aec95ef58c456f4aed8d7612aa571c48710a12ae60618d1e9537159c0384a81821e0c6a536c0ab0851295630e86f31f8928ce33d8b209447085c5ae4a058a2a04e41a195e693831bb4b31499b8f0e5112104d579041207bc05793c88a7f14fc2c3415f8f5215a40af497995da41fc6a04969822650124a8d29d257a12fc90546dd8d6e12aa36bc6d70dba179a49cd5e5162d24c698a84b3263524be91a84c524612086159882092071bcc27d48fd91fa09d448148fd925e23f492e492f84b6240a491c923059e0b3459549239ada0b9457d491d923a248c16782cd165d248e57f82e51ae524661cf961e922b084c9f6490b905a0c52481c8fd24aa097c94048fd84d62ee2473c0b50029238605182b890374b2c946831324150b76469835905ba2bda405c2672a751f7613388d28903037433d848108c11f668fc811e866f1bfc19b4759a0423bba160c53f05811bde3058dd28ddf056cb484491809a09845f1438b889e30b217ac6390ddd0a3e677886c8483175c2e786408473113c20542338dea545a0cfc17f0702069a091c7c329b1012600381e703d607640f08049207a27048ae82f522f608cc85281231e9e0c447cf86f1231e09543ac85fb11fa205c120822c82473e7c024903d1382457417a917b097608cc852819f01fa001c0f381eb03b2078401c812327fa204c3788255048258b2119c1e1009240f44e0879505ea15448bd81d90f1a16dc8ae800703ce07ac1df879b07760c3c1868f9f231e3d3c378872b0bf600e425c80fd04aa1514b2b84910e9e158c2b482391d4901267cf82f500924294119901706ae0a3c00381e70f2a07ac3c681d903c21dcc37880cb11c108ce14782a1009242941198099000e0ef4afc911b230e17dc129822d1022507c21d917b0eb64faa17ac23308760262147c28f2cda405a147c049214a090400383bd06ae0aec66a4241856a461a024c2330132001c0f381eb03b2)) (q (ReplayFast.packedGroup 6 0x552c4ab41fb823214a41a741f593ee069c2f185d101a21b94530829103ea07ec1bf844b139d07ee14886e90d961e9439b88050ebe080c488894f2c6e276c4fc867514d507d60d38a610d960464296897713aa0d3a0d4cb810b02265c28241a781a2299206bc0d114ca035c2b58a4e81af035c0d381f903ee07d453c8a2d1796252a0d3c1a903f62fa406b8a6705d629843d289f507021cdc0bf83b50cea1e0c40181a683f7035c4ed8bfb13ea252c16b8a7a8353035c1758a610f4a1cdc0bf83b503e62d544fa81a914ce07ec4ed80cf129507ee08c83df07c20f8ca018a7908ee235c2d5845d13ee19b4a2941a98b221b3a06bc5e30ba203443728a6101ae0e0436587a50e6e1d7c48888431eea0bcc18d40d78e6e29843d283810d961d7c48b8801022e06a2068c779149e035c1d28a57082629841da873b2a7e07ec24181830ac2034439d858d076a297c52987ad0cde1ba4b52892483f7035c0fd850517022642282c1190046006c2978a9883f70e9406b83b514ae1cec2098483030603462c68a6107be0f8c4258be312da297c4a38a070f5a19bc06881fa88d311dc525441394960e9423b80d6874b0a7406b42eb94c20f7c1f189a0853b0f741f0857f0879035e530811905d61ee406b8a8d0f5e0a741a789cf0186253c10183a508ce169c4638905082628b45af8532874b030c1ef83e308d228b41d28b5f121a0754296879709fd11a660b894e8827298454687af02320f7c1f18a430a521e5c425869b1366283a14ec7af02320f741f0829d129e121c060843d1332155c0bf837d00e10a7616489f881af0bac52d8a4f06aa00a42ef855901ae1614065829d08260eb42ba441382320d3c97e92c505564e9a06bc9910ab204645308975118a1ff41488bfb06aa00a42ef829f103e035c2098a2c81af07e453087af03061cec2c683b508d22c4406b4469823229844ba88cf03f2060c2c6846913e6255c068889b17b511a653087af076a04641ef83e3019e270c09b846912f619d436486e709fe0f3c2964469823225d446781f90f5e060c2c683b50dd6226c3648675079e25ba06bc949126624dc1e780d70cea454449342eb94be2a7c3558a77151a0bac53589db13f20b5c4a742eb8b160ed408c83df07c611a4175899903f205fc65888c5119e1ff42828a2d13f20f3c06b89771fd6226c3e045058ace104a175c50505d60b844a780c3139d1aae3558a5a900f123cac546ab953e1aac4a389db100e19bc33889f2900f201c52749a18dd21bac5054807953e1aac4a3880708d21cec2c683b514c204641ef83e3052215642cf88c311aa1bac503884b14a5201e4ed83b514c20464533829112f61bac36480c113251aae0c1873b0b1a0ed45308119040611bc03d88c3100e1ba435589a0900f201c53049a191aa19c44fa48078b1a268408c807b119e230c10183df07c62fc463188d50dce13fc09b8807019e255a631c67112ad2fc608c807b11861bac46a867113e12f6e1e7896293fb19bc33a89fc978f0f7c1f186e90dd61f025c8c44117212ee63738a42973f490425e922a97230f741ef9239097a48a25c3c3df07c20f8c91d923f088248da5afc21107492d3e1e78a2c92eb1ebc4ba4aa3a9d6143254cc08d0455257e1ef83e30dd2257a548c3e107c62354b1b873518c525962f185d10bbe17641ef83e30dd21bac4b9884b12c92a261ca82fb062929f65168211079628b4b18839f173e297a534c089297d28363758a0c94130f7c1f186e90dd62f1a1cbc3972b5d27de2c7858d14fd276e1ef83e117e1265e2428b8a92ff0f841f18bda92f70f7c1f18a09109629a249bc3df07c624da4b8d5fb128d04ee1ef83e3027604e4509495f8dd6284a4abc3df07c6279442589f68d9f19d436748498536207e08c91c3069d1f0653f884b141d144e08c842f296a07fc4af418187a228b208cc5010232207c0c089710302140408c881f172225fa0c0c50107be0f8c08c84f903aa0604b2987870b6e207c5c8897b1532144c5c34505874e28b208cc8490a02060408c85050f82296a282c50514a521266408a528233060428085e30ba2177c2ec8849177225cc54181192c222a242898a7482332ee44cb85df0bb217442f18973030200b41ee801b07c629d409a8119276a48c4257922c90932d3c529418193b6294c640818114b514162828a60830306044ed8a5308722d7c5dc418193b6294c2ab8501193a255c2b988490afe2a445168aa314fa06040fb8fa5070e548264ec9db0a0a294a498c931099212c49964b4f8a1625b24bfc51112fd25c65a78970992b0ee44fd4c818a06293a631ca8d105e28925eec67113f52ee64b68507149d276e4ed8a4e970f2d3c53c497f8a1e25fa4edc5011722276c2898a6093b7140440f896c93430b5c4fb49578b022682282c505149d2546a348a2c8f6f1edc36f876e91ff19c4538483384aa54ea40fc3df07c62e5240cc1e30f411a6601e85fd0d31204e135953a8d3320cc45945bb8bfa515a198c6f5066114e60c4836a893f163c2c6849e88bf0dd422f44738f52270a22fc3c32c3e28b220dcb87128d0d3e22f853907c24ab41a783dd07c6106c002803b241610e49628ca3293e11cc3e592c88837117c29c834f07ba0f8c2dd8439258a527c65183e1255a0fa442d8867111a11cc007841b259111ce1f192bd07c2) (q (ReplayFast.packedGroup 6 0x14a437387870f2e212cb408465140e0cf40eb8180839307ec527813b00f6298408c83e107c629cc50e8a6f0f4a20bc2c58565038a29ac46388c3118a232c39a889f120a22bc47c8bdf0ebe0dd40fe897b0dd2123c27181c9298d07f63d28119076e1bac38888d92d021a1419e8a71110228b20fdc469149e29840fa82eb0b022e2a0faca4f0276178c2e886e500f629841f18a6504021b2c9c941a9949e04ec03d8a61005a006c1f083e303ea1b2c5148a8b130220bc0d48a93026a18144d141f5949e04ec2f185d10dca00b41ee801b07c64d8c9c984bf096e2e7c9cc8581026904ee52784670bc61744372807b14c207d40fe813b05220d5c0fd820b08820d52105c4bf00f600b400d83df041648e20fdcbc1027601ec0fd858686af0a445e0813b03ea119c2f185d10dca01ec1ef83e107c64dfc22083570b0e20bc5128a1d16c62aa41cc435794c229943d283df0522178c2e886e507c64dfc0fa844122ea04ec233807b07c20bac5ec8a4b1322294c22e86e90cda5a9a09dcbc103fa119c53085570b020d5c36584bd09aa2a7409d8981025e2e1c53980c1076904ee4af811907be0f8c0ff813b1f2a231c3fb889f02ba138c1a18a1286af16040fa84670bc617443728a6102320f7c1f083e306ae4e7c9bf8441073a0e9429684d90b5625ec5398a6f030625ba1d2c11707c60f743ea83e3037e117c9a6439d8bc6174437283e306ae06ec92243578af616040fe81f50bc6174437284bf074a0e742478356874b0f7c22081bb247107f60fe8bc10af6298412283a4876b2fec4ae846f15410e962f185d10dca0f741f1936b03fa2f041f0846707be4d5c1ce848f0b020d5e1ab8bfb14950d5e525846707be0f841f189db0b5625341ab8a82873b119c1ef83e107c629ac2c089db17f616ac546894f06af11bc54241fd83ea119c2f185d10dca29841ee83df07c20f8c0fe8357073a0e9436589a3137215849b39355091e110454585ab14e50e961ee83e326ee4dac29b89990ad626e21cec5e30ba21b9403d8a6107ba28a451086cb0abe4dda1abc5e30ba21b9403d8a6107ba0f7c1f083e3105e222c5148a1d0d964d5a0fec5e30ba21b9453083dd07c607f4122936a83fb119c2f185d10dca01ec1ee83df07c20f8c0fe935706ae161c4178a1d144a276c5fd8399927e11bc513435787ba178c2e886e503fa0f8423383df26ae01ec530835584020bae1ef83e107c613642d58be312f629cc4c9870d12dd07f60fa84670bc61744372807b14c200b400d83df07c20f8c36584c1145220bc5498587091e2a2c2d58be314e604d45c841f58bc617443728a6107ba0f840fa824526b907d62f185d10dca0f8414881fd07c64e2c25b81f5097e06ec91e41838dd6060a148c24514c107f653081fd048b1b2c53241fd83fa178c2e886e500f600b400d83e107c64e2c25b84bf03ea48f42c3820b826a2f8c100ca53091e2f620fec07b03f714d45ec41f587ba0f841f1935b271212f49c741c58f5e167a0e1c11907c24e1c9c785a92719069e3a1839b295104b60c4839d1685035e03d8399075626f2068c1a10d3d01ee527807b01a216044cb83df07c606a44258b810aee29840d380d707a628b206bc73707820dec22680d7040207f449340d78d961e9408c83c9025a214c2af8905178e5a02068c0d7132101ee03d80d714c2069c4ce8995029200a41aa85df053e28b43658ba50f4a1cdc2f185d101a21b9401683dd00360f8c0e292fb25e612fc90a8135123226141bf88050ebe070c5fc41c581ae29840d3899d132a05244c48a2d0d962e9439b85e30ba203443728355023200b41ee801b07be0f8c145834f130a246409a852d0a26212c1ab830b08b64c2a03dca5b00f6293c5ae8a61034e178c2e880d10dca0d5401680290bbe0f741f186cb0aca52ac0e2830b053e4c3c981835703724d3a0c1c3432d7901ee52785570af601ec0e28a61034e1e9439b83b502320f7c1f186cb14b6162c0a48a2d03ea1b9c3758bc709fe27940c18137028a25940ff8fcd0b460dd446187db019e25c20fac57b0aae07ec0fa89f90cea19c45358bfb151d07ee0a48a2d0b161b2c3d28737076a04641ef83e107c6236446a8495119624442cf875f0eba119c1ba837f0d1616aca6d87c70182032c4bc41f5829228b436585570f4a1cdc08c83df07c20f8c33681f503f616ac232846703ca167c27f88c50f0e23e43af837529b507ee4fe88ff13e507d60c18149145a082c2ab873717f607d41ba956e83eb1f1c36587a5023220143af8203122e232c426859f0a7a110caeb894882931cdc1028b1680f707140d38a61023201ec0fa8a8314122a345088807029209120fac1a714c201ec36587370bc6174406886e50bbe0f742ec83e303ea07ec1bf89d5100a25cc102812f145a0e84913407b93ee29840d387a50e6e0ed408c807a838b29840d387a50e6e0ed408c83df07c6212c4fb829100f70bac53c8a7714ea060c03d8a67038a236433a89f4838b232c450884d0b46167c29e81c50882139203dc11913b62fec4fa894b14f601ec338947c85230f7c1f1884b13ee29840d387a50e6e178c2e880d10dca0ed41f086cb05222a0c5048a8d048a123c426938b26fe23642238bdd14de2fec54a4291834e298436583df07c6212c19087a50e6e07d453f818303f60dfc3af89111086) (ReplayFast.packedGroup 6 0x8a411381fd297a27bc1a782c912750916113824506fa0d921a7d46703f9091612289ef069e0b2c4cf434f93de518c163898c848b0a840138019019908ae16389ee83fb089c11581fd044a0d3c11581fd044e09141b2d26306af0ac49764245857627ba115ca6303fa0a8418e8229044e0e141c482450a7226320fec22b06ae0d94778822504fa27bc16a82d303fa08a40448955062e18fc30c439993de089411392630576495a0fec22504fa030c0fe436b80de426a1b2c227063a0ae44df4357863a0d5611382b9135627ba1a7d2d524ae0aac96e431dabf6048e091831d069e008411280191da50d3e575832b9e1a27ba193c229044a52c2091cbd302450c7611483cf0e41048e1148123058a0c52175c229044a0cdc2f285d30bc2176ca5883310a110a762ac8a30826f08a41128137064e0cbc4db42918522260c1bc89ba85230ddc1c1898a848b26fc522837f142908ae2f285d30bc2176c195402980520eba105c8a3252106563b080ea80530654014420180360efc0a786ff06662f9c0508b1e83fb0064010808c83f71bac09c87f7106e24140ae8b310e26045c18e41f78c2e09eca4d41f589ce208a0e7c03b0bf2599a0e1c36f06d606a632c95c483075a74079816100b60164a0e41819cc2311c2b18e548277134425f932a825b0aa443c411980361d1c3a58c3c812315842b585671d4d00a611482270e9a0dca011c91d159d006e01189c90052006c5db8a2c8037030c9de801a80472e6c00dc023003602449df827e812300a40e18023830226c452f894700521efcaeb8a2d059a27c200dca5f030606a400d89b105ca251a00dc183027600a400d94d50231006e00d8023012204b20e4c2b706c907163538acc8307297c09d80230036060c04684870ec200a20c1c183005106a60148a2d0f8606a4a6a81cf023106a60d48029038718fc52f41a9850e00a4516813b0046006cb02808c8277297c014823329aa00a4a6986f502760c440a18a7d078229a420d41838c7e0a1a0c0cc8f136104ee3df863f0e5104b62438a0082331bd419a40d78f52168a03dc39329b500b601b8c4c805301ec016802914bd00b609d802d139223d451682d513e100b609d82e1179d00a601680290bbe0f7c1f184870186035c3cb8a431091035e2b6813a80f7060406b8119027601ec2c280cb025a26f208ccc91128d035e4c8802d023200a400d80d70a520d3c15080cc81af035c0c1894714be0ba44d8418387be0f8c6d681811096176449440d783060f7c1f18181028a13fc3c787970f0e1b9c42584d90d3e04ec2ab818108ce06a45a7813b03861dbc1ba80d714c200b408c81c521f60b7c19e8936838b0b7c4a941c38aae1b1c48381f714c21ec401681190bc617442ef85d90e22242446581c5142227341c1871683530604016813b14c204645af81a929521b1c0e189091196071452d41c394c228b43d88119120e1c420d4c2a101ae04ea0c1c3df07c606040a284ff0f1e1e1c09d802900361dcc1d580cc830300b408c8023003614cc54c402d805a54fc09d402d827601ec01680230052006c4a38a1b053a120c7b18a5f05c6271209dca650392298408c85e30ba21b9409d8a4f0d9606042af81a908a106060d48a4f14c21b2c3d28183030216442f185d10dca01ec1ef83e107c6289464a8a09105e2a345ef938512222a442239390835306a4527855f039106a60fa81fb041604642f185d10dca04ec5278a610d9607f412281c30302080422387a50b220f7c1f1875f1222235437581a91096281a0d4c1190046006c29781a904561214046420b8232178c2e886e50276293c53086cb03fa09140e181810402111c3d2859117c6072439a875f0416244446a86e91419082e0fe81190bc61744372813b149e298436582450386060410084470f4a16443af891104162352122d18d233e16a48aa420b97c601ec53086e70dd2548c17d8a1e840304641ee83df07c613bc9c185a926f507f65278a610d961e940c181810b2201ec1f083e3144a3254504882f151a1cd43af8911152219d44fd41f58306296c2f185d10dca293c53086cb03fa0dd44a88201149e2984365813b0bc617443728119078207d45f1844d264d07d65278a610d9607d2100ca4f14c21b2c1ef83e31096082c0fac2010b5207d2100ca4f0bc61744372807b07c608049d1420b87be0f8c4258528830729940c181fb8e6a072603d8bd88307298408c8a650276293c2b281c50f5e07241ef83e30306212c46288f90b36178c2e886e50ebe1d7429481fc83070464530813b149e29942b281c5118e241403d81fb14061bac0c1968112ce0cf451689e92c62289c1658919137907ee08c8a610276293c5328565038a231c48288cb0f5e06042c8807b03f60edc37581832d020cf4516820b11b21cd44bf83912c3d082e33a89fd2c62258a0fdc3e307c220bc50785e30ba21b940e48a610f5e29945278119027615940e288c511f22f7c39a875f03fa232c2cd81810b220f7c1f18bfd13ca19d45dc88d8839329841228a4e8303293c530824503f6296c527813b00f6298408c87af14ca15940c081c5118a23e45ef8bd8830301ec5ec811914c204ec5278565038a231447c88c7120a1ebc0e481fb0bc6174437287350ebe0dd40fe8181149d07f608c834f056a4b2a0c0ca6102320f7c1f083e31486)))) (q (q (ReplayFast.packedGroup 6 0x3d34353862f2c7e3cd2317c5f9218d047e34c84930d5e076c340819903d21e2c2c985970f321654295852902a61c0408f816f0e524ff4b1f8861063618bca058f290d4e432a34cc4930d5e1a040f4878b0b26165c0ed87990d7e4ff443086c90a5614a40b787292c7e1a647dd46c980723eea35fc4930d5e06642c985971852047a357c6810d5e134c25d84d122f2406c87346af9ed212e42678f4d20363cd2355c5930b2e2a1a34cd5f721cd18be3f788fb0da21b342fd8fb4894f165c2ca80f9094e18ba249c1db0d0206640f4878b0b26165c3cc81730e5627ac8c88f510b2e165418d8fa31e5217ec01c916109261d548c54681837201ea247c72b13d511ae39194ba86ff01ec2c9837f08d6123c2af83a9075a3512247c46b00f6164c2ca83a91a7911ae1bf807b0b2a0ea41d6846a86ff01ec2ca837f075234ba1bfc07b06fe123c1d48d36891f0eb403d437f80f6164c2ad83a91a6101ee2ca80cb0d020dfc03d846b1a6e156c697446b8aca156469f407b8d020dfc060878b0b2a01ec2b285590d0a536c16f8e2680f7078c2ab81db03821a0403d837f08d60304247855b16961e2ca6d866f85be387a247c78b0b2a3a341c294651c3111ae79785952146427421b842d2122426485784b70a6e1f2c74687050eaa409c18890b486ff01ec06585930b2a11ac247837f213a10dc21690910cde4262247c5930b2e165469c8d3d091e34c21bfc68108d61a643c98593070a0dfc35585370abe1abc6f98f8917791aae3c585930b2a1b22235c07b0d02155c0ed81e303823cbc0658593214644f4367842d20721d6c6a282b51f3901ee340855703b6078c0e08f2f019603043c5859308d61aac85186cf0d7e34c403d8e928d9f1e2c2c985951a7a3a9c1c286c9a8ca389235fc5930abe3982355c681018211ac2c986ab1c8d1abe2c980cb1a621e2c84c807b86fe0e146f9807b1c351aae23586990b2616542cc855f166d1a662c985970b2a3a84753848f1d2511ae2cc86990ab2156c736846b16951a662ca85990d0a11ac7ab4685968e15945a846818aae1e4c3c587728cdf14dc25b8e8689371cac20dc6e10db2116a16cc7b905b21a7a195c03b07d1008607e84bf0935006600c89ef059e0064128832a803326bc4f7894505ae0b24169802113b200644df402193de25141698027073e28aa00cc021044a0064b188ed285e30bc49ea8fc0865724ac4f7832b059a106a0cac483032a22c232dc067195d02b6056865b053519b636f852e81c303840174619856211522edc001001a0482035c5db0c2e1854035802e858719d416140d78e6a156c46a88c301ad082622d89210c81015e40e80568037006c104460580361b5a146c01b05190bd600d82f48bdb006c44e45e780361d220c7c01b031d179600d87448bc7006c2f641938036064a2f0c01b2af5177e00d95788bb3006c5b245d180362daa2d5c01b1879169e00d89008b47006c5724425803610922bfc01b11ed15de00d895a8aeb006c4ac42d980360b622b0c01b0d0114f600d89de86db006c1b6453980362c7a0c2c01b030914d600d88e28a5b006c3a94513803636f2284c01b2c250bf600d82fc824f006c0934505803650fa277c01b2b0d139600d94b289c7006ca2f44c18036514224ac01b0e7911be00d93c8827f006c09f446980364f2a22fc01b278100be00d802e88b7006c2f34451aac24c92226d18b2286433c88f82b10d2227b2225c7550ccd111e47893fd28d9110ea0b866726ba1d549ad44278d521afa20dc027073e2502209ca4914ba2962111c0fb0d52088a1f1c1e1103108ae0fc822a87c307e455f43df896e1a62130c26119110f762cb842683a307448ee43cf807a317a07fcee501fd0f263a0965c878317c467343b5acc222da0e4c0a303910ece0378f44874b01bc861439d80de3bca1ccc06f22990df6037914686ef01bc7ef436580de40d21afc06f20c50d560378f96869f01bc8a9433780de444a18ec06f22750bae0379158857f01bc878429d80de4502008c58d0021091610186ae84571ea459941fd8d6e37420e8c26d1595048e0f983b2804f089c09189ef0456009c1458364804f009c06581fd03a224b20fec0c1004d048e01380c1024504de06e84608247048c122831d03fa04dc3dc8027053a510c51b429d863a04dc57589bf057e28ec01381fd044e161414e8776857f3c0c0134123863a048c113894106ee0ae449641238452089c0fe94bd1276048c1228a14826f009c0fe83a7026e3bc401142918a2a452c0fdc34303f6231a09bc22903fa1c9c36f8316804f2bac0138019019a04dca9f81fc848b0b4c4f7422b8452089c0fe94bd143104de575813704560a941518398845727bc114822703fa52f411289d3023a07444969467137e26ac14882d513b208ac044827c845717942e985e10bb6258411589dd0c7e3bc2115c7b9220a119c34f41d183fa27bc1698b45137d04de0fe8b4506aa08ac11381370572274a09bc22b069e030c1158245069e162c114822703fa52f44f783b9044a26fc4c18291040a1ed40bf900725aa4b84804811d057e0b544ec87b9026e0744423885506be0f2439783230f4209f44db86f501120cdc175853125d50d3e4f78aeb137e0b4c4964245845608a411381fd297a2bac4dd422b8452089c0fe94bd048a0d3c1158a14869f) (ReplayFast.packedGroup 6 0x95e3c585930b2e1e64295872a837b1e2c3cc850108ea06f426d82571e621cac797850103d2164c2cb81db091d095e1da83e50b26165c2488f4d088a12cc2818507150e095c5e44491876a0f943568444891f05cc4f544458a02164c2cb8a871c8e0f44222447580f613dc20f843921e5107e80180768237046c1da41bd837a1aaa0e2c05d04f6544a0dec50107a2165c72183b507ca01ec27b84b309621ab47988f4d037a428c0e2906a87a301ec27b81e90b26076c3cc85950bd6161c0978172876b01ec27b843b0dd21e743c5869f218a438434890c50b3201dc80190b90dce42fc870859308da11040618d2905623e1a132c60f11a1095e03d84f70b26165436f8f52838b1e2c0ed807b09ee06f41e887930b2e078c0e28257176a0c4436f836f17c20dec5d642578b26165c2888e4e838b1e2c0ed807b09ee06f41e881e90b2e1e6470b8bd106220cec1998dca80ef01ec27b8077076a01dc12b8efd03d2076c0bb878b0b26165c3cc848f0dae00f403b81c504ca095477482571dfa3cc477c84b12bee216c432888d0fe21a247088ed706223b12132c07700f613dc13283b588763b8a132c8d30dad095ea5d85930b2e14ac38080770dae2ea47978ef904ca1c8c7198f131dc61b34353825684cb1c0403b86d70f161e6406a872904ca19cc1da8fe3007a3b8a03bc1c50dae09b4469807b09ee1b3c03b8439218909860cc858680ef119c0e286d704da234c36790c5006a01dc87385fb04622044a0f88150fca01ec27b85930b2a43843738475217e0354326841f1a2a42e4848804f2d2218ac0df88e902a63cd42c3801501ca0eac6894077838a1b5c136849100ee598413088d3219d098636b81c500ee598403d84f7087211ac06a826108ea431203bc07b09ee10ec0e286d704da234c24886d7038a433c79a846b02aa01da248c6e10dae071403d84f71e6209b401a88d30876432c2488f350fc64ff470846e18a0207a40ed817700f613dc2c985970f3216544f585eb0376161a248c4910dde3af236bc1c500f613dc0f485930b2e076c3cc85951d961c240bb8fa302b61b5c78c86af0e1a27ac2f586e10b0e04cc5e184b127a23e1a386c7091f4607a40ed81770f16164c2cb8799091d1b5e76580330e123e8c0e2815b03d2076c0bb85970dae3e7425a8e110fd61f4c248840f17a11c260f481db0e12045c0b78bd68e131c343808ecb1e321abc38480d50e4638cc7dd8f870ab212f4563470d8b261e6438480d5083e427c78c8f2f14851c2676581c504f219cc311807b09ee10ec7c3875904c21c247dd470584d223a2374c07b087213da373c07b086613da23ac6731dc609c483d880f27b620ec87042dd90ca217440b88830fbe0b6e16e82db08e9095e01e82568d5f3e747978f1889671ab425990e71ed212c4797917889671ab426484b31e6a3cbc865450b93ae140c2888bc4888b142c5e141c583b607a40e2811702de3b747be81ed0b2e078c5eb86f10d5e11147988077178a41ac20f90048daf1e2c2c985970f323cc424741c59efa3b740f681e90b26165c0ed81e31e5a1b5c37881c50a5101de06a80d300ee41ea0e2cf2d1e5e41ac01a87010dce1c8c719908b038a415a373c03501aa19cc1388fe28daf01ec27b8f2f20d63df40f4878b0b26165c0ed87990a0205dc4f5872b037a4144367905709621f5c15a90848d9f01ec21d84f68d5f07b40f4878b0b26165c0ed81e30f321cac35746cd9e263be425e8ee28d9317e4a6e42579dc6513c78940778fc200d4026825700ed1afe7a4904c881f3e7426d840e823717c408d46af93d61bc2090cf7f02411a667ce90611e311a1619187808d03056464f4325856209a4192466f9e5243da317cf990851162601d87ec8abf136ca1445598d4e1aa416fc2df1f39129e326864f1f263e247b944938b2e16548188f29223111262cb859520963ca48b942df9e923dda08dc2592a71024640b85ba80f7046c03d80910b26165c36f8528828f433c7d18455023f0ac48c5407b8b2a164c08f807b0f16076ca228ab103da07a40f18449028e1aac37883c3214d051e08d81ed03d2164c2cb81db03c6124c0a382df13d60d243784493823e01ec2c985951d15112608d86df0121099606a826501a50b7e08f807b1699099611a907504ca3b2a08fc11b0b26165c08f84bb095e0b7c22485890c0659147a8444982360b7c301811f097611221bfd031206e110481742df823e12dc25d879301221e2c2ab877302360c4c79a411f8f2602443c585570ee6046c798811f219613441898f4c84c3035406982611ddd047e08d8f310c06047cb228f4c823f046c79883b51c91046e3c587930aae1db4048c07b0122046c7c740918b261654048811f0ab2157c634411f8b2a164c0488c650aca318208dc07b0b26165408d8c5318a9046e2c98595204901ee340811f1e62046c03d8e491ea212bc7a6407b80f60e841d680c106fe164c2ca84a709263a1c70c82df0d09129e03d83a1075a03041bf866f1695124e03d83a101820dfc2c9855b16920b7c70d411b8d0201ec08f830f1e620eb40cc85930b2e11ac06a835101a6129c24985f104b230a408d449383d21e6419985930b2a3ddc7ce8f7d09760c8c6ea8dcd0ab6373a08fc68103d2164c2cb81db0b2a124c357811f06a23da429585290e0205bc78c831b1e52)) (q (ReplayFast.packedGroup 6 0x444e0425f8022151a12cc01115d9006e008801a84af0044335425580220ca211dc0110d7908de0088c1c843f004437641f780221aea0f7c01117dd07b60088c3283d3004464241e380223ac20edc0111d81073e008823a837b00442824171802257720b0c01109dd051e0089572823f0044a2d411b80225072081c011124103ee008949681ab004427140d380224fea04dc01102c101ee00886a280ef0044081405580221e82029c01103dd0086008865b081500460108011028e0ed403b85990dce015484380531e823cec220807b11a60b741ac407b80223c62029c077013605ac0298077013605ac03d84f70b2a164c0dd85870e9e3cbc1da80d30962234c133906a81a70ed401e80d2813701ec27b85950b2606ec2c3874f076a2f5c029803d0136034e8c58171023e3f8204dc3b507ca164c2cb8a510dbe12ca02ac5930b2e015404d852b00a5026e79383b480ab00441a88f2f076a03541f2807703da07a40ed81e302d6014c469825904de034c49886f080a700441da86af09623e8a010c3b500ee1b9c02985fd007a0084797805501aa046ca9d95f701a609bc43088f1013605ac835908b1e0e405204dc05501aa014c1da811b2a76094404d8077007e3cf202ac59900ee421c02983b52a76015412981c51fa9015602983b52a761b9c07d80551fb6095482f40fb80a60ed401e95f710b61f343eb81470a7601541588ffa80ab071403b4021876a17f4008814700ee16641a88f41210e008479d4053876a014c2fa8fb480a71b9c0088147076a01dc02980d506a219cc7978f9307ce216c43087cd10ce23c402a83db01a611047dd83f7037a1b44207870120863e8a02ac3b5028e0f9c42d87cd0dce3e4c03b853b1fd9014e03b81c50b3201dc8438f6f1f1a1b9c0a383b51f260f9c3e7853a804354e43eb94f30882217444182da80231b9c02a83b5097e00442cc807700a6421c0a38021226e443c2208e34804303ec1da8055097e00ec1f488650fe2008488f8e1120bd00861da803b00aa12fc1f488650fe2166403b8053210e073c708905b076a015425f803b07d2216c44688670f9a051c26d8441037a00820e7c3b500aa12fc07d814708ce0f942268fa281f711ac02940558022166403b8053210e0ed401d814707ca03ec2fa946110b61f3443386e700aa3cc487b9119088214ec32684191fca003c759825720d61ab434040558dce0ed401d80fb28c2216c008913722f2015435f40fb802246dc798917280ab03ec0a380110b3201dc0299087221e11043e6882b10ce14ec0de900100aa0bda0dec5c70b8a098202ac32103ed004600883b50bf200ec26a81bd07d9004602a8449076a17e401d84d507da218447888650fe2216c41580530c46087c03b806d0b26165c2ca86a90d9203ec0e783f311820be414086d3076e18340f987a500224f745ea822b1d2d01561da85f9007613541f6885b10ce166403b8053210e015412f82210c9e08dc373814708ce165c2ca849316020dfc220866e846f0ed42fc803b09aa0fb443088f110b620ac43280530c46087c1ea86a90d9203ec1f982810da623441db87a5046e00445ea93b084bf0ed42fc803b09aa0fb443088f110ca1fc442d882b00f6097c35486c901f6230417c86d303e61922130c41900160fea12fc055076a17e401d84d507da219440b83b505be0ac43ef4055876a17e401d84d507da218447888650fe2216c44680530c46087c03b806d01fa1a9ca04894315c2111c010828103e61d449ee40538dce098c13080d5043e097c7578147076a00ec06a959d10ba220c43088f110b6219c3e685ef0ce6087c1ed80d3106211047dd83fb0ab2002c006805500a636bc14086d3082e1624313847308e1098e7c9826181aa051c1da803b2b3a21749ed86730b91087e1da803b043e0984ace80d484c3087c13083b500760fa442c940b097e095c2358fba84af46447989160843f087c12b870104c621749ed8147076a035433985ef1be1095e42e93db076a095c06a86732901095e10f825704c721943f8885b0f9a09841da803b022e3eec7988f9d097e1a640a9826308d63e8a131c59900ee421c7c685930b2e24e42af827b1edd095e10f88650fe209841da803b1f763cc43918f9d1f4638447be421f84c6098420f8257076a17e442d83d500ee15647da84a707a209ec7b7821f04c90f461308559076a17e442d83d50b2e166465d8cbf135a0fd4468426390ba4f6c20f8257076a17e40a3868f01a9095e1308f8c837b219443087f111e2095a0a3c1bd028e164c2cb852903da07a40ed81e30de23e8c133826191a60ed212bc3b509aa00ec03d84f70b261654a048fc91285051e0a38153076a01dc3c5879904ae1cac0b5826107a22b842fa85f9236d098603b81470f321e2c12b872b02d6054c38085970b2a098425286a504c60f463748f4684c70ed414086e922b509861da807b09ee164c2ca91791e9a17e436a803b09aa1d3c13087d884af051c0a98701076a01dc3c587991e62095c06a872d01a619cc2f7816b06a200ec570906b04c6564a12bc72307a1051e0de83b507ca2f5c12b8251028d095e12b8f31037a2f5c8b083b5088a12fc5eb83b503da07a40ed81e30de2202c7d1444597ae1e2c3cc872d04ae06f403b81ed03d21e2c0ed81e30f321c8c3788f510082511479e83351741) (q (ReplayFast.packedGroup 6 0xa842ea8ef104fe09541518235000e03b407980f100fe00fc03c82a700360ebc19082fb0ac20dcc27787851559095611a800701da03c401f82552b8a028c18346af8ac211a402946ad93de0b1c51f43938e9a496a151c39325d20a8c94143938562498214bc09501460e4c14b4261835e09820c6c18d00a6042c1b9445782fa115c97b45d58baa0a1c41c41f783ee52322eac5d505421ab410a944702fa2b8a356c2872c911aaeaea83ae85c70b8c59182c91ac50b8e17182cb15e91a66aac86988d53469417182cb16051a8e8cb82e305962aaa34ccb150592355a340c07906ea1a041e682c91b36368c60d822b1ac51a0603c837505c60b2c5608b0315ea08ac57e425b84e6096c8ed45d5850e49a2277c53109dd0c1e2ea830689031a0470e82c71b250b86170848118750b8617082cb181d025e37580968d1f1fec15891b08d1303d407780528d030b841658d6c8ce70cec650466f8a022b0a159c5fd056519ae335929f09a64a8a335c4d109aa4b3a32dc4d105b9192616e84d5295518661c880788c1b233437d845a8bd714cc61b852a86930d248de815923fd17360b8948c837f06fc04a459989aa134c9b645978996133426393768b2b1bf437c845a882320d42084593891611b48d545898cae01522afc1b5023e24f22adc0770269153626a84d326e9152e70382e11cb9151e94e920b09a24b121e3c3c72a6d1506a0985308a77033400e93f3081514e62ec877289ef07640f580f684ab07742b0825489030b1c60d42a5854a0b1c24044f18f1a1e7c34d4481ad7e2ec223ac16302d2014a237c0e900e9110691191e902ae4cca1e6cac916462d4c5ad89e115fd0f0eaa686c086af009c3dc857f0d350d260ad815524910c8637f814f043e0bf2183c235000e014c23781ec854f1a74a85847505c20b2c9918d750686353a14ac1df03ae070213ac275070a0e0c62d42759c3e0e2461a420b82a2014a03cc2a100f209d410580ad054e03941908295238e4a4427b827d069210dc9428307090230b445a928686930a5427b827d0542082cb59832100f202b494482a72bf64a2c09b8c2d06924a1a14ac2a1041602b403c832125120a9cafd82752d66571407981370baa4a2c81d8295250d0c8615395fb041601e415883212c9209f42a682a1015a4d1cb59934b026e30b49a18349888235e41638dfe86430ac415395fb0542082c056807904ea5accae280f3268e04dc2ea934b20764d0c14ac4410a960a52183c541054f082c1508539054e0a1c13e86172b8a173497b8881079a1f0c32042a785420a9c97b42b389a254e2157c16502da014a153d61f290640fcae04295957632aa105c079052a082a152cd6917260d246c14201985a08047de429580f20a8c1ab41c38836553207dc63f0f7e51e415380fb049d01e615282af00f20acc937407989ee0a8405182972b8a1754b5984f1055e0acc29d80ad0786151c14a80e52bf6152c13e91d50386004c022824f241e0c840aa807883870acc15792b107860a840e180db048601a423292a9060e03dc2a6c48724cd0c1e07a820f257211047098db306862eca0e1c027005e093c0c683070385152e0518297004e00fc03f85610a96070a14ac2a12d66028c14b854705660abc7d884f10786009c2a690ab052a570401f818903863c0c2ad82070366272c90781592592152c02e8531164a5afa2adc2a1052e0624013811f0a970c0401742958a9a0a8405182972b8a175415982af1f6213c4013827d23aa152c2ad89cb02aa483cacc8045035a070c032829503d9156e2ac80cd027e0624a4a8065024d1566009804527ce093a2a5c2a101460a5cae285d505660abc7d881d303aa075c0e1811b241e05544e58207012a004c2a5454d8542028c14b95c50baa520c1e580952b82074c009827d0386152e17d824e8a8f1b042a3888722d9151e3608541abf6499a27bc4f70a7114ee12d827325a2497c0e291d48a730a8456f8881233113c627882af05664a0a283c5df00a51416083802e89ef57ecb24427589e2099c12d827304ea495c8e381c5251d13c693b82b1262513be4f591c289c70164ab344db80fe0c6c1148539084a117c085962f00a6179c3ca865c87cb17941f244b3ac622204ae9903f0369129e5848b3d067a2c9a14ac307052a00ba252ce852c59124e23484fe8343064c2a840d583420352248d6052baa191a247c5e50a990fa63c383e888eb261c4e888a888e30e7cafd446b8bf63f2a226c0b308bd1126a18844a888f17dc2fd9252888b03ac214c7c50d3d107e23484f888330c6c114853908be042c029440f9156145a1fdc79b0f1a1caa1fac6f32cc90fce93e825325b10fa63cb869e859b2be459382cd15a50f9632b842887c7152c1f143db84661914309951687a31fe459343b78bca154a08cc3bd023201521dac5690ab631121bfc2690c310d460eb9530869b0efc0a18052865313c42a0854300aa004480c406580ca018402942f984e254ea03cc079069a20fc3f142f7835a014a16fc6f30a4a1caa16ec2dd05be4914267922c85bf12dc25c923485bb278c92742db8a2a1ebca7493f5140902a6054805285030a0416d815b02ae481216dd1c502b246e2140c91b239d099637282630d661ad434a869700a9098e5c486e4845b17dc11640118022196a104c0110411060e008818284c3) (ReplayFast.packedGroup 6 0x2ffc6918d1d2a92341a220c01b082231da125c20f049510be12991c504ba49521d1c3a31a21094e129826904ce4762125c065049502ee05780bb005d1046208801b2baa341a215d1e504d249f2208c01b2c0d0bfe00d8d1b05fe34721e6cd1b1a3a143c69043b58f221dca1d1d6291a8904ce0958133005d0d6e00d85012c4e1c62130c78f04c10d1e0988129005d0cee0b884aa85f71ae427241c38cee19e40e1428b85162ec41a38bcc830306041da8c4b0aba396a171c1930a9d0b861858314859732e419f8dbe85932dd4659833b1935082e656833b192d047e08f820a85630beca9142a783de1b92151c425005e05c42894299806a542214bc5cb0bae1b92145c34b068a382a0e4c13f005e01dc0b941b5854e19120d7c7bf051a588434d87290cee106a0beccbf197a140c66040fba58e09e48e740d1803a521a03dc7b901a101e607884108037006c03d8838803703ec03d82a121560f4c150807b01f642ac1dd80790392006c39c83a2803701ec07d82a102fa006c0e490ab077601e401f81af052e0a2c10883a12b82029404f8841027a06d2145c2a100f201ec85583bb0745072607d807b054242ac14587390d46006c31b807904fa0a6415881c909650a66215830d003a2cbc127428b80f603ec15090ab0516140414c94590f7a01ec35482a1215601e41ba83a107221a04171865f079a0b24220817f18350a6603d80fb08a20a2c03c86a305320a8c2598343061a150434c429980f60a8485580790722597a145c2a100f603ec85583bb00360a2c3518211287a51c42b0428b80f601e415082b10856028c34782a302b6470a0a0c4d509b903ee150807b08ae03ea082c7c504260a6207dc2a1003618fc0be80fb0f8e1a7c24180fb2ae2006c07d96310c7e14cc1508079003601ec31f80fb0f8e18d4082963102820ac4215801d014609f4127866f2385095632e845a828301ec55982c9172504169f9853b0026521a07dd2f700f7006c07d807b092103eeb24807b8282011407d8105011226d410a80b30b4e04fc00d807904fa185ca2c87850f0e1e8cae895472c6206e4150960502fa0eec1ad80ef0d1210e423d807b00ee19a4616817b0bfe00bcae282430546140408b807906ea0e44521848d04aa0b2c6c1828b05c236446cf86cb0ad6197c9d742e187c253146ca428b983e305460c865f0d9615949d7425580f20dd412a844105161df4375870305c2377c2178dda8883366c6d183e118350a2e22084811d1e3aac6fc86cb0ad60a2c5fb448187c2531474a444198ce31446368c57185e162c33a96370d96159444b84d686b708541dd94e306b614242ac810713350416059801b01f6581410a95d30e4e0eec33483d30282104413e8079061a006c0dc804505425714277941302091046076807708bd04162ac8105026905060a08089136a0d3605f80b30b450c1e2fc85fd147a4b4a100c597249d050607d83d3042a574cb0283bb00360a841a6807f01da19a4ae284ef0e4e0c1c00d80fb2c0a0854ae982a10cd25714208820107a60a8caeb87a32ba205040ac853323850d3606080fb2bae1e8c1e995d1042a574c15082012cbe12cc0a042018c3203ea0a0c20102820b2c5cb8b9d171e07e42b4865f2a390b8660682cb184d050610082cb16c103ee07d808900f2006c2c9827d046a001c30b81b9008a110410782e1028214040b1821f046a001c1a6820f00f20dd409484f70902142403294e302f6119c242854b0ace16822c9c0fb14d2079c044820f27ce32dc00d856184fa156630b81ec89ef04c41b64441890e0a8400d863f02fa03ec044820f0c6a1a7c27b94e306b628043c3821f01b626d413e81ed0ab20bf20a0c141041e0224a44947104fa079c0f6434982aa04920e4d66d03910ac614082b1069211020e4c1c92d66095a2afc2fb075d12ce34782a302aa1042232c7970f121caa214c5ed047a05c21b9d29d103612f495e42c792d2504a07dc0fb24cd0a9e30a8c2a854b1e6c0f384fc84c319742f140fb8542006c31f817d090e10a400d863f0a6602cc06080bf090e0a8400d863f02fa01e434f87870f1a1ee435582a70a7a03ec07880ed0d5e0a944f5941881f7006c05f80fb0c764f4207dc01b054e0a84243863f02fa1a7c3c380b3017e09843f482a1090e006c31f817d0d3e1e1c05980bf054e14f431a825101ca09f412782a5009603ea130c48700360a9c150863f02fa1a7c3c380b3017e14f47de827c81f74ccc8f28075262d006e2ea801b054203ec8968af7012503ee00d92692baa592200dc5d500f20a8400d82c70d3a13c41d1808104c203ec1b94261807e05940b6847904c1115e25992f6874700fc0d7903f0abd0dce163801b0542115a07dc27f00ba03ea190c2af207d0b1eb0c801a81f709fc763879b01f50a9e4f782c71455006e153832100350d364f782cb0d590c86b029266860f02bc2f042a7a86e461212acea918d637f475689e11b4108065b38baf17322f944f08bea80370a842ea801b011242ac03c83a12b82006c15085d5011242ac1088079007e06bc04f834d014a551c14b817d125209fc31081b588ca164a00dc1b5003601e41d19266836b175401f8079054242ac0d7903f127a0eec0da811e8037175407882a11de209fc12a801b07a613bc10085d5007e0f4caeb87870a6613bc0598a168037))))) (q (q (q (ReplayFast.packedGroup 6 0x8b20cdc017216104760b18119843e5662026c11918ea013208cc19b023a18fc08c417d80f6006429c411d84fa0134241804d02fa04742978b250f8a1a7c308817d0c0214bc9f883e900f6006478180b9019211a412d8aaf2cf613fc00f8cca84b722fc3d5831b003e044ca4384fe84a71764a1a411d809a120c08e424b89d2097a0cdc3d3009b066c026807b035f00640d742498776039a0cdc04d00f618fc073804d176e22041c88b4517a6013431f819b04a6006c2c4404d809a092413e828a84932ca413e804d00360d2a11fc1ff0521082e00d8ae6809b0134142853302f90136299827d009907a61e88e06836b50841f5419b8a0209f40bec07b01fe2ca4073414bac62046603d80e7859a0b62026c04d0f8a120c9f982cf0b660fa42b980e706c62b644ff40e7809a5b34458406b83de0862026c0e702ea013430b806b04960922035c0e702ea38cc0738175009a58c403d806b0bfe04641d8842b05b104662e7807b06c615fc2cb82e480d752e4026c0e702ea38cc073817500f6006402684570c720b7ca38963105ea04bc2ee8129291a094c0be864b022e123434180ff054201ac61f849102320de417286c3065a0dca08cc29306e101ae18985a10571013607381751c66039cb18811900d61e5c34a9517068222648f292d9009a11ba035c0e702ea58c407f806b0682308ca58830d03360ae2098c29308b501ae08c889900d6039c0ba81292c62123403d931723ca4b6499a836305ca013425e846f26521a5c0fb814503690466129896a80d7039c0ba812902620bfc03d801901fe17fc18988e1027e01ac32240e780f6006407f80e708ae046411a82fb000e1a5428885a10e36521415c830f0295046607380ff04ba08fc12d811901fe2edc03d801905ea19dc3df8c3f03d22e8208cc7bf00f6006417a86770d3e119c5db804908ae1b1c38d86df0b42034c08c872f04163b34198420b85960b2410587a90aca167c46288f90ebe032c1bc425d81ce03fc150825d05f610dc285842e85f718e403d801908ae1efc1f4869f290a052c17d872a8a17142c12e45118f7e30fc0f482488a1715fc244446fa62e4ccc237932084bb039c07f8bb7047e479403d92d904ba0b667fb8ad2847f094c28840e781fe2ca414580e683370adc444967481cf03fc594862300f606741b191e526661914a5c861525b24c7412e82d908ce09746628ad3198232a407382d3033608fa16ccb2900f6006416c932101d22b5c56d8aa715a22b74aa487a92afa2af41d493110eb61d5cb12427384ce09cc8e543b186820ec454344898a161472224c5f7089208ba19cc663045d03fe19c801b01fe0f4c0d5434b869631da19cc0ff090603fc08ec7c5023a1a7a165c2cb0672122227ac4f50b99164e61685928bc319ec03d959908f233da2d0c2270b41092e3df824a891b07640f3817685bf01ec00c87bf02ea0514a2586f312060b7c0ec86b7091a58f207fc0ff079b006c63b42ff83ae530207fc0ff1dbd092ea6986f506221caa07fc2ff079a006c129861728e203fc125873916410f36215801b0799162663c8bed18fe31ccaad84f086972e0c1a58d2085ff0bfc00d8c77085710ac2c48273085510be93e8eb5262d0f0e1e1805284a710bc12991c08bab078c22d4593964a101c6d4861d066903ee58780fb04de164a2e8d56308b5168e1c888808a232dc466085111979168620d86550cb2034a185c10b0615103e4308707081d166603b967a8b2f524449841218242219400696aa8b2709b48fe458984ce473a2bfc3b1048e2c34124814d1855080610084dc8aeb342c1c38c02836f06dc0d880528ac310ec2dc455f8126030c049851380f6144a2aec1930aa9156601381b90589152e3b281e2896701ec63d43bf877e042c43f410f85da042e085810e882310f42318a6c85bb104416e84d3096515063cd878d0e5114ee63b8d210c4e347a1e1c3e3078514d632985888a3b14745e143458be2329219cc34506722eaa244c4890595065e14981968583504c160884a890f0c7c2af831a867f1e4436285348417082c2438db5067e2f0a289c01b19b2404463b450f8a6a118a145c28b1615140e03d811d10a22b7a08cc7bf023113362668598837f0adc0df432b89a20caa27bc6ff0ae90bbe00d82ee89e307e4a1d44ef8222323217ed6b505f91396013857e823b006c08e42018986080226ec4dd0b2e24ba090c03b024113769b6937309a648ba26bc8dd0526578212ac07b00320952100c4c904010b9649182e487e70fcc57842e5995a2b541698c8a859f1f1448a42cd859a0b3c1728d68896712ec32d936a8937478c134927a89230eac3db410f821e014a105c20b16e50bd631987bf05ea126a243c34506722e8a1bcc379090d0b2e1658bbe891319cc5bc437995e60e1c1bc8ca6890f2fd45ab8bf285471e7c151445188d213ea12ac4e504a911062e894a8882352ac32494cb05b90f0e0b8825880f7030c243844100f602244da820f06b7538c06c80db09ee0d42146c63f1de21ee4278828c80f701ec1ad428dac420a341e181030c090d6e00d835b023a12221adc4112baa006c4f3841106b6575400d80c108a112362f284e500a9104624884110036121c24644918c7e1102246c7bf0d42070c77889a48903183402a44578f7e0a3203dc48700f508ae1c0822a88a3) (ReplayFast.packedGroup 6 0x40cc01e8aaf00360bfc213410f80fa157c03f808500f602cc0c6841300f217b41fd810f0a55063607880ed047a1062087c6f30925036e03e855f010618f403f808501ba03c408787230e36036c012802b0786114409e802b01ba1b6428740db80fa157c22680832c0a036a087c07d0abe01fc087818d072608f42ac818e831b01f42af80832c0a18dc087808500fe03c40c6802f01b7030c4f7801b01b5063667b919308c9043e07880dd021e01f42af80dd00fe03c401283c30106021431e802b03521ffc52a8137010601f42af807f01ba03c4012802b0786085c3ca86c50319085e03e855f004a00ac03c831a83531e5c212833e831b10842f34083816658fc044807d0a66063402480c300f61c9c03e855f010a01fc017866904f603b4078807905360efc03d807d2386020c1f986312ba2089a041c0490105063603e80890339041e93f8fd72631022624280b300fa157c03d808908be08a43938a230e46156418d40898036063406181a90112288c391871d0b0201f42af80ed00fe085c21d83c32a7e0f4c042843309b601dc08387950d8a0c1a044c07d0abe03b403f8217031a10ec1e180c32a7e09ec1df802b07a6021403d82410c62095c11380890faa0c1c03b425781da085c03e843f037614bc11e84c0831b030ca9f821701da06a41e985b90f0a1e340c6807702161fcc18a42278bfe098a0d4c07d0abe089c16a8025018601ecae287f52cda06a4334825714450b56051845e85171e241da408f8abe01f404742398c2a08e213ac4b7104d041631f8a8713fe1404082424d811a2ad44ff852f009108963918264803f3ef41a5824e802f005c00f808e841f016407141ab97262dbc5594177964e0e1c59f4129911a126206dc9bf05aa0f4206cc21701ba11fc07b40d58a6e0bc2044c01b09d501f6060807d0112144c238807d011211ba05fc07b07760b9a03ec07d018603fc1078177136a02fa04bcf7909de2e5203ec0c300f6025c044807d00361ce40d5407d812e022403d807d07a631ea041c10b063501f603d80970112191c06a81650a5201f4119801b0a7612ccae88d1b11fa123463e8bed18f231c463f81f90dd64fe203ec0890106083c112807d0a122c34b1c8b41065d01f6044963b044a01f429680db049a4f1c2eb861f01b213fa06dc089161a02d206cc20f0a5a0cea06ac0f3012d02d63e49412812f083c04b8739016a03dc06c80db06a212cc02289b506d902d604b873900f631ec00d89b504a210dc0778467012e1ce42938525041e054c03d80e5050e09f4391871d0e4a18dc31e8235069a001c08b804502c604a406a821f087211ec0bc836d00960c6469182fb04ea02d204bc09700f6191c76f83cc812f083c4da835b050e03bc23382510a02083c03d80e504fa08d430b80070c8217fc04b83d32c3e5744aeb852907fa0dd418687a31082045ca09817b049e10e4025801b016a1234145849b0d96118a24dcd4315363022145cd4b1a8a531460540b59a62300c4d48d36812f0a1c03d827d0c2e19042ff8235000e03bc4da8501041e126c022816300ee087c21c802f0486006c05a8775012d02d60a98251050e2eec13e8235000e083c24d8163043e0114077807700f6185c32085e9136a00bc02586692b8a006c23d861b04861214294843908ea05ec2ff824108ce140407283751a3a141405a82fb29420e1414587a315363edcb4c8c068a0b43ec683449b850e01ec13e86170c8217fc5dd86230a02083ca5f93e707fa0c7c18d81450b520dd425482dd09350f5e05a83d6891b12342b38565181513aeb498d32875f150c21e4307877a0ebcb5142fb860e0bea24dce011b8231045178e4a860f0a6417a40979a3633ac6838d2117fe025c6914179860e05e2248c22500d200ba246cd450ad6301209dd31902764882119cb25046614a218cc5cd063207da1b4c10b06d208ea240c2e509fd0cce3c69588817f02cc05f813e865f0cbc199861f29dd11be03d82e68157044405585490c5d118e90092cf126a4eba0f2cc7f0ad231e208ac1e5022a037a149c2930571115e335920688570064017842b01990f5e68590fb1a610f561ea83d726a10b662c5858f0b2239c2139c27309350a5e14b967105b110be485831e8857177c08a42018a020802214c2290a090f4600c807b13b10f0e015842881af163406b42618f2e0982132c5ff04c909d613a8574876347448eb84cf23910b963c382e48747309462c833d18690bee17d91ee8287050c2ca8576872707ac3cf84608713005ca2a438589d613a41e1438383260b621bcc015155e11421b9c037007646e21b8c823280a3ef21b1c235000d038633888d881bf037c070434b80c2118a1a0c10b04750bfe04c9157097a44e217ac2ff05ea304c95142ffa59e300494f42fb95de47ac25c91f28027004c66142f5899e12dc96142e58f1e1e5c3cd8480836b06d433242df80f600640e18b5885b317942aa42cf87460b3c716838918710b3e1c2838318d1097670d8dcf067a3a420a3c145046d04c60a3813104b90b362a5860080430044029802101be00ba165c01b2cf10b263dc84e50d3d0a4601d838e82971ee40be40a9825e02a2026c04d04fa052a145c3af061a0e4a05acced1a6a0cf468540a9818a02d409f9494814f029c054425f8132234c028425d828e174212dc6672862)) (q (ReplayFast.packedGroup 6 0xd5a02bcae901ce03ac34f8467059600641ca80bf158a033c02b8356819f007c0c68aa505960e54073947b00322cfc0bb8569220a321c0d584a7151220f44448243068d02fe165839515d2039c075801903121a6c31d86350261015e31d83bd0736069c0be8293023d007e00f8501038651ec57480e701d635a459382cb003222c405f88b11c0e015c70687b903c215b202bc0cb1862080c1dc80cf04a215a427888c3118a556c412887d0ffa37841ca82b9051205cc2338479087210b46ff95050cea2cb41618e0508e6035c27086eb00ad05ce1ca8293026e21dc0bd81a3022e0c0a00fcb2715d2039c0e180eb03b21a7c3e28e0700320b2c2b6869d0c6a079c0c881e901d2188c3c3947b0172032429e8db1003e0b6c0d5813f04fa020404c817303a6075c5c687e7084204da0f3ce071c1a15947004191964e2ba407381c301d6076434f87c51c0e080c3c2878728f60b2c2b68e0d0f4a35a406780190b4a0574618955b1bc20e541498191026e032443b82450a7a05ec0368db127de08fc08b94730355076607382cb03862ba407581d91c1a1ee40f0c3ab02361a6a0ecc0e715d207640ae82cb18622ba459384671eba556c6f083950ad2070ca3d87a501ce03ac6b480cf00320ae4122806d0e9e0e541de828704821a5c31d826502622dec18b81d303be0da20e1c01915d2039c360863f038507660ca8e06831b039c0ca8ae882bb032c16541378d3a573c31a845a826b083c15140ed89f613e430e840a81a309442af40bf817e1ebc3d88e06817f397c3da8e0a806300c40664099868e56e2011c67f08ba18543108137004609fc04c40238cfe11840eb845d026e02fc30a869d10ae008a05fc67f08ba188430a827e8133140c896404386360d8446e4009808600249084043a42209a413580be8013006c0688bbb086e494c07691bf0086494404c92410d1610ec9278135249616740048e5d06a6320cab2413581da46fc1f885d30b96494492992410d1610c409a843b249e48f4021809900123f4c92282e3174d002607691bf0086494492992410d1610c409a808f04a248f490892390c12002410b4135a47a490404c805f09c6411c91c40f184f21c3c0ad948a81db03c407480ec81e34944929868d0036057404c8b3a81db10dc9204099a42202648df82690036111c01a822f1022507c929868301da505c91e40ed81da10c491a40ed813246fc1bf925281a3115491a4099813203440c6923481a30344469921081a30264ac840bfa37e494404cc0992c7e48d204cd2110fba4892044c0d107c901fe1238241049d0146017801108d233240444049885a1972003c00700a2001c1c68098800f001c02481eb03b210dc03f404981da0eec0118007817e001c7198540800f001c3c681d9086e1582003c0072c7e02fc3c680f10bd6067402440f18f2a1e7c0f581e10f3605acb3b8437009210c421d8a870aa6118456c4007800e08d4719828481db1e7c3c6869b0f3e03b40788049017e001c11a8045009a0fec0e082a511622a1a078c007046a024c02640ed84a21a0c05f879f0f1a006c34f8437013201440bc83cf1022507c21c842d1fae46cca0b866722661d5489040bf817e03b412440bf817e03b600382350cfa079c33e80ed0e4617fc00382350f36011413e816b01c6093429980b32ce103b633e80ed000e08d4078863f026a079e014827c826b0eec85540f1862619f412880f12c82097a078c1e70f3e1e343cd80f107ba13ec10c8ab7066503c64ff804881c7011409a83890052038a076d66101320944150845500a1038e07880ed0b320d8c071429b927a0174071428b82d60e2449e85332cf6016c02c820d05ed098e03e801902c2169a12bc0270dbe1102120c635050d08f63019676845309b41a442278bf600d41368230842f006c1a285c8838300a45be41b5803603a451a41a9808205ac557418f807e023a08ec16900fa04720c6c4370d39024e014816b01250486268803302420caa0c3c5f50369057603d8ab882a314cc0ce927d243e4c5c159932e823f1d9c3b181ef0ba9046e21c817c821f01eca5c80930099042e2fb833881673c542c183ad0eea2e0433680b32a223c542d88583075a0704abb828b0f76031c01385df17021dcc0ef83330eea2db4290838509fe1b8c2978405092902ce059842d2a2103de45d83ec81c709fc2af40b3819602ca06dc593109502cea88848508ee15f42c181b9016e0ccc3ba95772c7a02cc022801908d213fc08d8187080a038a059c58303723c543ba8b810cd9022627e84f90f0e1e3c2a98258810b13d402940838bfe01542ec82a680ff01f42af80f6805714540ff8aa302b900a6b1f80f3010602cc38d8723018203c4076807d0abe022404280290b3215641bc8489009100a604180b30db21b7c06080f101da01f42af9605047a00ac0b884ab018611340148026805701f42af823d01da020c31e80b30e3e1c6c06080f10c6e022403f808501b600ac085841b062a14d41c184df0879036e03e855f010618dc06d80b30e460fd4087807d0abe08f4076808304f602cc36f80f101b6581403f808500f60cc418a8151023e087c0178b1b01a6030c1b387f2821f01f42af8229089902ce06080db210e01f42af80830112043c059818c821f01f42af808501da03c408785990e02026402882ed22ae) (q (ReplayFast.packedGroup 6 0x10b41f68865102e089c07b919b0532448a07bc09501ee420a0a0c0951f4e03dc7d94137849606ec04a90df0282434a061c24b0376025409b90df21a6030c0a0ccdd027b10b485e40c3826e3b8412590d30186025426284d309724334799813d219104de061824b012a04dc26784bd049209a477f9165027b5a6c0d4811980b6016408c4137849606ec09b919b1f4e00f414c82aa826f025409b803b01ee3c2c1428095007603dc0618141235207147fc803f027a44241528286827b06ec0618019049616342c5869311e6017c09e82e3011a148c7434141807e025401d80f7003209fc13191892212017c046815302ca05b40f18141005d04de061821d026e0abc158803d04b10ac60dd809501ee098c7b08f0b23121a1c88442af812a46a47d6803d01ed04de061821d026e096604a8fb31f423c5c7648cfb2d36550445c805f1eda1f341438f8a826f06ec04a803d01ee3d8478591892d3a071409b805f1ff20a8488487df1d120a1a10ec095043a3c2c7d9803d04b246a40e28ff91066420a10ec0950bf233ec45e821c818706ec2c8858b0036121423d80c31a4d0aae216912281ef17e407b42a7885a4472152c7cf28150a8e2168eec81ef03dc67d426b814a028c135429f806e00ec76142658b22163c2c58519114a22ac3e6886104c90a6648f8cf4849710e40ddc095069e092c14c829f063a0a8c1d284c909aa0a741d981bb03520e74219835f06aa0cdc67a940d044d0a8e21d824a853f12f414f429984960a6414fc43b07490a661258095069e17cc1aa803d07da216c4338cf5052710cc19b424b812a0d3c1be829305320e9467d88bd10c2092a14cc37d05260d3c04a843119ba0cda149c34f012a1d542f984cf09a60e941d98e33073210c419b868d0cc10a2e2c8858b1c8e11dc71a42898b22162c73542878b22163c1e24285a3120254264858f0b163b4443088ab0a2e1c2c84140ab89ce113c20482d9015616c4008427f89920962135d00d0ca242f2134c4c91a55099679283f884b3163c2c5825884c73b4412fc7cf086909662078ed0849b093476482791f590936137826d1e09092e41383548493133c26a8f54812b02548da41bf99ea4f540a44095812a3ee20ccc5910b1e32d204ac2eb012a20344338cf50331025604a80350bee006c46f40959e220bac04a843721c902561758095033310b489a4095807e0bac07980950b2216342c7864d082a21ec439881710d20f3c1288b7d031e4434025805d07fe183c7ff409585d616442c6858b05420aac15a842d204642cc89a8095086e06e40df864d033243948d18415001215ba123c87119e909162068459039d038603e8019010e0204070424181d61a7a11fc3ab059210e40a58356831b06341854051831a014211dc18d0ab508de0c68262846b0634190422b831a0a2a042c18d0109020e0c68082844b06341124223831a0e1210fc18d0681033e0c680ce828f06340a340c5831a0312035c18d00d500860c6802083ef06340fb41b7831a06da0e4c18d0391085e0c686888413063423a4205831a0aba101c18d065101960c6806483fb06341324011831a00420f7c18d041107b60c6825883d7063411d41e9831a2a5a0f3c18d046d078e0c6821e83c306340f741d9831a07b20e7c18d1081070e0c681e2837b06340e74171831a05c20b0c18d02c1040e0c6810281a706340694077831a01da02ac18d00a9014e0c68052835f010479e41ab831a06b409981b30021069e45f82188273161c219855c8013134400440a7831a029c14f40e1831a081c283402b8a2a13c446389050ce2232c46185690b161eb41a18b2b0dd604e41e394e92c6e4f4c070802b0c16189439982228347063427381fc828303e40a04191896254ea004c4cf001105be040816e81c30ee4070418d8776007a0c4c4e70a51060e273966e82fb03a459f417789ba133410084d1275105ce136965682bb595c006829880f313a42944007800e01e208ec007023905262fa941682870c9c0a140978a46025a09bc007030504c600381bc8137001c04d411f87b20f5208dc045019a04660d9800705ed039e0ef841081af0b141bc40cf849607da062c769059902fe00381188153116c211825480af05fc3d383b90456500c34882bd1089007e00f807b0036030c877401f95d2039c00f863f035d007e57480570f721e1c00f818d154a51ec05f82d3167e02a40ae8ac5018a033c38a81aa819f15a410287b10562548c58e82f30e6e3dd442388431196213c488850d28461c2c3af40c5803e02fc1698ae900ae1ee459f818d154a0814a3d84a71612468459a40a995d2015c3dc801f017e0b4c59f878501ce0b2c0c68aa528f61ec400c8375070e0dec4708ac5163a03143b8829314825adc09b83011612119c017823f0356020405440bf80ae1e143c382cb017e35741ca80cf04363542067c01f031a2a9457480570f723614102947b067a46846bd40bf95d2015c3dc8d85003e0634552947b029235ea02bc0e70596007c57480eb0d3e015c169869b017e36141d5811a817f039c57480eb0d3618ec00f805705a60574608869f08ce0b2c0c68aa528f600641c385691eba4414643955b03560cf46ae8d51072a0a4c0a140578596032c02b8b1d15d2039c075869f08ce0b2c00f818d154a081456280bf2aba2cfa05fc3ab0236) (ReplayFast.packedGroup 6 0xf4045831d011e130c001408f8b1e162c7b888268117163c2c584b100961462020c355001614042c7858b1f5a3e6c25880411d9200dc025851902b63dea025c58d0b1e2294455888d10c20ab424b404180023e2c02280290082017c843809b0032059c22981c88017002c1aa8f9b09620a2a020c00101e634947c5400b8016011401e8041009603440c8404b800243d418e805f2d1101062f7858f0b16054c1f588611156146428f84b10e1e41a2005c09500163bdc2588ec9104e216c446810106223b52005c5ef0b1e162c01b800b07da2184455851902b60be47bd400b8962130c18e800388724592000c001008204f40058003053a0e641ce85ef006e03c41af40038002010400181a88083000405585910b1e00fc020808b22d60e647ad80f30212006404783f90096026c017408f8002022c00183988117002c04580410b1e162c2f78609086a21b43e688ab11b6023c1d9835f0e1e1bdca40851f06ee09440a981ae811f10d4001c00b027a10e421680028117002c000813d230610d43e681731f4101060058001027a010414e91830186134413f40418016000426580c31f5a002c26580c3000217f4132815920f9002e0008047074a436412f8434800304f4023808b0872000486690d301ee21cc434828700823f3c799808f038a3b82000c08b085a10e409e800100071f3442d800300164472001c86b10ea16442c680030b7e1052005d12f224617d426183e68003022c21685910b1a163c0cc828707f20fdc00580010b7a0fac42d8867082e3bb40e28fd8811704f402385910b1e0e9414e834f0bea0a3c11a803f00520cdc219837d09860f9c132885b02a61f3414383f906ee012c13d808a851f011c1d2839d0bea42040cc4269901a219c07b42358b22163c2fa8cf50006219c1fc885b276d089e67a887106b104f6023813d044e08d4770819904bf21ac43a80f7885a03dc86f4235844e04f40238095085a437c85e8cf510e621a414384351f9e3acc86c4231813e028411a4227827a089c2f782310869089e09e825f10d61f3443a885b06b23ecc67a822684bf16442c6858f03320a1c1fc83f70016000402585bd07d6216c433841704d2097c04a8fad1d663db2134c2a30279097e684818e84631f34001885b044f0d640e5c42d1f2105ce42d8358827b011c1d28173073a00dc09e417383961f3442d817283970254143843504bd05ce02383a506b20d5209ec1990f9a216c1f585f5069d02ae0558047808e553c04a40ab839602ac1138f32815704f405581cb219a0e942c880fd19c2225444787f110d20a1c7e78173046243640798c931dc108c61438fcf0b22163c0b990d9046218240a985db07fd05ce04a8eb31dc2437c82a81551f0a17dc0b942318b224364649829b1dc104f60e583a5044e092c25d813c844f02ac0e590cd074a089c0808895111e205c43482871f9e08c414782691dc10a3e1d280950b22163c027965b07fe436430385ff0e461904142c4830a6508c62c8858f02d63b8482a8f85009e09b401a83ff0b7a08c2113c095062240aa055c1cb015612bc25a824b051e04041138437027b10e486940ab8396163c2c5813d111e21a44538287051e0a141d28f331f9e02ac7708519007e03cc3164285886e04f4448887508760df42c88431050a0d3a147c89110ea223c43481cb0b22010421b843b069e0df42188285a03e0cda020c4350082436209ec1cb012a16442c6858f19c2126424b800f001a171c2e283ff10d621d420e824b2cc204f41d24263812a092c188902b086e0d92125cf33086e0eca0e5c5910b1a163c12584b104c6126424b80050395098e2c8858f111e224c434886107ee0fe42de8f248497092c25b8263053a09fe21c917c84c7092c25b84bf04fe040444a888f102e21a41314227844e025213fc09504fe0a1421c8226850b0254188904084ff0ecc21c8f5484b30c44822424b84b2216c43287cd111a205c0cc8287086a338412542598b1a163c12c8499092e00141564259912a223c40b886903320a1c12c84350497092c131c435050e0254131827f0e463acc014822b1e3909fe7ad83991fe609a6079954084c70a1c0cc8ecf035202542ff872329723c2c7648251007a291a12cc88f10d20a1c0cc8895102e0254061824b04b23c1476785ff0e4652e478582510bea3f2c764425f86ee3acc1cc42598076030c4478869050e225440b82591fe601747d6818f0bfa09447e54259850e07141f78ff884973bec7f481c52305072e00685c118ba0fe20e3c4cb09863d520d1c4e71e42114c0d141a5897e33820c5c58b0b2239ac04a86b70d8e1dfc0e581c70ef6062ca4c8c4f034a37ba124d3d702010246048887a834b0e040d2422786220d920e1d67106390156276805481a717fc34b80d30386191210ece4f08ee38da047c4c7015501062c8858f050e06641fc8fcf1dc2012c13d8041011d06eeb308094835310d40cc8f0482031ac4080849e828317bc1f641378b1a162c268803b0bea2c4a061c25f1f8d025604a8437037502ae2c7858b02ae0a3c0cc40958376025406180ab21be3e1409b880d044e415209bc867085a03de67a90bc815703dc061824b0376025426784bd04d2466c8b28fa7026e20343e68867033233d487e80ab224504de113907681ef092c09b80c3006e050404a85f90376)))) (q (q (ReplayFast.packedGroup 6 0x404a8013057e0d5402f800707660f04406888d034a0c747e984e703063c840868111004611640f482050119001e0c7816b2d36156407180af000d004e008800f0002005401d8f392d3a05ac08c801280770044000800f002a3e2c1e0881510c600ec26880528077003c7e38010802b03cc1188019007e025421c805f085a2df4014969d005e09440a9816d01f2068c020803b002a523c7c882991f6501060798019007e3d5478b8f4b096e02aa00ac5ef07822034b2b886709a2448c67a919a8023003c00180012306440c1cc8f051f5a10e402f80f3007e17f45be91952d3a023400c823104a23d6c0a9802f09a215c2007c001012a002c0079643074a42dc7c2805f002a5a7443d8f3320aa205c1e090d8801f025411e8ee0801b12fc671890e8017000c14e84372199000e00580410006003426581170a0205d41408bc28017000c02880411db60564008804b1e0a185404a85ff073a003426585910b1a163c2c5801b04ce0d74b168125094a3b5440688151dee003caf08867115a192c28d841d0e023bb4005838b00990146001800d0996055c047404b8082000c00684cb00c6055c4098ec8808301441aa80410022000c00684cb007603cc0148153085a012c031c003001a132c01d858f0b163dc40a040518082000c00684cb00a2204c1cc40518022000c00684cb01e600a40a9808e809744a414c91a8808300fc008805f00060704128800d0996006c7eb801100060034265803b06aa3ecc11c82991f2100460008003001a132c7c5808f02b24162006c001001a000c02383a500223b8401f80f316fa006c00a887b102e3e14128962c802b03dc1d24011808e3e14001905504da0e9400d82692c59000e001824b000600440d98041002a059c0dd826b1f0a3b8482a887b006a09b440b8a4721bd01060d980950116011404a807d02ce084c00c8041005e0424b30808480830254b30804b00d202541d28085009a1adca48840309150046001804b0a02018c03e8019012e01040d68011024d0106001806300fa00640228501012e04fc0258095017e0a8404c81bb074a3e14042842d01ee1adca48963d0212010485e886721be014401788e50bee4fac201818a810b021404a4099887610e41d24097812a027c05280a1039e0c44b478097087609ac86482492055025e2c8858d0b1e162c2a78e6f1d2e11dc2da406380c602dc00a4063812a018c045d661012a01145578085a1920c4481583a5049203da031c04b0372009c0d5404b8002003685b8437057d000e2808001012a000c35b800d008a524402580630082078c042814509e6424c0dc8aae8083011404a80630d6e52440208019021200bc045944b046e017c04b408b808200640228063156e2abc2db81ab0f0e285a042c0950d6e52440008591014a028c18881e309e63e2c816900f025a43aa031c213041a2aba025c0950d6e52440208019021258f402280630622012c0e981b3155e059c10883130802021401780a50a02162c05c83c9059e03fc6848f80810b162c7ac82a1010a022c21694f91192425c85682271f01022e75a8354810b162c21c857911920daa031c0950d6e5244020801902120114000809f01be00bc144806309860afc029c43921f9012e04a86b72922010400c963d008a1404000804b03ba02840d681930a86046c55782a12896017c7c590fd09861f5a025c0950d6e52440208019008a1404000858b00a602140e7814d09e611a406b8ab702623e2c87e88e70372403c2619093055234c2020c109008a01f45578559035a06cc05d8509029a014a006c003000202541d98f39001a03d407781710036010431481c72cde1b742a184f3042d010607780f501e616442c680d91a3238e452480bd016206f471a8543038d00361d9858b001a0104723400d801a3b0c02580011e720ecc00185910b1a022c71c8e35038e16bc2d682028117000479c83b3089e3cfc7b08067848e244a025c3b30b22163c2c5821c801b0ecc00680418872071a006c0011e7200a40a9808f1e2d000e000858d0b1e162c0018f4b1e7212c400680410052054c0458519000a04a4452404180063b0c14f8f4b0116056c795402980be24f2006c0031e9612c40008f39076602542c7858b00f603cc14f804b0a2e1c040058f5b10263c5a005c5ff1709000e00080950b1e162c02085fd0052002c2ff8099104e216c430888d1156145c001870101ca01ec0068b8521e900362c6858f09320034382400380520264001815b00ce0d7a04cc0030052056c258906880cf006404a800b0bfe000c014815b00820114000858d0b1e162c413885b10c2219c44688ab0a2e1c0404c90f50c2a019c3208239290e0e0c23e8e54813300042c8858d0b1e126424b800f0b8e107482c905d00ce08e2005c0030052056c005907c8053140400580410052000c0a9809901860c7204cc50100160104014800302a6026c2588098818712c404d4029818600a40798398818701ec00080951e0a3b9c2ff86150c860dc413e409b807a000404d8f05073a3b9c03382390185019e00e806681370004adc805f057e026c87a40c39dda0a64785406780ce018c182811a81370064022809b015700042c8858d0b1e10b4413885b10ce223424c800f01f2105c017805f21d5026600090f51dee45ac014805f0136006404c40038082) (ReplayFast.packedGroup 6 0x7ac10f80250089011e241863f0a51011623c820e808318fc1424021804201ec009816302d2078c00c804100c20d1a020c63f008a01ec00980210082032c0b4803b0a5203ac0b181e31c66082403b8491008e0fa42b68a43009615241d7404b8956161c2ee80e6808f01dc0f1863b0c6a01ec00c8697087210b411184ff0902123c0cb82608083058c0b481e30032047408d8061024d00ee01d88b0807f1f1424182408043004c00ec63f032a14ca00bcd1d17fe005667c955f1a45004e00b80150c7609ec01081d503ae0074009807f1d7e504c2c985e1061a2382009c04500f60064017810901da114400984790fcd007601081d3002a011431d863500f6006400e824300d23d6450b841f07d210e421683b704c258f415b84d7062d008600a804504f618d4a25802103be08ea010c04500ca00840f1814f00fd008603284292826076200ac635002e06b40d9804500f6006400a8fbd058e053c0104015836606b40328014802f38cc13d82510d060414411801b007e11548f6937126a60c942fb804f0c9a06d400b9358807f473c94e92c9254a00dc0c3804f0c9a01d495680e9002f10b451c40159d7e093a005ceb300f61c8c2ff800b0126180445f810f002e069c33c861307b603140ed82e080171c8c00587c5002a00ec03540158016005424183e8802b18d403d80190e4617fc36d81ee801718d4759807b00321c8c2ff85290a66002c0a280872ca20054416803b00d659c411287870f0a290c217903b007e06c408a81b6807f22142c34015801600543cb80468017002c0a58047061e0102005ceb30e4614ccb28963102da02040438529028a2c94128964300f6006434185010bfe20b401d806b2ce2086461087a30f0a002c2178375007e0a841ca83a9014e06040258231171a05ec02883a300e20972028d20916fe08b4196880d0c9e20ac97192d70d0a4be2025c13b020d011e31a807b00321c8c2ff87b903de020c35b8a331485010675987230a66594404080870a52051403d87870f2e13a40358315075600fe118842a807b290c7de804c807718fc075402789ee050c29740158f721a7c391876b0b5214cc11f8014804717e458240158592003412b84e50f7201ec013843903363d64abb87750ee6120c9f981030bfe1d04294948703da0514240401385ca1084076400d801a004c40486db075a04bc18a8585025e081c1d6957716da0a541cb94a303c6063401f82fd00ba0cd2009c55f1012032c0598b0701fd0046a518b6d052a0382000c0012b2d00362c280c100320eb4abb8011188600340658585075a55dc18480132cbe030440486e300322db42bb873f0cba0294063853c8023202436f801b074e032c00880b3002a161406086310032008c0d981ad025602dc099816100ca09f2011c25102a1005640486e32ced004e1d6959e80230eb42c28184801f016cadc400d816e04ca004c20109ba05dc0049246801715440ee8cb702de021c0d040078c2a1a5c9f9903b185a0132001c5ff03c2116a000c095000e17fc00086150006002c5dd8723074a190400784390021000e001800d2312025400385ff00021854001800d053a004c00a864304a2006c216911d19ea21ec40b83cf1f41005600380950e3e000c006829d0d0601ec31f86950032034c0f085ab0cae006c0df911c802700040038003001a0a7430a80950bfe1904341801b037e0a9a006c00d0872004a006c00d000e000404a85ff0c2a1c8c3208683069e0df400d81bf0525003600680070002185404a860104a217fc39186410aae004c00d82411fae1ee425b81c28027001c00080950bfe18543918641001e0046003869700f600640008615012a17fc2c8858d0b1610b424193f3091e39da006c007000202542ff86150e46190434183551f66006c0df81ca800300047c58001057e014c0008007057e10dc85b803d000643e488480950e46003487a86b7085a0864875874f026e3fc479c82b50626424a006c001057e10dc85b809504ea216c44681a502023ce4188902c800f000400682bf000e10dc85b40078002003488180070e623e2a006c00d000e011c1d2835500da01bc8fb88d2801b004c008800700da164421c800d002a465483e916b049a12dc0119129089e0e2c1418cc68047001c83e82291eb602541ef8258802b003421c80130022001c036859104e20054011912300ce466a011c023096e0be2011c7dd20d10056227838b050632ea006c4390026004400385910b1a163c7d68f9b1f4e003425b8f17008a38d45268e431c8a100c22782e28027001c03680030b1e004c7d08fad1ef6139c0fa82790029004e001800700da004c07d81f503a100561418cbe8027234c008c00700da02542c7800b008e10e486c8f8520aa434c13880112192139c0c181f509520a0c7e7887f20560c8c64c4011808e43640038f8504e217c482a8011008e43640038f8520f62034446810104c500460aa80fd0976595a007c5910b1e139c71b84770a51001e0078003000202542c6800720e23b6c1af905901e610e402f842d005241dcb4e905d02da3cac0d184d1210641a43e58ce0800f003c0018001012a001c77d8ee7073a3b2412684391dfe16ec40a8863104e09d42688ef71d861adcb274007801e004400180071f4209bc0488003053a10b488e8cf52311001e01f8011001e)) (q (ReplayFast.packedGroup 6 0x361e6800d0016001cb18855f000a14cc07f400d8036347a005c3d3000f12cc56f4005800a1f0c9f98251000e2edc8964007800a094439c855f01ba085486b4005800a2edc03d801b2b51001612887390abe1f0caeb83d3000a11b41394005abae50aa001c00300f6001400980290012001c13e40099652007a003d03f001e56e402c811a800718fc01f80eb005218ec31a800504a200ccb3b80090e9e1a5c0ce801b00f6006434180070006192c005800d04b64a74148920a801b4b247eb93708017002c924937109a210e49d3400b8e9e006c12d84390a8d001e00d8683000d00260ce801b0d0607f4003d677087210b4004800726e248bc94e936d26e600e422440079fae4ab4964897d241500160068007005e002c1288011000a4b348ea920f2506055409091d4800b004431f800d01d600140178bbb007e007490480790089007631f800d0036001c005801106e603ac002863500f60064341838f0c96000c3dc8026800b006c00240119a12001a002c0110c7e002c5dd8007003a00d40758179000a4b4c8ea92a9099e00dc1f6885b111a00c400384cf0c6a11e401284072562136427392c10d4e14dc24b40058d06002c5dd8007003a00d4008803b0c7e03ac0bc802f00f6001401b802110be507c0a48eeb0cce112c95992710eb64aac0129293229e0adc573402187da008c17a81892555001601d863f0d06002c5dd8007003a00d40758179005e18ec31a8004802300ec31f868300162eec003801d006a03ac0bc802f0c7618d4128802d007a00168eb83b108962394476888d10c60fb4a05800523720084b2880110a62473426c8fe6805b002c5dd8007003a00d40bc825125a64754267804f005a21bc0a98041257100d631f803f000e2eec005801d005e474431f92cd02f209443418035254e00f6027803707d6061c016885b0b86054c3e694a72cb100d60038bbb0016007401791d1006e18fc07592cd0c6a1a0c0198479004a101c95784e705ea3c22019c63f006309043e3801e804b18ec31a807b00321a5c23c84070112015200ec25108aa001a008c07b003204240238532800f00bc5dd800b0c7618fc31a825100f6006400392a126ea47c400d80eb001a48cc00e8153006205e49bc854d002212949b4815d01f203a49b08697004900c600e8153000e2eec00692330c7e00fc075801b005e4dd4950825100624c241ae852909764da42748044806318fc017863b0c6a01ec00c86b908b600f4610400d80160032003c00b000e0036010804c800f2eec006817900f6006401782530c7e00fc075801b001618ec31a82510d0600d40218697000e0124a52844311da23bc29987e5102e054cb188031253e4724903845725464a540198755009e01cc70f82d31af5012629981470a51010e01a8bbb001a05e400d802f00160944341843d009200c4408941f00860adc05640438036199c021937710424cf2024cbbb005e01ec00c800d04a6002c0254035977600340bc801b005e002c1288683006a01444778817105200c48e49265253203a402482ef05764962024cbbb005e0944005801b001a05e4341805111de205c018929f25461d5422b88eb11e200d421e863b0c6a01ec00c804908b61a9436940519dd6199c979875525e1012e94f91c925464a643aa817c8093192c2108665185a23b447787e5102e00c48e49207252a18ac93c4035977600340bc807b003200bc31f80eb0036002c31d863504a21a0c34b8007085a047c22188ef283e205c018929f2392481c9519265252a4a5c01987550442013c06a809d25361f4407c8024801b18fc0758035001a009c31f80eb0c6a01ec00c87b90bb209040248002806b18fc075802f0296009a018c22f280200d48dd400d814618fc075801b005e2eec31d863504a201ec00c8683095a0adc025874f0f72003418786670482000c0cd803111ca10b444680250c96042c94d9209253e49cc4599296809718fc0758026808f1f14012403d861e052a013c63b0c7e59c4005822500d630841f487c5004e00f2021c7550eb64cfa017c63f005e1f142d48240805f00bc9f987b90c7e14a4299814500160134010949506a22c62017c63f0a6658c4294863b0c6a01ec00c804301b61bfc2c980b504660b0425184a10a86310c2f2857b0792008414b80a9014600bc0648486808710e40238b7707d218fc2948533028a002c31d8635009a008461694951486161cb38853f0942010c12a404788721ee431f8240808b18ec31f807b0032020c3dc9670802300e40084025819e07dc0f683b709d20f8a008c46b102a1fbc406888d0a8a12742b194088017011c0b68081010e0044005863b00f608c4b1f80450d3e1f14012404580f6006433d8134804b01140088047001618fc31a856d010e020403d8019046200bc1f48b77019600942948587094604e2012c087010200bc21e816502da05ac0408529004a13fc81d8a810489011e31f8533002218fc2224045802218fc03d82410f8e0b2a014d631003d0096089831a8023002c13d863f00f60064233963f004a010404380812c6205ac1188439090600bc066801106360dd4280811305ba08cc00d83d6804b01ec01283890d2a1a5c005827b0c7e00a449e805b008a2c940f3822b0f5501162418530804b1a5434b800b04f601ec0b5816d008e2c9418f831b072a) (q (ReplayFast.packedGroup 4 0x34740ff8cd92c0a3484ae88d230e3201ec68f89c72bae1e1c1ba84f10056230c675839119f21cdc005817f057a0002001c007000600240024007800e007a005cafb02bd000e00f801b000e000c005828d2bc62f4c2d182df08ce2ca400b8ae68017001cab8801b0b46002c5948bfe8017001c1e987c70482119c00d8b29168a2b9c00a8d1c800f0044aef8b4507a651045db839f04ee0f2c3c3878503e2074c4c7800b00320074003801304360dbc1798021001a0b5c7318b2b1b890036584800d167900866c18b2b1aa1001e2b4955d000e1454ae3401d9cba2ce416b8d7e80332b1462482d71821004e6f68b1d05ae3572008c9192881003eaef8bfe800f07e4003400d8f4a07cc091851503f5002e7328b3f05ae3612003c19f09e1001600d80070016001400683d318f10036003800b000a006c5a2888723ce001c0058005003631fc00687b30b36003c5e98bff02fe07941c08070801f001c00587390abe140407f400b803631dc006800f00160034003807d042a157c1e580ff2ba2140400882d10036339466f837507420e445ff8cd502fe0f82008c07d001a2da42af80ff0a02001c10a94450f0e0f2c1ba95d10016006c4d38c7d18f231bc63f81ff07420e445ff8c73005605fc0f281230e6e31c402b88c3039a0002007c2e90415) (ReplayFast.packedGroup 0 0x180012bf6007a000c01f0006006c238800f000601f400d8b8307a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36050 : (runProg 6 (evenMask 217) (s36050,get4 s36050 0) p36050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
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
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h87 h88 h90 h92 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z6292,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R Z4368 u87 87),Z6880,(R u15 Z766 15)⟩,⟨Z1808,Z5080,Z1808,Z1808⟩,⟨(R u113 Z2570 113),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z175,Z3689,(R (R Z6486 u92 92) u118 118),Z175⟩,⟨(R (R Z1019 u82 82) u88 88),Z4678,(R (R Z7235 u82 82) u92 92),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2066,(R Z5209 u87 87),Z2066,Z2066⟩,⟨(R Z2855 u87 87),(R Z5838 u106 106),(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,Z6590,(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),(R Z4811 u87 87),(R Z7484 u118 118),(R u90 Z1267 90)⟩,⟨Z2242,Z5360,Z2242,Z2242⟩,⟨Z3071,Z6016,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),Z4120,Z6678,(R u15 Z622 15)⟩,⟨Z1510,Z4941,Z7790,Z1510⟩,⟨(R u102 Z2389 102),(R (R (R Z5470 u36 36) u87 87) u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3242 63),(R Z6191 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,Z6346,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4496,(R Z7114 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),Z5115,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2636 113),Z5738,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3722,Z6511,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1076,Z4728,(R (R Z7255 u82 82) u118 118),Z1076⟩,⟨Z2121,Z5246,Z2121,Z2121⟩,⟨(R Z2910 u88 88),Z5859,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z483 u26 26),Z3883,Z6614,(R Z483 u26 26)⟩,⟨Z1341,Z4845,(R Z7668 u92 92),Z1341⟩,⟨Z2274,(R (R Z5380 u36 36) u100 100),Z2274,Z2274⟩,⟨Z3109,Z6110,Z3109,Z3109⟩⟩,⟨⟨(R Z692 u6 6),Z4184,Z6698,(R Z692 u6 6)⟩,⟨(R u90 Z1538 90),(R (R Z4981 u36 36) u100 100),(R Z7838 u118 118),(R u90 Z1538 90)⟩,⟨Z2476,(R Z5506 u87 87),Z2476,Z2476⟩,⟨(R u127 Z3263 127),(R Z6215 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3587,Z6435,(R u65 Z63 65)⟩,⟨Z941,Z4544,Z7157,Z941⟩,⟨Z1978,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1978,Z1978⟩,⟨(R Z2694 u100 100),(R (R Z5767 u36 36) u100 100),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3756,Z6542,(R u102 (R u70 Z288 70) 102)⟩,⟨Z1141,(R Z4753 u87 87),(R (R Z7281 u82 82) u118 118),Z1141⟩,⟨Z2146,(R (R Z5273 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z5958,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4006,Z6635,(R u79 Z543 79)⟩,⟨Z1403,Z4879,Z7700,Z1403⟩,⟨Z2327,Z5412,Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z6140,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z720,Z4271,(R Z6748 u82 82),Z720⟩,⟨Z1606,(R (R Z5013 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2511 49),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),Z6242,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z6466 u92 92),(R u65 Z126 65)⟩,⟨Z978,(R (R Z4584 u36 36) u100 100),(R (R Z7190 u82 82) u92 92),Z978⟩,⟨Z2027,Z5183,Z2027,Z2027⟩,⟨(R Z2774 u38 38),(R (R Z5785 u36 36) u100 100),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3799,(R Z6564 u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1197 24),Z4786,Z7412,(R u24 Z1197 24)⟩,⟨Z2209,(R Z5324 u87 87),Z2209,Z2209⟩,⟨(R u90 Z3006 90),Z5991,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z593,Z4058,Z6656,Z593⟩,⟨Z1478,(R Z4906 u87 87),(R Z7752 u118 118),Z1478⟩,⟨Z2355,(R Z5450 u87 87),Z2355,Z2355⟩,⟨Z3201,(R Z6163 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z749 79),Z4310,(R Z6791 u118 118),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5046,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,Z6268,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3465,Z6308,(R u1 Z7 1)⟩,⟨(R u79 Z786 79),Z4440,(R Z7047 u82 82),(R u79 Z786 79)⟩,⟨(R Z1813 u100 100),Z5086,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z184,Z3694,(R Z6491 u92 92),Z184⟩,⟨Z1023,Z4688,(R Z7240 u82 82),Z1023⟩,⟨Z2076,(R Z5214 u87 87),Z2076,Z2076⟩,⟨Z2870,(R Z5844 u106 106),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),Z3863,(R Z6595 u118 118),(R u65 Z441 65)⟩,⟨Z1280,(R (R Z4828 u36 36) u100 100),(R Z7595 u118 118),Z1280⟩,⟨Z2248,Z5365,Z2248,Z2248⟩,⟨Z3086,(R Z6022 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),(R Z4132 u87 87),(R Z6683 u118 118),(R u79 Z647 79)⟩,⟨Z1520,Z4950,Z7804,Z1520⟩,⟨Z2401,(R Z5485 u87 87),Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z6198 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3551,Z6410,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4512,Z7128,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5125,Z1923,Z1923⟩,⟨(R Z2668 u36 36),Z5747,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3727,Z6522,(R u65 Z237 65)⟩,⟨Z1081,Z4735,(R (R Z7263 u82 82) u118 118),Z1081⟩,⟨(R Z2133 u106 106),(R (R Z5258 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2921 49),Z5869,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3980,Z6619,(R u90 Z488 90)⟩,⟨Z1364,Z4851,(R Z7673 u92 92),Z1364⟩,⟨(R (R Z2289 u100 100) u106 106),Z5394,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3119 u92 92),(R Z6122 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z696 u6 6),Z4192,(R Z6703 u118 118),(R Z696 u6 6)⟩,⟨(R u90 Z1543 90),Z4989,Z7845,(R u90 Z1543 90)⟩,⟨Z2491,(R Z5591 u106 106),Z2491,Z2491⟩,⟨(R u63 Z3267 63),(R Z6220 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R Z6442 u118 118),(R u65 Z70 65)⟩,⟨(R Z965 u87 87),(R (R Z4558 u36 36) u100 100),(R Z7165 u118 118),(R Z965 u87 87)⟩,⟨Z1990,(R (R Z5154 u36 36) u100 100),Z1990,Z1990⟩,⟨(R Z2699 u100 100),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3761,Z6547,(R u102 (R u70 Z292 70) 102)⟩,⟨(R u24 Z1185 24),Z4765,(R (R Z7285 u82 82) u118 118),(R u24 Z1185 24)⟩,⟨Z2150,(R Z5295 u106 106),Z2150,Z2150⟩,⟨Z2976,(R Z5963 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z551 79),Z4020,Z6640,(R u79 Z551 79)⟩,⟨Z1413,(R Z4885 u106 106),Z7713,Z1413⟩,⟨Z2339,Z5416,Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z6146,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4276 u36 36) u100 100),(R Z6754 u82 82),(R u15 Z731 15)⟩,⟨Z1629,(R (R Z5017 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z5626,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3300 127),Z6250,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z6471 u92 92),(R u65 Z130 65)⟩,⟨(R u24 Z982 24),Z4628,(R Z7195 u82 82),(R u24 Z982 24)⟩,⟨Z2038,Z5189,Z2038,Z2038⟩,⟨(R Z2778 u38 38),(R Z5818 u106 106),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3813,Z6570,(R u24 Z372 24)⟩,⟨(R u24 Z1201 24),(R Z4792 u106 106),(R (R Z7432 u92 92) u118 118),(R u24 Z1201 24)⟩,⟨Z2218,Z5341,Z2218,Z2218⟩,⟨(R u63 Z3024 63),Z5996,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z604,Z4080,Z6662,Z604⟩,⟨Z1490,Z4921,(R Z7757 u118 118),Z1490⟩,⟨Z2364,(R (R (R Z5454 u36 36) u87 87) u100 100),Z2364,Z2364⟩,⟨Z3216,Z6168,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z753 79),(R Z4324 u87 87),(R (R Z6827 u92 92) u118 118),(R u79 Z753 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5054,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2541,(R (R Z5667 u36 36) u100 100),Z2541,Z2541⟩,⟨Z3395,Z6275,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z6316,(R u1 Z18 1)⟩,⟨(R u79 Z790 79),Z4456,(R Z7052 u82 82),(R u79 Z790 79)⟩,⟨Z1871,(R (R (R Z5092 u36 36) u87 87) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z5729,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3701,Z6496,(R Z191 u100 100)⟩,⟨Z1057,Z4704,(R (R Z7246 u82 82) u118 118),Z1057⟩,⟨Z2086,(R Z5221 u87 87),Z2086,Z2086⟩,⟨(R u24 Z2875 24),(R Z5848 u106 106),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3873,Z6602,(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),Z4833,(R Z7638 u92 92),(R u90 Z1324 90)⟩,⟨Z2255,Z5369,Z2255,Z2255⟩,⟨Z3092,Z6027,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4152 u36 36) u100 100),Z6688,(R u79 Z658 79)⟩,⟨(R u90 Z1527 90),(R Z4955 u87 87),(R Z7817 u118 118),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5490 u87 87) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6203 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3560,Z6420,Z35⟩,⟨(R Z888 u26 26),(R Z4526 u106 106),Z7133,(R Z888 u26 26)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R Z5138 u36 36) u100 100),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R Z2673 u36 36),Z5751,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u70 Z276 70),Z3735,Z6530,(R u70 Z276 70)⟩,⟨(R u24 Z1089 24),Z4740,(R (R Z7270 u82 82) u118 118),(R u24 Z1089 24)⟩,⟨Z2138,Z5263,Z2138,Z2138⟩,⟨(R u49 Z2932 49),(R Z5887 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z499 90),(R Z3990 u87 87),(R Z6624 u118 118),(R u90 Z499 90)⟩,⟨(R Z1389 u92 92),Z4857,(R Z7679 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2293 u100 100),(R Z5399 u106 106),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u63 Z3125 63),Z6130,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z707,(R (R Z4216 u36 36) u100 100),Z6708,Z707⟩,⟨Z1553,(R (R Z5002 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2498,(R (R Z5598 u36 36) u100 100),Z2498,Z2498⟩,⟨(R u63 Z3271 63),(R (R Z6226 u82 82) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R Z6452 u92 92),(R u1 Z100 1)⟩,⟨Z970,(R (R Z4565 u36 36) u100 100),Z7171,Z970⟩,⟨Z2009,Z5169,Z2009,Z2009⟩,⟨(R u49 Z2719 49),(R (R Z5776 u36 36) u100 100),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,Z6554,(R u15 Z309 15)⟩,⟨(R u24 Z1189 24),Z4773,(R (R Z7290 u82 82) u118 118),(R u24 Z1189 24)⟩,⟨Z2154,Z5308,Z2154,Z2154⟩,⟨(R Z2989 u26 26),Z5968,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z562,Z4034,(R Z6646 u118 118),Z562⟩,⟨(R Z1418 u26 26),Z4897,Z7733,(R Z1418 u26 26)⟩,⟨Z2344,(R (R (R Z5433 u36 36) u87 87) u100 100),Z2344,Z2344⟩,⟨Z3188,Z6152,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z741 15),Z4297,(R Z6760 u82 82),(R u15 Z741 15)⟩,⟨(R Z1656 u88 88),(R Z5036 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),(R Z5635 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,Z6256,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z158,Z3661,(R Z6475 u92 92),Z158⟩,⟨Z986,Z4640,(R Z7201 u82 82),Z986⟩,⟨(R (R Z2051 u36 36) u38 38),Z5195,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z5824,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z390 70),Z3823,Z6575,(R u70 Z390 70)⟩,⟨(R u24 Z1208 24),Z4798,Z7449,(R u24 Z1208 24)⟩,⟨Z2229,Z5349,Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z6002,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z613,(R Z4096 u106 106),(R Z6667 u118 118),Z613⟩,⟨Z1497,(R (R Z4927 u36 36) u100 100),(R Z7761 u118 118),Z1497⟩,⟨(R Z2372 u38 38),(R Z5460 u87 87),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3226,(R Z6174 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z758,(R (R (R Z4332 u36 36) u87 87) u100 100),(R Z6846 u118 118),Z758⟩,⟨(R (R Z1762 u100 100) u106 106),Z5061,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2545 49),Z5684,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,Z6282,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z6334,(R u65 Z22 65)⟩,⟨(R u79 Z794 79),(R (R Z4474 u36 36) u100 100),Z7106,(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),(R Z5098 u87 87),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2632 113),(R Z5733 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,Z6504,(R u1 Z206 1)⟩,⟨(R Z1071 u87 87),Z4716,(R Z7250 u82 82),(R Z1071 u87 87)⟩,⟨Z2105,Z5241,Z2105,Z2105⟩,⟨(R Z2906 u118 118),Z5855,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z472,Z3879,Z6608,Z472⟩,⟨(R (R u90 Z1337 90) u92 92),Z4837,(R Z7648 u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R Z2264 u36 36),(R (R Z5374 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3097,(R Z6104 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z671,Z4172,(R Z6694 u118 118),Z671⟩,⟨(R u90 Z1533 90),(R Z4963 u87 87),Z7829,(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5502 u87 87),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6210 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z6426,(R u1 Z43 1)⟩,⟨Z935,Z4536,Z7144,Z935⟩,⟨(R u102 (R u70 Z1965 70) 102),Z5144,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨Z2684,(R (R Z5763 u36 36) u100 100),Z2684,Z2684⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3742,Z6536,(R u102 (R u70 Z283 70) 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z4749,(R (R Z7276 u82 82) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2142,Z5267,Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z5931,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4001,Z6630,(R u15 Z518 15)⟩,⟨Z1399,(R (R Z4864 u36 36) u100 100),(R (R Z7685 u92 92) u118 118),Z1399⟩,⟨Z2313,Z5404,Z2313,Z2313⟩,⟨(R u63 Z3136 63),Z6135,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4264,(R Z6731 u82 82),(R u70 Z714 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5008,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2504,Z5604,Z2504,Z2504⟩,⟨(R u127 Z3292 127),(R Z6231 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z6459 u92 92),(R u65 Z115 65)⟩,⟨Z974,(R (R Z4574 u36 36) u100 100),(R Z7178 u82 82),Z974⟩,⟨Z2016,(R Z5176 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2744 113),(R (R Z5781 u36 36) u100 100),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z6559,(R u79 Z328 79)⟩,⟨(R u24 Z1193 24),Z4781,(R Z7338 u92 92),(R u24 Z1193 24)⟩,⟨Z2189,(R (R (R Z5317 u36 36) u87 87) u100 100),Z2189,Z2189⟩,⟨(R u90 Z2995 90),(R Z5982 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z581,Z4042,Z6651,Z581⟩,⟨Z1464,Z4901,Z7743,Z1464⟩,⟨Z2349,(R Z5442 u87 87),Z2349,Z2349⟩,⟨Z3196,Z6158,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z745 79),Z4302,(R Z6767 u92 92),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5042,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z5639,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,Z6263,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3668,(R Z6480 u92 92),(R Z166 u36 36)⟩,⟨Z990,(R Z4660 u106 106),(R (R Z7228 u82 82) u92 92),Z990⟩,⟨(R u102 Z2059 102),Z5204,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2837 127),Z5830,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3847,Z6583,Z406⟩,⟨(R Z1260 u26 26),(R (R (R Z4803 u36 36) u87 87) u100 100),Z7475,(R Z1260 u26 26)⟩,⟨Z2237,(R (R Z5353 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u127 Z3057 127),Z6008,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z617 u92 92),Z4106,Z6672,(R Z617 u92 92)⟩,⟨Z1503,Z4936,(R Z7768 u118 118),Z1503⟩,⟨(R u102 Z2382 102),(R (R (R Z5465 u36 36) u87 87) u100 100),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),(R (R Z6186 u82 82) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4352 u87 87),Z6870,(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),Z5075,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2549 49),Z5702,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R Z6287 u118 118),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z6298,(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z4424,(R Z7038 u82 82),(R u15 Z767 15)⟩,⟨Z1809,(R Z5081 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2575 113),(R (R Z5711 u36 36) u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z178,Z3690,(R (R Z6487 u92 92) u118 118),Z178⟩,⟨(R (R Z1020 u82 82) u92 92),Z4680,(R (R (R Z7236 u82 82) u92 92) u118 118),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u102 Z2070 102),(R Z5210 u87 87),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2859,(R Z5839 u106 106),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3859,Z6591,(R u65 Z434 65)⟩,⟨(R u90 Z1268 90),(R Z4812 u87 87),Z7485,(R u90 Z1268 90)⟩,⟨Z2243,Z5361,Z2243,Z2243⟩,⟨Z3075,Z6018,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z634 15),Z4126,Z6679,(R u15 Z634 15)⟩,⟨Z1514,(R (R Z4942 u36 36) u100 100),Z7793,Z1514⟩,⟨Z2390,(R (R (R Z5471 u36 36) u87 87) u100 100),Z2390,Z2390⟩,⟨(R u63 Z3247 63),(R Z6194 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,Z6347,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4498,(R (R Z7116 u92 92) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),Z5116,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2647,Z5739,Z2647,Z2647⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3724,Z6512,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1077 24),Z4732,(R Z7256 u82 82),(R u24 Z1077 24)⟩,⟨Z2122,Z5247,Z2122,Z2122⟩,⟨(R (R Z2911 u88 88) u118 118),Z5863,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z484 u26 26),Z3885,Z6615,(R Z484 u26 26)⟩,⟨Z1343,Z4846,(R Z7670 u92 92),Z1343⟩,⟨Z2275,(R (R Z5381 u36 36) u100 100),Z2275,Z2275⟩,⟨Z3111,Z6112,Z3111,Z3111⟩⟩,⟨⟨(R Z693 u6 6),Z4188,Z6699,(R Z693 u6 6)⟩,⟨(R u90 Z1539 90),(R Z4984 u106 106),Z7839,(R u90 Z1539 90)⟩,⟨Z2477,(R Z5507 u87 87),Z2477,Z2477⟩,⟨Z3264,(R Z6216 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z6438,(R u65 Z65 65)⟩,⟨Z951,Z4548,Z7159,Z951⟩,⟨Z1980,(R (R Z5151 u36 36) u100 100),Z1980,Z1980⟩,⟨(R Z2696 u100 100),(R (R (R Z5768 u36 36) u100 100) u106 106),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3758,Z6543,(R u102 (R u70 Z289 70) 102)⟩,⟨Z1155,Z4757,(R Z7282 u82 82),Z1155⟩,⟨Z2147,(R (R Z5274 u36 36) u100 100),Z2147,Z2147⟩,⟨(R u113 Z2958 113),Z5959,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4008,Z6636,(R u79 Z544 79)⟩,⟨Z1404,Z4880,(R Z7703 u118 118),Z1404⟩,⟨Z2328,Z5413,Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z6142,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4272,(R Z6749 u82 82),(R u15 Z726 15)⟩,⟨(R u24 Z1617 24),(R (R (R Z5014 u36 36) u100 100) u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2514 49),(R (R Z5612 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),Z6244,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z6467 u92 92),(R u65 Z127 65)⟩,⟨Z979,(R (R Z4586 u36 36) u100 100),(R Z7191 u82 82),Z979⟩,⟨Z2028,Z5184,Z2028,Z2028⟩,⟨Z2775,(R (R Z5786 u36 36) u100 100),Z2775,Z2775⟩⟩,⟨⟨(R Z349 u87 87),Z3800,Z6566,(R Z349 u87 87)⟩,⟨(R u24 Z1198 24),Z4787,Z7419,(R u24 Z1198 24)⟩,⟨Z2212,(R Z5325 u87 87),Z2212,Z2212⟩,⟨(R u90 Z3009 90),Z5992,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z595,(R Z4064 u87 87),Z6658,Z595⟩,⟨Z1481,Z4910,Z7753,Z1481⟩,⟨Z2358,(R Z5451 u87 87),Z2358,Z2358⟩,⟨Z3209,(R Z6164 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z750 79),Z4312,(R Z6822 u92 92),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5047,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R Z5656 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3355,Z6270,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z6310,(R u1 Z8 1)⟩,⟨(R u79 Z787 79),(R Z4444 u106 106),(R Z7048 u82 82),(R u79 Z787 79)⟩,⟨(R Z1814 u100 100),Z5087,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z5715 u36 36) u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z188,Z3696,(R Z6492 u92 92),Z188⟩,⟨Z1025,Z4692,(R Z7241 u82 82),Z1025⟩,⟨(R Z2081 u100 100),(R (R Z5215 u87 87) u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2871,(R Z5845 u106 106),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R Z6596 u118 118),(R u65 Z446 65)⟩,⟨Z1287,Z4830,Z7596,Z1287⟩,⟨Z2249,(R Z5366 u106 106),Z2249,Z2249⟩,⟨Z3087,(R Z6023 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),Z4142,(R Z6684 u118 118),(R u79 Z648 79)⟩,⟨(R Z1521 u26 26),Z4951,Z7807,(R Z1521 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5486 u87 87),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6199 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,Z6411,(R u65 Z31 65)⟩,⟨(R Z885 u26 26),(R (R Z4514 u36 36) u100 100),Z7130,(R Z885 u26 26)⟩,⟨(R u102 Z1951 102),Z5127,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2669,Z5748,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z238 65),Z3729,Z6524,(R u65 Z238 65)⟩,⟨Z1083,(R Z4736 u87 87),(R Z7264 u82 82),Z1083⟩,⟨(R Z2134 u106 106),Z5260,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2926 49),Z5870,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3982,Z6620,(R u90 Z491 90)⟩,⟨Z1366,(R Z4852 u106 106),(R Z7674 u92 92),Z1366⟩,⟨(R (R Z2290 u100 100) u106 106),Z5395,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R Z3120 u92 92),(R Z6123 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z697 u6 6),Z4210,(R Z6704 u118 118),(R Z697 u6 6)⟩,⟨(R u90 Z1544 90),Z4990,(R Z7846 u118 118),(R u90 Z1544 90)⟩,⟨Z2493,Z5595,Z2493,Z2493⟩,⟨(R u63 Z3268 63),(R Z6222 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z88,Z3602,(R Z6444 u118 118),Z88⟩,⟨(R Z966 u87 87),(R (R Z4560 u36 36) u100 100),Z7166,(R Z966 u87 87)⟩,⟨Z2001,(R (R Z5156 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2700,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2700,Z2700⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3762,Z6548,(R u102 (R u70 Z293 70) 102)⟩,⟨(R u24 Z1186 24),Z4766,(R Z7286 u82 82),(R u24 Z1186 24)⟩,⟨Z2151,(R Z5296 u106 106),Z2151,Z2151⟩,⟨Z2977,(R Z5964 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),(R Z4024 u106 106),Z6642,(R u79 Z555 79)⟩,⟨Z1414,(R Z4888 u106 106),(R Z7716 u118 118),Z1414⟩,⟨Z2340,Z5417,Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z6147,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4286 u106 106),(R Z6757 u82 82),(R u15 Z734 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5018 u36 36) u100 100),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2525 113),(R Z5632 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z6252,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3645,(R Z6472 u92 92),Z139⟩,⟨(R u24 Z983 24),Z4632,(R Z7197 u82 82),(R u24 Z983 24)⟩,⟨Z2039,Z5190,Z2039,Z2039⟩,⟨(R Z2779 u38 38),(R Z5819 u106 106),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z375 u6 6),Z3814,Z6571,(R Z375 u6 6)⟩,⟨(R u24 Z1202 24),Z4795,Z7439,(R u24 Z1202 24)⟩,⟨Z2219,(R (R Z5342 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u63 Z3025 63),Z5998,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z606,(R (R Z4082 u36 36) u100 100),Z6663,Z606⟩,⟨Z1494,(R Z4922 u87 87),Z7758,Z1494⟩,⟨Z2367,(R Z5456 u87 87),Z2367,Z2367⟩,⟨Z3222,(R Z6170 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z754 79),(R Z4326 u87 87),Z6842,(R u79 Z754 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5055,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2542 49),(R (R Z5668 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,Z6276,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z6319,(R u65 Z19 65)⟩,⟨(R u79 Z791 79),Z4468,(R Z7080 u118 118),(R u79 Z791 79)⟩,⟨Z1886,(R Z5094 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2622 113),Z5730,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3703,Z6499,(R Z192 u100 100)⟩,⟨Z1058,Z4708,(R Z7247 u82 82),Z1058⟩,⟨Z2095,Z5236,Z2095,Z2095⟩,⟨(R u24 Z2878 24),(R Z5849 u106 106),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,Z6603,(R u65 Z452 65)⟩,⟨(R u90 Z1333 90),Z4834,(R (R Z7641 u92 92) u118 118),(R u90 Z1333 90)⟩,⟨Z2258,Z5370,Z2258,Z2258⟩,⟨Z3094,Z6028,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),Z4160,Z6690,(R u79 Z659 79)⟩,⟨Z1529,(R (R (R Z4956 u36 36) u87 87) u100 100),Z7822,Z1529⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5491 u87 87) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6204 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,Z6422,(R u1 Z37 1)⟩,⟨(R Z889 u26 26),(R Z4528 u106 106),(R Z7135 u118 118),(R Z889 u26 26)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5140,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2678,Z5752,Z2678,Z2678⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3737,Z6531,(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1091 24),(R (R Z4741 u36 36) u100 100),(R Z7271 u82 82),(R u24 Z1091 24)⟩,⟨Z2139,Z5264,Z2139,Z2139⟩,⟨(R u113 Z2940 113),Z5890,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z3992 u87 87),Z6626,(R u90 Z502 90)⟩,⟨(R Z1390 u92 92),(R (R Z4860 u36 36) u100 100),(R (R Z7680 u92 92) u118 118),(R Z1390 u92 92)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5400 u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u63 Z3126 63),Z6131,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4254 u87 87),(R Z6710 u118 118),(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5004,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2501,Z5600,Z2501,Z2501⟩,⟨(R u63 Z3272 63),(R (R Z6227 u82 82) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R Z6454 u92 92),(R u1 Z101 1)⟩,⟨(R u24 Z971 24),(R (R Z4568 u36 36) u100 100),(R Z7172 u118 118),(R u24 Z971 24)⟩,⟨Z2010,(R Z5173 u106 106),Z2010,Z2010⟩,⟨(R u113 Z2738 113),(R (R Z5777 u36 36) u100 100),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,Z6555,(R u15 Z315 15)⟩,⟨(R u24 Z1190 24),(R (R Z4774 u36 36) u100 100),(R (R Z7292 u82 82) u118 118),(R u24 Z1190 24)⟩,⟨Z2155,(R Z5314 u87 87),Z2155,Z2155⟩,⟨(R Z2990 u26 26),Z5970,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z565,Z4036,(R Z6647 u118 118),Z565⟩,⟨(R Z1420 u26 26),Z4898,Z7736,(R Z1420 u26 26)⟩,⟨Z2345,(R (R Z5436 u87 87) u106 106),Z2345,Z2345⟩,⟨Z3191,Z6154,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z742 79),Z4298,(R Z6761 u82 82),(R u79 Z742 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5037 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2529 113),(R Z5636 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3322,Z6258,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z162,Z3663,(R Z6476 u92 92),Z162⟩,⟨(R u24 Z987 24),Z4648,(R Z7217 u82 82),(R u24 Z987 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5196,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2824 63),Z5825,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u70 Z392 70),Z3830,Z6576,(R u70 Z392 70)⟩,⟨Z1235,(R Z4800 u87 87),Z7452,Z1235⟩,⟨Z2230,Z5350,Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z6003,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4098,(R Z6668 u118 118),(R Z614 u92 92)⟩,⟨Z1499,(R Z4930 u106 106),Z7762,Z1499⟩,⟨(R u102 Z2376 102),(R Z5461 u87 87),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3227 u118 118),(R Z6176 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4340 u87 87),Z6847,(R u15 Z759 15)⟩,⟨Z1765,Z5062,Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z5689 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z6283,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z6338,(R u65 Z23 65)⟩,⟨Z810,(R (R Z4476 u36 36) u100 100),(R Z7108 u92 92),Z810⟩,⟨(R Z1896 u38 38),(R Z5099 u87 87),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2633 113),(R Z5734 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3716,Z6507,(R u1 Z212 1)⟩,⟨(R Z1072 u87 87),Z4718,(R Z7251 u82 82),(R Z1072 u87 87)⟩,⟨Z2107,Z5243,Z2107,Z2107⟩,⟨(R (R Z2907 u88 88) u118 118),Z5856,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z480 u26 26),Z3880,Z6610,(R Z480 u26 26)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4838,(R Z7651 u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2265,(R (R (R Z5375 u36 36) u100 100) u106 106),Z2265,Z2265⟩,⟨Z3099,Z6106,Z3099,Z3099⟩⟩,⟨⟨Z678,Z4174,(R Z6695 u118 118),Z678⟩,⟨Z1535,(R Z4964 u87 87),(R Z7832 u118 118),Z1535⟩,⟨Z2454,(R Z5503 u87 87),Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R Z6211 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z6428,(R u1 Z44 1)⟩,⟨Z938,Z4538,Z7146,Z938⟩,⟨(R u102 (R u70 Z1968 70) 102),Z5145,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2686,(R (R Z5764 u36 36) u100 100),Z2686,Z2686⟩⟩,⟨⟨(R u70 Z284 70),Z3745,Z6538,(R u70 Z284 70)⟩,⟨(R u24 Z1130 24),Z4750,(R Z7277 u82 82),(R u24 Z1130 24)⟩,⟨Z2143,(R (R Z5269 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z5939,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4002,Z6631,(R u15 Z519 15)⟩,⟨Z1400,(R (R Z4865 u36 36) u100 100),Z7692,Z1400⟩,⟨Z2318,Z5407,Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6136,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z715 70),Z4266,Z6738,(R u70 Z715 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5009,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2505,Z5605,Z2505,Z2505⟩,⟨(R u127 Z3293 127),(R Z6232 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z6460 u92 92),(R u65 Z116 65)⟩,⟨(R u24 Z975 24),(R (R Z4576 u36 36) u100 100),(R Z7183 u82 82),(R u24 Z975 24)⟩,⟨Z2022,(R Z5177 u106 106),Z2022,Z2022⟩,⟨(R u113 Z2745 113),(R (R Z5782 u36 36) u100 100),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,Z6560,(R u79 Z331 79)⟩,⟨(R u24 Z1194 24),Z4782,(R Z7340 u92 92),(R u24 Z1194 24)⟩,⟨Z2191,(R Z5319 u87 87),Z2191,Z2191⟩,⟨(R u90 Z2998 90),(R Z5983 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z585,Z4044,Z6652,Z585⟩,⟨Z1465,Z4902,Z7744,Z1465⟩,⟨Z2351,(R Z5443 u87 87),Z2351,Z2351⟩,⟨Z3197,Z6159,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z746 79),Z4304,Z6774,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5043,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z5647,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,Z6264,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3670,(R Z6482 u92 92),(R Z167 u36 36)⟩,⟨Z1006,(R Z4664 u106 106),(R (R Z7231 u82 82) u92 92),Z1006⟩,⟨(R u102 Z2060 102),Z5205,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2840 127),Z5831,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,Z6584,(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),(R (R Z4806 u87 87) u106 106),Z7478,(R u90 Z1262 90)⟩,⟨Z2238,(R Z5356 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3061 127),Z6011,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,Z4108,Z6674,Z618⟩,⟨Z1504,(R Z4937 u87 87),Z7781,Z1504⟩,⟨(R u102 Z2383 102),(R (R (R (R Z5466 u36 36) u87 87) u100 100) u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),(R (R Z6187 u82 82) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4356 u87 87),Z6873,(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),Z5076,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2550 49),Z5704,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,(R Z6288 u118 118),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R Z6302 u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),Z4428,(R (R Z7041 u82 82) u92 92),(R u15 Z768 15)⟩,⟨Z1811,Z5084,Z1811,Z1811⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z5712 u36 36) u100 100),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z179,Z3691,(R (R Z6488 u92 92) u118 118),Z179⟩,⟨(R (R Z1021 u88 88) u92 92),Z4684,(R Z7238 u82 82),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z2071 102),(R Z5211 u87 87),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2860,(R Z5842 u106 106),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3860,Z6592,(R u65 Z437 65)⟩,⟨(R u90 Z1271 90),Z4826,(R Z7573 u92 92),(R u90 Z1271 90)⟩,⟨Z2245,Z5362,Z2245,Z2245⟩,⟨Z3084,Z6019,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z645 79),Z4128,Z6680,(R u79 Z645 79)⟩,⟨Z1515,(R Z4945 u106 106),(R Z7796 u118 118),Z1515⟩,⟨(R u102 Z2394 102),(R (R (R Z5472 u36 36) u87 87) u100 100),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),(R Z6195 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R Z6402 u92 92),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4500,(R Z7117 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),(R Z5120 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2658,Z5743,Z2658,Z2658⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3725,Z6514,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1078 24),Z4733,(R Z7260 u82 82),(R u24 Z1078 24)⟩,⟨(R Z2130 u106 106),(R Z5251 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,Z5864,Z2912,Z2912⟩⟩,⟨⟨(R Z485 u26 26),Z3886,Z6616,(R Z485 u26 26)⟩,⟨Z1345,Z4847,(R (R Z7671 u92 92) u118 118),Z1345⟩,⟨Z2278,(R Z5390 u106 106),Z2278,Z2278⟩,⟨Z3114,Z6118,Z3114,Z3114⟩⟩,⟨⟨Z694,Z4190,Z6700,Z694⟩,⟨Z1541,Z4986,(R Z7842 u118 118),Z1541⟩,⟨Z2478,(R Z5508 u87 87),Z2478,Z2478⟩,⟨(R u63 Z3265 63),(R Z6218 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,Z6439,(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4550,Z7162,Z952⟩,⟨Z1983,(R (R Z5152 u36 36) u100 100),Z1983,Z1983⟩,⟨(R Z2697 u100 100),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u70 Z290 70),Z3759,Z6544,(R u70 Z290 70)⟩,⟨(R u24 Z1183 24),(R (R Z4758 u36 36) u100 100),(R Z7283 u82 82),(R u24 Z1183 24)⟩,⟨Z2148,(R (R Z5275 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2961,Z5960,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4010 u36 36) u100 100),Z6638,(R u79 Z545 79)⟩,⟨Z1411,Z4881,Z7707,Z1411⟩,⟨Z2329,Z5414,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z6143,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4274 u36 36) u100 100),(R (R Z6752 u82 82) u92 92),(R u15 Z727 15)⟩,⟨(R u24 Z1623 24),(R (R Z5015 u36 36) u100 100),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2515 49),(R (R Z5614 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R Z6246 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z6468 u92 92),(R u65 Z128 65)⟩,⟨Z980,(R (R Z4588 u36 36) u100 100),(R Z7192 u82 82),Z980⟩,⟨Z2029,Z5186,Z2029,Z2029⟩,⟨(R Z2776 u38 38),(R (R Z5787 u36 36) u100 100),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z353,Z3810,Z6567,Z353⟩,⟨(R u24 Z1199 24),Z4788,(R Z7423 u92 92),(R u24 Z1199 24)⟩,⟨Z2214,(R Z5326 u87 87),Z2214,Z2214⟩,⟨(R Z3012 u106 106),Z5994,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z600,Z4072,Z6659,Z600⟩,⟨Z1482,(R Z4914 u106 106),Z7754,Z1482⟩,⟨Z2360,(R Z5452 u87 87),Z2360,Z2360⟩,⟨Z3210,Z6166,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z751 79),(R Z4320 u87 87),(R Z6824 u92 92),(R u79 Z751 79)⟩,⟨Z1712,Z5051,Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z5659,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,Z6272,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z6311,(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z4448,(R Z7049 u82 82),(R u79 Z788 79)⟩,⟨(R Z1815 u100 100),(R Z5089 u87 87),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2607 49),(R (R Z5716 u36 36) u100 100),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3697,Z6494,(R Z189 u100 100)⟩,⟨Z1046,Z4696,(R Z7243 u82 82),Z1046⟩,⟨Z2083,(R Z5218 u87 87),Z2083,Z2083⟩,⟨(R u24 Z2872 24),(R Z5846 u106 106),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,Z6599,(R u65 Z447 65)⟩,⟨(R u90 Z1320 90),(R Z4831 u106 106),Z7622,(R u90 Z1320 90)⟩,⟨Z2252,Z5367,Z2252,Z2252⟩,⟨Z3088,(R Z6024 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z656 79),Z4146,Z6685,(R u79 Z656 79)⟩,⟨(R Z1522 u26 26),(R Z4953 u87 87),Z7811,(R Z1522 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5487 u87 87),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6200 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,Z6415,(R u65 Z32 65)⟩,⟨(R Z886 u26 26),(R (R Z4516 u36 36) u100 100),Z7131,(R Z886 u26 26)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5134,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R Z2670 u36 36),Z5749,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3730,(R Z6527 u118 118),(R u65 Z239 65)⟩,⟨Z1085,Z4738,(R Z7267 u82 82),Z1085⟩,⟨Z2135,(R Z5261 u106 106),Z2135,Z2135⟩,⟨(R u49 Z2929 49),Z5872,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z496,Z3986,(R Z6622 u118 118),Z496⟩,⟨Z1367,Z4855,(R Z7677 u92 92),Z1367⟩,⟨(R Z2291 u106 106),(R Z5397 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3122 u92 92),(R Z6124 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4213 u36 36) u100 100),Z6706,(R u70 Z702 70)⟩,⟨(R u90 Z1545 90),Z4996,(R Z7848 u118 118),(R u90 Z1545 90)⟩,⟨Z2494,Z5596,Z2494,Z2494⟩,⟨(R u63 Z3269 63),(R Z6223 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z6448,(R u1 Z91 1)⟩,⟨Z967,(R (R (R Z4562 u36 36) u100 100) u106 106),(R Z7168 u118 118),Z967⟩,⟨Z2002,Z5166,Z2002,Z2002⟩,⟨(R u49 Z2706 49),(R (R Z5774 u36 36) u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 Z294 70),Z3763,Z6551,(R u70 Z294 70)⟩,⟨(R u24 Z1187 24),Z4768,(R (R Z7288 u82 82) u118 118),(R u24 Z1187 24)⟩,⟨Z2152,Z5299,Z2152,Z2152⟩,⟨Z2986,Z5966,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),Z4028,Z6643,(R u79 Z556 79)⟩,⟨(R Z1415 u26 26),Z4889,Z7722,(R Z1415 u26 26)⟩,⟨Z2342,(R Z5431 u87 87),Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z6148,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4288 u106 106),(R Z6758 u82 82),(R u15 Z735 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5019 u36 36) u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2526 113),(R Z5633 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z6254,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R Z6473 u92 92),Z141⟩,⟨Z984,Z4634,(R Z7198 u82 82),Z984⟩,⟨Z2040,Z5191,Z2040,Z2040⟩,⟨Z2806,(R Z5822 u106 106),Z2806,Z2806⟩⟩,⟨⟨(R u70 Z380 70),Z3816,Z6572,(R u70 Z380 70)⟩,⟨(R u24 Z1204 24),Z4796,(R Z7442 u118 118),(R u24 Z1204 24)⟩,⟨Z2223,(R Z5345 u106 106),Z2223,Z2223⟩,⟨(R u63 Z3037 63),Z5999,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z609,(R (R Z4084 u36 36) u100 100),Z6664,Z609⟩,⟨Z1495,Z4924,Z7759,Z1495⟩,⟨(R Z2369 u38 38),(R (R Z5457 u87 87) u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3224 u118 118),(R Z6171 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4328 u87 87),Z6843,(R u79 Z755 79)⟩,⟨(R Z1736 u36 36),Z5057,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2543 49),(R (R Z5669 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,Z6278,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z6326,(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4470,Z7081,(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R (R Z5095 u87 87) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2623 113),Z5731,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3706,Z6500,(R Z193 u100 100)⟩,⟨Z1069,Z4712,(R Z7248 u82 82),Z1069⟩,⟨Z2096,(R (R Z5237 u36 36) u100 100),Z2096,Z2096⟩,⟨Z2891,(R Z5851 u106 106),Z2891,Z2891⟩⟩,⟨⟨Z455,Z3875,Z6604,Z455⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4835,(R Z7646 u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2261,Z5371,Z2261,Z2261⟩,⟨Z3095,(R Z6102 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z660 79),(R Z4164 u106 106),Z6691,(R u79 Z660 79)⟩,⟨(R u90 Z1531 90),(R Z4958 u87 87),Z7824,(R u90 Z1531 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5493 u87 87) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6206 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z6423,(R u1 Z38 1)⟩,⟨Z917,Z4532,Z7136,Z917⟩,⟨(R u102 Z1961 102),(R Z5141 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2680,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2680,Z2680⟩⟩,⟨⟨(R u70 Z281 70),Z3739,Z6532,(R u70 Z281 70)⟩,⟨Z1094,Z4747,(R Z7273 u82 82),Z1094⟩,⟨Z2140,Z5265,Z2140,Z2140⟩,⟨(R u113 Z2943 113),Z5891,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3998,Z6627,(R Z507 u106 106)⟩,⟨(R Z1392 u92 92),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z7681 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,(R Z5401 u106 106),Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6132,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4256 u87 87),(R Z6711 u118 118),(R u70 Z711 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5006,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2502,(R Z5601 u106 106),Z2502,Z2502⟩,⟨(R u63 Z3274 63),(R (R Z6228 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R Z6455 u92 92),(R u1 Z103 1)⟩,⟨Z972,(R (R Z4570 u36 36) u100 100),(R (R Z7176 u82 82) u92 92),Z972⟩,⟨Z2013,(R Z5174 u106 106),Z2013,Z2013⟩,⟨(R u113 Z2739 113),(R (R Z5779 u36 36) u100 100),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3769,Z6556,(R u15 Z318 15)⟩,⟨(R u24 Z1191 24),(R Z4777 u106 106),Z7296,(R u24 Z1191 24)⟩,⟨Z2156,(R Z5315 u87 87),Z2156,Z2156⟩,⟨(R Z2991 u26 26),Z5979,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z579,Z4038,Z6649,Z579⟩,⟨Z1447,Z4899,Z7737,Z1447⟩,⟨Z2347,(R Z5439 u87 87),Z2347,Z2347⟩,⟨Z3194,Z6155,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z743 79),Z4299,(R (R Z6762 u82 82) u118 118),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5038 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R Z5637 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z6260,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3665,(R Z6478 u92 92),(R Z164 u36 36)⟩,⟨(R u24 Z988 24),(R Z4652 u106 106),(R Z7222 u82 82),(R u24 Z988 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5197,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z5827,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z394 70),Z3842,Z6579,(R u70 Z394 70)⟩,⟨(R Z1257 u26 26),(R Z4801 u87 87),Z7469,(R Z1257 u26 26)⟩,⟨Z2231,Z5351,Z2231,Z2231⟩,⟨(R u127 Z3051 127),Z6006,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4100,Z6669,(R Z615 u92 92)⟩,⟨Z1500,Z4933,(R Z7764 u118 118),Z1500⟩,⟨Z2377,(R Z5462 u87 87),Z2377,Z2377⟩,⟨(R Z3228 u118 118),(R Z6182 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4344 u87 87) u106 106),Z6864,(R u15 Z760 15)⟩,⟨Z1782,Z5072,Z1782,Z1782⟩,⟨(R u49 Z2547 49),Z5693,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,Z6284,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z6339,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4484,(R Z7112 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5100 u87 87),Z1897,Z1897⟩,⟨(R u113 Z2634 113),(R Z5735 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3718,Z6508,(R u1 Z213 1)⟩,⟨Z1074,Z4720,(R Z7252 u82 82),Z1074⟩,⟨Z2108,Z5244,Z2108,Z2108⟩,⟨(R (R Z2908 u88 88) u118 118),Z5857,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z481,Z3881,Z6611,Z481⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z4839 u36 36) u100 100),(R Z7655 u92 92),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2266 u36 36),(R (R Z5378 u36 36) u100 100),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3105,Z6107,Z3105,Z3105⟩⟩,⟨⟨Z684,Z4176,(R Z6696 u118 118),Z684⟩,⟨Z1536,(R Z4965 u87 87),(R Z7835 u118 118),Z1536⟩,⟨Z2465,(R Z5504 u87 87),Z2465,Z2465⟩,⟨(R u127 Z3260 127),(R Z6212 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,Z6430,(R u1 Z45 1)⟩,⟨Z939,Z4540,Z7151,Z939⟩,⟨(R (R u102 Z1971 102) u118 118),Z5146,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2688,(R (R Z5765 u36 36) u100 100),Z2688,Z2688⟩⟩,⟨⟨(R u70 Z285 70),Z3746,Z6539,(R u70 Z285 70)⟩,⟨(R u24 Z1132 24),Z4751,(R Z7278 u82 82),(R u24 Z1132 24)⟩,⟨Z2144,(R (R (R Z5270 u36 36) u100 100) u106 106),Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z5942,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4003,Z6632,(R u15 Z531 15)⟩,⟨Z1401,(R (R Z4866 u36 36) u100 100),Z7693,Z1401⟩,⟨Z2319,Z5408,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6138,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z716,Z4268,(R Z6746 u118 118),Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5010,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z5606,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),Z6234,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z6463 u92 92),(R u65 Z117 65)⟩,⟨(R u24 Z976 24),(R (R Z4578 u36 36) u100 100),(R Z7185 u82 82),(R u24 Z976 24)⟩,⟨Z2024,Z5178,Z2024,Z2024⟩,⟨(R Z2750 u118 118),(R (R Z5783 u36 36) u100 100),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R Z6562 u118 118),(R u79 Z335 79)⟩,⟨(R u24 Z1195 24),Z4783,(R Z7351 u118 118),(R u24 Z1195 24)⟩,⟨Z2203,(R (R Z5320 u87 87) u106 106),Z2203,Z2203⟩,⟨Z3002,(R Z5984 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z588,Z4048,Z6654,Z588⟩,⟨Z1470,Z4903,Z7747,Z1470⟩,⟨Z2352,(R (R (R Z5444 u36 36) u87 87) u100 100),Z2352,Z2352⟩,⟨Z3198,Z6160,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z747 79),Z4306,Z6776,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5044,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z5650,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,Z6266,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z172,Z3680,(R Z6483 u92 92),Z172⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4668 u106 106),(R (R Z7233 u82 82) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2064,Z5206,Z2064,Z2064⟩,⟨(R u127 Z2846 127),Z5833,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3849,Z6587,(R u1 Z415 1)⟩,⟨(R u90 Z1264 90),(R Z4809 u87 87),Z7479,(R u90 Z1264 90)⟩,⟨Z2240,Z5357,Z2240,Z2240⟩,⟨(R u127 Z3062 127),Z6012,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4114,Z6675,(R u15 Z619 15)⟩,⟨Z1508,Z4939,Z7782,Z1508⟩,⟨Z2384,(R (R (R Z5467 u36 36) u87 87) u100 100),Z2384,Z2384⟩,⟨(R u63 Z3237 63),(R (R Z6188 u82 82) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4360 u87 87),Z6875,(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),Z5077,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2551 49),Z5705,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,Z6290,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3463,Z6306,(R u1 Z6 1)⟩,⟨(R u79 Z785 79),(R (R Z4432 u36 36) u100 100),(R Z7043 u82 82),(R u79 Z785 79)⟩,⟨(R Z1812 u100 100),Z5085,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,(R (R Z5713 u36 36) u100 100),Z2594,Z2594⟩⟩,⟨⟨Z181,Z3692,(R Z6490 u92 92),Z181⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4686,(R Z7239 u82 82),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z2072 102),(R (R (R Z5212 u36 36) u87 87) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u24 Z2863 24),(R Z5843 u106 106),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R Z6594 u118 118),(R u65 Z440 65)⟩,⟨Z1273,Z4827,Z7592,Z1273⟩,⟨Z2246,(R (R Z5363 u36 36) u100 100),Z2246,Z2246⟩,⟨Z3085,Z6020,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),(R Z4130 u87 87),(R Z6682 u118 118),(R u79 Z646 79)⟩,⟨Z1516,Z4948,Z7802,Z1516⟩,⟨(R Z2397 u106 106),(R Z5484 u87 87),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),(R Z6196 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,Z6408,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4504,Z7127,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5124,Z1911,Z1911⟩,⟨Z2665,Z5746,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3726,Z6516,(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),Z4734,(R Z7261 u82 82),(R u24 Z1080 24)⟩,⟨(R Z2131 u106 106),Z5257,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2920 49),Z5865,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z486,Z3976,Z6618,Z486⟩,⟨Z1355,(R (R Z4849 u36 36) u100 100),(R Z7672 u92 92),Z1355⟩,⟨Z2287,Z5393,Z2287,Z2287⟩,⟨Z3118,Z6120,Z3118,Z3118⟩⟩,⟨⟨(R Z695 u6 6),Z4191,(R Z6702 u118 118),(R Z695 u6 6)⟩,⟨Z1542,Z4988,(R Z7844 u118 118),Z1542⟩,⟨Z2479,Z5587,Z2479,Z2479⟩,⟨(R u63 Z3266 63),(R Z6219 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3595,Z6440,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z964 u87 87),Z4552,Z7163,(R Z964 u87 87)⟩,⟨Z1989,(R (R Z5153 u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2698 u100 100),(R (R (R Z5770 u36 36) u100 100) u106 106),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3760,Z6546,(R u102 (R u70 Z291 70) 102)⟩,⟨(R u24 Z1184 24),Z4764,(R Z7284 u82 82),(R u24 Z1184 24)⟩,⟨Z2149,(R Z5285 u106 106),Z2149,Z2149⟩,⟨Z2965,(R Z5962 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4012 u36 36) u100 100),Z6639,(R u79 Z550 79)⟩,⟨Z1412,(R Z4884 u106 106),(R Z7710 u118 118),Z1412⟩,⟨Z2338,Z5415,Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6144,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4275 u36 36) u100 100),(R Z6753 u82 82),(R u15 Z730 15)⟩,⟨(R u24 Z1624 24),(R (R Z5016 u36 36) u100 100),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2518 49),(R (R Z5615 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z6248 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R Z6470 u92 92),(R u65 Z129 65)⟩,⟨(R u24 Z981 24),(R Z4624 u106 106),(R Z7194 u82 82),(R u24 Z981 24)⟩,⟨Z2030,Z5187,Z2030,Z2030⟩,⟨(R Z2777 u38 38),(R Z5817 u106 106),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u24 Z370 24),Z3811,Z6568,(R u24 Z370 24)⟩,⟨(R u24 Z1200 24),(R (R Z4789 u36 36) u100 100),(R Z7429 u92 92),(R u24 Z1200 24)⟩,⟨Z2217,Z5340,Z2217,Z2217⟩,⟨Z3018,Z5995,Z3018,Z3018⟩⟩,⟨⟨Z602,Z4076,Z6660,Z602⟩,⟨Z1483,Z4918,Z7755,Z1483⟩,⟨Z2361,(R Z5453 u87 87),Z2361,Z2361⟩,⟨Z3215,Z6167,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z752 79),(R Z4322 u87 87),(R Z6826 u92 92),(R u79 Z752 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5052,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2540 113),Z5662,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,Z6274,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z6315,(R u1 Z12 1)⟩,⟨(R u79 Z789 79),Z4452,(R (R Z7051 u82 82) u118 118),(R u79 Z789 79)⟩,⟨Z1817,(R Z5091 u87 87),Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z5726,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3699,Z6495,(R Z190 u100 100)⟩,⟨Z1048,Z4700,(R Z7245 u82 82),Z1048⟩,⟨Z2084,(R Z5219 u87 87),Z2084,Z2084⟩,⟨(R u24 Z2874 24),(R Z5847 u106 106),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,Z6600,(R u65 Z449 65)⟩,⟨(R u90 Z1321 90),Z4832,Z7629,(R u90 Z1321 90)⟩,⟨Z2254,Z5368,Z2254,Z2254⟩,⟨Z3091,Z6026,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),Z4148,Z6686,(R u79 Z657 79)⟩,⟨(R Z1526 u26 26),(R Z4954 u87 87),Z7814,(R Z1526 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5489 u87 87) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6202 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,Z6416,(R u65 Z34 65)⟩,⟨Z887,Z4524,Z7132,Z887⟩,⟨(R u102 Z1955 102),Z5135,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2671 u36 36),Z5750,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u70 Z275 70),Z3733,(R Z6528 u118 118),(R u70 Z275 70)⟩,⟨(R u24 Z1087 24),Z4739,(R Z7268 u82 82),(R u24 Z1087 24)⟩,⟨Z2137,Z5262,Z2137,Z2137⟩,⟨(R u49 Z2930 49),(R Z5886 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3988,(R Z6623 u118 118),(R u90 Z497 90)⟩,⟨(R Z1388 u92 92),Z4856,(R Z7678 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5398 u106 106),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3124,Z6126,Z3124,Z3124⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4214 u36 36) u100 100),Z6707,(R u70 Z705 70)⟩,⟨Z1550,Z4999,(R Z7851 u118 118),Z1550⟩,⟨Z2495,Z5597,Z2495,Z2495⟩,⟨(R u63 Z3270 63),(R Z6224 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R Z6450 u92 92),(R u1 Z92 1)⟩,⟨(R Z969 u87 87),(R (R (R Z4564 u36 36) u100 100) u106 106),Z7169,(R Z969 u87 87)⟩,⟨Z2004,Z5168,Z2004,Z2004⟩,⟨(R u49 Z2707 49),(R (R Z5775 u36 36) u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,Z6552,(R u15 Z308 15)⟩,⟨(R u24 Z1188 24),(R Z4769 u87 87),(R Z7289 u82 82),(R u24 Z1188 24)⟩,⟨Z2153,Z5304,Z2153,Z2153⟩,⟨(R Z2987 u26 26),Z5967,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4032,Z6644,(R u79 Z557 79)⟩,⟨(R Z1416 u26 26),Z4896,Z7729,(R Z1416 u26 26)⟩,⟨Z2343,(R Z5432 u87 87),Z2343,Z2343⟩,⟨Z3177,Z6150,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z737 15),Z4296,(R Z6759 u82 82),(R u15 Z737 15)⟩,⟨(R Z1655 u92 92),Z5030,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2527 113),(R Z5634 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,Z6255,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z147,Z3649,(R Z6474 u92 92),Z147⟩,⟨Z985,Z4636,(R (R Z7200 u82 82) u118 118),Z985⟩,⟨Z2050,(R Z5193 u87 87),Z2050,Z2050⟩,⟨(R u63 Z2814 63),Z5823,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z383 70),Z3817,Z6574,(R u70 Z383 70)⟩,⟨(R u24 Z1205 24),Z4797,Z7448,(R u24 Z1205 24)⟩,⟨Z2224,Z5348,Z2224,Z2224⟩,⟨(R u127 Z3045 127),Z6000,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4092,(R Z6666 u118 118),(R Z612 u92 92)⟩,⟨Z1496,Z4926,Z7760,Z1496⟩,⟨(R Z2370 u38 38),(R Z5459 u87 87),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3225 u118 118),(R Z6172 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4330 u36 36) u87 87) u100 100),Z6844,(R u79 Z757 79)⟩,⟨(R Z1737 u38 38),(R Z5058 u87 87),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),Z5683,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z6280,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z6330,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4472,Z7101,(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),(R Z5097 u87 87),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2624 113),(R Z5732 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z194,Z3707,Z6503,Z194⟩,⟨(R Z1070 u87 87),Z4714,(R Z7249 u82 82),(R Z1070 u87 87)⟩,⟨Z2104,(R Z5240 u106 106),Z2104,Z2104⟩,⟨Z2902,Z5853,Z2902,Z2902⟩⟩,⟨⟨Z459,Z3878,Z6607,Z459⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z4836,(R Z7647 u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R Z2263 u36 36),Z5372,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3096,(R Z6103 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z669,Z4168,Z6692,Z669⟩,⟨(R u90 Z1532 90),(R Z4962 u87 87),(R Z7825 u118 118),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5495 u87 87),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6207 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z6424,(R u1 Z39 1)⟩,⟨Z926,Z4534,Z7139,Z926⟩,⟨(R u102 (R u70 Z1963 70) 102),Z5143,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2682,(R (R Z5762 u36 36) u100 100),Z2682,Z2682⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3741,Z6535,(R u102 (R u70 Z282 70) 102)⟩,⟨(R u70 Z1110 70),Z4748,(R Z7275 u82 82),(R u70 Z1110 70)⟩,⟨Z2141,Z5266,Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z5915,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z4000,Z6628,Z512⟩,⟨Z1393,(R (R Z4863 u36 36) u100 100),(R Z7684 u92 92),Z1393⟩,⟨Z2300,(R Z5402 u106 106),Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6134,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z713,Z4262,(R Z6712 u118 118),Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5007,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2503,Z5603,Z2503,Z2503⟩,⟨(R u127 Z3291 127),(R Z6230 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z6456 u92 92),(R u1 Z104 1)⟩,⟨Z973,(R (R Z4572 u36 36) u100 100),(R Z7177 u82 82),Z973⟩,⟨Z2015,(R Z5175 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2743 113),(R (R Z5780 u36 36) u100 100),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z6558,(R u15 Z320 15)⟩,⟨(R u24 Z1192 24),Z4780,Z7303,(R u24 Z1192 24)⟩,⟨Z2159,(R Z5316 u87 87),Z2159,Z2159⟩,⟨Z2992,Z5980,Z2992,Z2992⟩⟩,⟨⟨Z580,Z4040,Z6650,Z580⟩,⟨Z1452,Z4900,Z7740,Z1452⟩,⟨Z2348,(R Z5440 u87 87),Z2348,Z2348⟩,⟨Z3195,Z6156,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z744 79),Z4300,(R Z6763 u82 82),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5040 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z5638,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z6262,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3666,(R Z6479 u92 92),(R Z165 u36 36)⟩,⟨(R u24 Z989 24),(R Z4656 u106 106),(R (R Z7227 u82 82) u92 92),(R u24 Z989 24)⟩,⟨(R u102 Z2058 102),(R (R Z5198 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2834 127),Z5828,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3845,Z6580,(R Z404 u88 88)⟩,⟨(R Z1259 u26 26),(R Z4802 u87 87),(R Z7472 u118 118),(R Z1259 u26 26)⟩,⟨Z2236,Z5352,Z2236,Z2236⟩,⟨(R u127 Z3056 127),Z6007,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z616 u92 92),Z4104,Z6670,(R Z616 u92 92)⟩,⟨Z1502,Z4935,Z7765,Z1502⟩,⟨Z2378,(R Z5463 u87 87),Z2378,Z2378⟩,⟨(R Z3229 u118 118),(R Z6184 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4348 u87 87),Z6866,(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5073 u87 87),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2548 49),Z5694,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z6286 u118 118),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z6342 u118 118),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4492,(R Z7113 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5101 u87 87),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2635 113),(R Z5737 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3719,Z6510,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1075 u87 87),Z4724,(R Z7253 u82 82),(R Z1075 u87 87)⟩,⟨Z2109,Z5245,Z2109,Z2109⟩,⟨(R (R Z2909 u88 88) u118 118),Z5858,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z482 u26 26),Z3882,Z6612,(R Z482 u26 26)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4841,(R Z7662 u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R Z2267 u36 36),(R (R Z5379 u36 36) u100 100),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3108,Z6108,Z3108,Z3108⟩⟩,⟨⟨Z690,Z4178,Z6697,Z690⟩,⟨(R u90 Z1537 90),Z4980,Z7836,(R u90 Z1537 90)⟩,⟨Z2475,(R Z5505 u87 87),Z2475,Z2475⟩,⟨(R u127 Z3261 127),(R Z6214 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3585,Z6434,(R u70 (R u65 Z62 65) 70)⟩,⟨Z940,Z4542,Z7152,Z940⟩,⟨Z1977,(R (R Z5149 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2691,(R (R Z5766 u36 36) u100 100),Z2691,Z2691⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3747,Z6540,(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1135 24),Z4752,(R Z7279 u82 82),(R u24 Z1135 24)⟩,⟨Z2145,(R (R Z5271 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z5943,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4004,Z6634,(R u79 Z539 79)⟩,⟨Z1402,(R (R Z4867 u36 36) u100 100),Z7696,Z1402⟩,⟨Z2326,Z5411,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6139,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z717 70),Z4270,Z6747,(R u70 Z717 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5011,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),Z5607,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),Z6236,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R Z6464 u92 92),(R u65 Z118 65)⟩,⟨(R u24 Z977 24),(R (R Z4580 u36 36) u100 100),(R (R Z7186 u82 82) u118 118),(R u24 Z977 24)⟩,⟨Z2025,Z5179,Z2025,Z2025⟩,⟨Z2768,(R (R Z5784 u36 36) u100 100),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z341 79),Z3795,(R Z6563 u118 118),(R u79 Z341 79)⟩,⟨(R u24 Z1196 24),(R Z4784 u87 87),Z7357,(R u24 Z1196 24)⟩,⟨Z2204,(R Z5323 u87 87),Z2204,Z2204⟩,⟨(R u90 Z3004 90),Z5990,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z590,Z4052,Z6655,Z590⟩,⟨Z1471,Z4905,Z7749,Z1471⟩,⟨Z2354,(R Z5446 u87 87),Z2354,Z2354⟩,⟨Z3200,(R Z6162 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z748 79),Z4308,Z6788,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5045,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z5651,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,Z6267,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z173,Z3684,(R Z6484 u92 92),Z173⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4676,(R (R Z7234 u82 82) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2065,Z5207,Z2065,Z2065⟩,⟨(R u127 Z2849 127),Z5834,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3854,Z6588,(R u1 Z420 1)⟩,⟨(R u90 Z1265 90),(R Z4810 u87 87),(R Z7481 u118 118),(R u90 Z1265 90)⟩,⟨Z2241,Z5359,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6015,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4116,Z6676,(R u15 Z621 15)⟩,⟨Z1509,Z4940,Z7786,Z1509⟩,⟨(R u102 Z2388 102),(R (R (R Z5469 u36 36) u87 87) u100 100),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3239 63),(R Z6190 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4364 u87 87),(R Z6876 u118 118),(R u15 Z765 15)⟩,⟨Z1791,(R (R Z5078 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2569 113),(R (R Z5709 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,Z6291,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36050 ok36050)
