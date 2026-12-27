import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s32664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 8560199070791429079082) (lf 57349)) (node (lf 30239724199943) (lf 7896134288639582126104) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523139655) (lf 860278797688422412) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681444) (lf 882808885621522440) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403029131) (lf 107212853215260) (lf 7453376421863937851452) (lf 10403029131)) (node (lf 134152768077972) (lf 8265123215508996046876) (lf 134152768077972) (lf 134152768077972)) (node (lf 135804116164807) (lf 107758515421220) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 7674647252368028483596) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537345173) (lf 119857707090010) (lf 10537345173) (lf 10537345173)) (node (lf 1548349) (lf 9150512902146787754038) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 891820491177246788) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 7674647256766074994708) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946329101) (lf 981902372551442448) (lf 1946329101) (lf 1946329101)) (node (lf 8486466157489704943750) (lf 981897975981359182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016073) (lf 666609712007053320) (lf 16712016073) (lf 16712016073)) (node (lf 3277113) (lf 1098979471933243428) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335431) (lf 3539321) (lf 8707746006181656166450) (lf 1335431)) (node (lf 10994736874783047434250) (lf 9150593950447406153752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 909804096918732812) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 1062958370958917640) (lf 16980549861) (lf 16980549861))) (node (node (lf 85771370446980) (lf 10939662382) (lf 9003074060844199149628) (lf 85771370446980)) (node (lf 93696104730988573316399126) (lf 963872580610506798) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967193) (lf 860288695038050342) (lf 8120967193) (lf 8120967193)) (node (lf 8389500989) (lf 8707709956493916209164) (lf 8389500989) (lf 8389500989))) (node (node (lf 12282175639) (lf 981868287690473488) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 1135009369001164858) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 909835989198389318) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 8707709960891962720276) (lf 3293453) (lf 3293453))) (node (node (lf 778273) (lf 702645109048705048) (lf 778273) (lf 778273)) (node (lf 4899512329) (lf 1135024762163953750) (lf 4899512329) (lf 4899512329)) (node (lf 15772246187) (lf 828743699054886920) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1044943972181000228) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 10939662403) (lf 7453331383668640809016) (lf 10000375941)) (node (lf 61026049810447) (lf 819740898383806492) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843385361) (lf 1098955282677751820) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781975) (lf 6567707499954620760076) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 102265521045562) (lf 9003074065242245660740) (lf 1204243)) (node (lf 66524816023577) (lf 963883575726948398) (lf 66524816023577) (lf 66524816023577)) (node (lf 794715) (lf 1062972119015325738) (lf 794715) (lf 794715)) (node (lf 1007735) (lf 9002920912068589207564) (lf 1007735) (lf 1007735))) (node (node (lf 101715094462613) (lf 117653515911184) (lf 101715094462613) (lf 101715094462613)) (node (lf 614467) (lf 1117012562409111616) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1044946171204288575) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 7748569341049868779540) (lf 3178789) (lf 3178789))) (node (node (lf 1826967) (lf 83570400280600) (lf 1826967) (lf 1826967)) (node (lf 6107553867) (lf 12818087944) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 111055640756232) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 8560090982201348735014) (lf 3359055) (lf 3359055)))) (node (node (node (lf 891803995751956615) (lf 819744752580083736) (lf 8707773031077955321912) (lf 891803995751956615)) (node (lf 16308986035) (lf 7600959364060951412764) (lf 16308986035) (lf 16308986035)) (node (lf 16309248211) (lf 1004413777510744084) (lf 16309248211) (lf 16309248211)) (node (lf 136905641238713) (lf 909804095509135372) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161436819) (lf 138551552344128) (lf 8707809073069113884752) (lf 14161436819)) (node (lf 33539064422427) (lf 138546787516462) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843423) (lf 891813887665029176) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 909808493555646484) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 123151745286160) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 9298122893429356281928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1098992671106433104) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 1044928579017981988) (lf 3440943) (lf 3440943))) (node (node (lf 15100813465) (lf 9297996766251510611992) (lf 15100813465) (lf 15100813465)) (node (lf 7315480645) (lf 122609103093768) (lf 7315480645) (lf 7315480645)) (node (lf 7986896947) (lf 882803388063301640) (lf 7986896947) (lf 7986896947)) (node (lf 3244381) (lf 7674737338654227218470) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 548869) (lf 3457393) (lf 6936804531906789441586) (lf 548869)) (node (lf 15503646887) (lf 9150512885654113337368) (lf 15503646887) (lf 15503646887)) (node (lf 131405666967755) (lf 801717705861644300) (lf 131405666967755) (lf 131405666967755)) (node (lf 1675407239156768868) (lf 945859281344233480) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 13624270987) (lf 1008895937198424092) (lf 8707755018878469062716) (lf 13624270987)) (node (lf 31339772796967) (lf 9150593952646429409308) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 111057050353700) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 7231952416195958210572) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 1135030264486920288) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311901) (lf 9298276005921082507318) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 7231952420594004721684) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1135024762163740688) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 9150593980134220103758) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 828739301008310280) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 936852081955274788) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 8560199075189475590194) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 9298275989428408090648) (lf 15771984011) (lf 15771984011)) (node (lf 5436465169) (lf 1004417075508805644) (lf 5436465169) (lf 5436465169)) (node (lf 8121147507) (lf 1062960569982205960) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301985295) (lf 900819991971561526) (lf 9002902928456405270596) (lf 5301985295)) (node (lf 135801968418983) (lf 1135009369000722478) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248956272664) (lf 882796792805621798) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141304224719085) (lf 7674728317161321299980) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 1134990677302771728) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 109958679560256) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 945864779774967878) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 8560172037099036901396) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614215221262) (lf 8043483061248158040088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729796874249) (lf 9298167939321234718810) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194667) (lf 909808493555515400) (lf 7584194667) (lf 7584194667)) (node (lf 3260741) (lf 1098989367538040868) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 102265520603152) (lf 7305793459875714990136) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 7379535384781250838556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027440328) (lf 860285395295158292) (lf 14027440328) (lf 14027440328)) (node (lf 2039929) (lf 7305577262904345001996) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 117658683621440) (lf 8560226107782356140102) (lf 5570207763)) (node (lf 1405189058732695576) (lf 1135020364117164078) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 745501) (lf 882810542271004722) (lf 745501) (lf 745501)) (node (lf 974943) (lf 9002947933666353479692) (lf 974943) (lf 974943))) (node (node (lf 101165338640532) (lf 138546786975760) (lf 101165338640532) (lf 101165338640532)) (node (lf 1663171) (lf 1135030259721961536) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1062960575552520266) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 8707908119275567382548) (lf 3309861) (lf 3309861))) (node (node (lf 2214830105) (lf 819738699360550936) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 93464864047112) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722695761) (lf 129749620129800) (lf 62129722695761) (lf 62129722695761)) (node (lf 3162451) (lf 7674674288259443916838) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9739988966106397196292) (lf 83567380529176) (lf 8707800052675719594040) (lf 9739988966106397196292)) (node (lf 12685090995) (lf 900805694897848348) (lf 12685090995) (lf 12685090995)) (node (lf 14161584277) (lf 945837291984273428) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315284664) (lf 1062926485121433612) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182728842672787832836) (lf 963883580894396494) (lf 9003074071839315427408) (lf 10182728842672787832836)) (node (lf 67623924949019) (lf 9150422830154240180278) (lf 67623924949019) (lf 67623924949019)) (node (lf 1843297) (lf 945860937456959544) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 1062930883167944724) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 927851479636181008) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 9298140907827865796680) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 1062964968028889170) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 936846584397053988) (lf 3162419) (lf 3162419))) (node (node (lf 319523) (lf 981868287690801176) (lf 319523) (lf 319523)) (node (lf 7315480589) (lf 115455096930312) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 1044932977064558600) (lf 16577896691) (lf 16577896691)) (node (lf 3318163) (lf 8707800042780114944038) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3178869) (lf 7231970451485188653106) (lf 286739)) (node (lf 1908903) (lf 963853890657894424) (lf 1908903) (lf 1908903)) (node (lf 131405532717255) (lf 846753702135431180) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 891820483057057800) (lf 16980549875) (lf 16980549875))) (node (node (lf 7453250302387237781643) (lf 1116999920441557020) (lf 9002920938456868274236) (lf 7453250302387237781643)) (node (lf 65424767508519) (lf 9298275991627431346204) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272585) (lf 115455096930340) (lf 6510272585) (lf 6510272585)) (node (lf 8389615733) (lf 8560117989505461846028) (lf 8389615733) (lf 8389615733))) (node (node (lf 1237015) (lf 702645106632753168) (lf 1237015) (lf 1237015)) (node (lf 1423205656265465884) (lf 1008908577555349562) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990887) (lf 1044942878508122180) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 8560117993903508357140) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 1117015860944044048) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453641) (lf 8265123247394833252438) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 909804095508938760) (lf 16040960235) (lf 16040960235)) (node (lf 3277117) (lf 1098981670956531748) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 8707800049377184710706) (lf 2483101701)) (node (lf 1941675) (lf 900805692213280796) (lf 1941675) (lf 1941675)) (node (lf 6510223433) (lf 1044912086343737356) (lf 6510223433) (lf 6510223433)) (node (lf 7986896951) (lf 1062963868517138440) (lf 7986896951) (lf 7986896951))) (node (node (lf 9346855575561) (lf 100066497790006) (lf 9002920942854914785348) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 123151745286190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 1044940128051331110) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131196) (lf 7453376395475658784780) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1253401) (lf 900805692213133328) (lf 1253401) (lf 1253401)) (node (lf 70922862567481) (lf 1008919572671742016) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315693605) (lf 1062972120894373958) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 7748524305053594992660) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 9297861658262689251352) (lf 1564833) (lf 1564833)) (node (lf 128107132035271) (lf 9298276029010826690656) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788193594314408036) (lf 1098959680723648520) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 1098992666072973348) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 113260637044752) (lf 8707746009480191049784) (lf 4764803079)) (node (lf 11289920815357227327522) (lf 900805692213428252) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728595) (lf 860290892853379092) (lf 1728595) (lf 1728595)) (node (lf 8121131113) (lf 8707529812508821061644) (lf 8121131113) (lf 8121131113))) (node (node (lf 10134659219) (lf 123156241842240) (lf 9003074066341757288518) (lf 10134659219)) (node (lf 12416639129) (lf 1135024762163740718) (lf 12416639129) (lf 12416639129)) (node (lf 8389402653) (lf 936853737799548978) (lf 8389402653) (lf 8389402653)) (node (lf 2105591) (lf 9003074034455920082956) (lf 2105591) (lf 2105591))) (node (node (lf 1946378259) (lf 102258876825616) (lf 1946378259) (lf 1946378259)) (node (lf 15369576645) (lf 7896134315027861192776) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 1098989367538212938) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 846767993437601828) (lf 3309863) (lf 3309863))) (node (node (lf 2214797329) (lf 8264961083723387158552) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 101161445556232) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323209296) (lf 936839987327189000) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3293523) (lf 8560136018197622521894) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740205143287027277828) (lf 1008895936929988632) (lf 9003056044246666379320) (lf 9740205143287027277828)) (node (lf 16443220147) (lf 8043708243428550230044) (lf 16443220147) (lf 16443220147)) (node (lf 14094467220) (lf 1062930883168428052) (lf 14094467220) (lf 14094467220)) (node (lf 2056315) (lf 7305658327697637818380) (lf 2056315) (lf 2056315))) (node (node (lf 1243008891927830532) (lf 113260637323342) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 103916399648923) (lf 1008906378532094006) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709957996704) (lf 1098983324787834936) (lf 123709957996704) (lf 123709957996704)) (node (lf 8658067521) (lf 8707610881700160389140) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 109958679560208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007083520135) (lf 1117002666804641864) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282160193960349040712) (lf 1062977068226936936) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309875) (lf 846777889042399268) (lf 3309875) (lf 3309875))) (node (node (lf 1400995) (lf 1134990677303099416) (lf 1400995) (lf 1400995)) (node (lf 893009) (lf 129749620613128) (lf 893009) (lf 893009)) (node (lf 16577880275) (lf 882806686598234120) (lf 16577880275) (lf 16577880275)) (node (lf 3309923) (lf 7231952432688632627242) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 7305793456577180106802) (lf 1204357)) (node (lf 32438747488267) (lf 981868289167409176) (lf 32438747488267) (lf 32438747488267)) (node (lf 8191291231262545068174) (lf 891817738975625228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980582645) (lf 1062957271447273480) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946296333) (lf 10939269166) (lf 9002947960054632546364) (lf 1946296333)) (node (lf 65424633258007) (lf 1135007169977434158) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839069209) (lf 129749620613156) (lf 5839069209) (lf 5839069209)) (node (lf 70926889558077) (lf 7305757406889440149516) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3691175943) (lf 83567178874896) (lf 3691175943) (lf 3691175943)) (node (lf 16980091067) (lf 9150485882748046737466) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 1062957271447494724) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 7305757411287486660628) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413228684) (lf 1135043453861691408) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5436416069) (lf 1008923971792142422) (lf 5436416069) (lf 5436416069)) (node (lf 16040943819) (lf 1062926485121237000) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 1044942872669356068) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 9003056040948131495986) (lf 4630618117)) (node (lf 15906349197) (lf 1008892084880785436) (lf 15906349197) (lf 15906349197)) (node (lf 6510223377) (lf 1062954524816015372) (lf 6510223377) (lf 6510223377)) (node (lf 16712130775) (lf 1099005860212703240) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035389073414974177288) (lf 927843788759089210) (lf 9002947964452679057476) (lf 10035389073414974177288)) (node (lf 1515577) (lf 1008916274136809518) (lf 1515577) (lf 1515577)) (node (lf 999919527894007962) (lf 882810541734133802) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609204256956) (lf 9002902897670079692812) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1677893641) (lf 85769423388688) (lf 1677893641) (lf 1677893641)) (node (lf 11806492703664705601568) (lf 981902372551442496) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906709733) (lf 1004417079669555274) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 7674755343157132083220) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 927825091356901400) (lf 1564827) (lf 1564827)) (node (lf 127556839325892) (lf 76972189384712) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584211023) (lf 101158828146696) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 7231889380094826070054) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 136350381572112) (lf 8707755016679445807160) (lf 13355835527)) (node (lf 12550856883) (lf 1008892084880932892) (lf 12550856883) (lf 12550856883)) (node (lf 12470512453668770955282) (lf 891817739512496148) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943288) (lf 828739301008506892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 136350381572160) (lf 8707908148962381332554) (lf 12013723795)) (node (lf 16711622809) (lf 123152819290158) (lf 16711622809) (lf 16711622809)) (node (lf 794719) (lf 1098983324385181746) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 828743699055018004) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 1135009369000722448) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 8043744296414825070664) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1044949469739343952) (lf 15638257863) (lf 15638257863)) (node (lf 3260715) (lf 1062940778772611108) (lf 3260715) (lf 3260715))) (node (node (lf 6509830161) (lf 837753097870065688) (lf 6509830161) (lf 6509830161)) (node (lf 663627) (lf 108864469516296) (lf 663627) (lf 663627)) (node (lf 8255348851) (lf 909820588183601160) (lf 8255348851) (lf 8255348851)) (node (lf 3211609) (lf 7453367402570055188518) (lf 3211609) (lf 3211609)))) (node (node (node (lf 5033271307) (lf 89620667023388) (lf 7674728343549600366652) (lf 5033271307)) (node (lf 16443187349) (lf 8043744272225569259548) (lf 16443187349) (lf 16443187349)) (node (lf 16376168596) (lf 105015306240036) (lf 16376168596) (lf 16376168596)) (node (lf 8255135803) (lf 7231889365801174908940) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 1117010368419266646) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 8265042165009354391606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 936853738470637628) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 7674611227969055965204) (lf 8657969249) (lf 8657969249))) (node (node (lf 18143888187405) (lf 1008919572671741968) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489772093634) (lf 8265105228598277226574) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016103) (lf 1099005860212703327) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 936849882931986468) (lf 3506487) (lf 3506487))) (node (node (lf 1315106069256880132) (lf 8265042148516679974936) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 565261) (lf 666609717040283660) (lf 565261) (lf 565261)) (node (lf 16309182643) (lf 945857082320945160) (lf 16309182643) (lf 16309182643)) (node (lf 3260777) (lf 7674728333653995716650) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 9002920928561263624234) (lf 90117)) (node (lf 10847144907794593103878) (lf 8043708241229526974488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100949364644900102929465358) (lf 860280996711710732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675407239156768882) (lf 891816085010481160) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 11476770955) (lf 900809546141335580) (lf 7674737350748855124028) (lf 11476770955)) (node (lf 134153036513428) (lf 981870488190664732) (lf 134153036513428) (lf 134153036513428)) (node (lf 118211661586583) (lf 108864469516324) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 8560090967907697573900) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876933) (lf 1135026965952036954) (lf 10268876933) (lf 10268876933)) (node (lf 35738222026781) (lf 963870383332311094) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 891820484734795844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 8707664924895688933396) (lf 17249018081) (lf 17249018081))) (node (node (lf 4093878293) (lf 1008923970718318608) (lf 4093878293) (lf 4093878293)) (node (lf 1646665) (lf 9150566958536455831630) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 76968229961736) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309881) (lf 882808885621522468) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3187075) (lf 9002893911361545863218) (lf 1204363)) (node (lf 10994736881380117200906) (lf 9298167903037351002136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465225) (lf 1004413776973873164) (lf 5436465225) (lf 5436465225)) (node (lf 2072821) (lf 1098987168514752520) (lf 2072821) (lf 2072821))) (node (node (lf 1140973579) (lf 138549404860462) (lf 7674737355146901635140) (lf 1140973579)) (node (lf 101717107957927) (lf 1008908577555300398) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120770585) (lf 860290894061338662) (lf 8120770585) (lf 8120770585)) (node (lf 114852675792889672658419772) (lf 9002857861673805905932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429659287) (lf 1008889885857349648) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1004413780866187334) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 7305793440084505690132) (lf 3375377) (lf 3375377))) (node (node (lf 221207) (lf 7379400274593406222360) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 9298276023513268551766) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 846758097832804360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 936859778536783908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 89620398407696) (lf 8560136028093227171896) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 7379517370382741323804) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192721) (lf 1099000914021089292) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 1116994973108994106) (lf 7674755370644922777670) (lf 1543675923)) (node (lf 1405158271937331224) (lf 981897974504865838) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8389402715) (lf 1098983323848310826) (lf 8389402715) (lf 8389402715)) (node (lf 1007727) (lf 7748569336651822268428) (lf 1007727) (lf 1007727))) (node (node (lf 101715631349909) (lf 119852807602192) (lf 101715631349909) (lf 101715631349909)) (node (lf 680003) (lf 1135026961187029056) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1044946177043005514) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 8560226080294565445652) (lf 3195173) (lf 3195173))) (node (node (lf 1564815) (lf 1116976278525034520) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 6375637000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344877774) (lf 114354578292744) (lf 131407344877774) (lf 131407344877774)) (node (lf 3457359) (lf 9002812839971183280166) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271623) (lf 837759151089598488) (lf 9002920936257845018680) (lf 13745036271623)) (node (lf 16308920467) (lf 7896107269240841109532) (lf 16308920467) (lf 16308920467)) (node (lf 14698569875) (lf 936853735786283028) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185273) (lf 936825693676011532) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 1008916278633300040) (lf 9002956978249003581520) (lf 7748434236364146507923)) (node (lf 67624059232299) (lf 1135043453861691438) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 909828286174543928) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 936830091722522644) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 7516717072) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 8265123239698251857992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1098992666073096272) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 1098971775351734308) (lf 3457327) (lf 3457327))) (node (node (lf 123156108116120) (lf 900803493190172696) (lf 123156108116120) (lf 123156108116120)) (node (lf 5033730061) (lf 114362027737096) (lf 5033730061) (lf 5033730061)) (node (lf 8255332435) (lf 891810587452260360) (lf 8255332435) (lf 8255332435)) (node (lf 3277149) (lf 8707755006783841157158) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 90119) (lf 3482023) (lf 7674674294856513683506) (lf 90119)) (node (lf 15503515783) (lf 9298086838244058185752) (lf 15503515783) (lf 15503515783)) (node (lf 114912858300559) (lf 860288693293219852) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028083) (lf 1044938474622779400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476885643) (lf 1008913529384468508) (lf 7674755365147364638780) (lf 11476885643)) (node (lf 31339772796951) (lf 9298167905236374257692) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 114362027737124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 7305739392490930634764) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 136350381572208) (lf 10537312389) (lf 10537312389)) (node (lf 1423172670715281436) (lf 900822184887844922) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1876163) (lf 936856481008582724) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 7305739396888977145876) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 1008926169741606928) (lf 103914386186389) (lf 103914386186389)) (node (lf 40136939708425) (lf 1117005965339525198) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 846753699786227720) (lf 7449960491) (lf 7449960491)) (node (lf 3522875) (lf 945859281344233508) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3441021) (lf 9002920932959310135346) (lf 1089541)) (node (lf 1053944578863022218) (lf 819740897712652316) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192783) (lf 945860934504169484) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 1098989367538040840) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 927841589735833654) (lf 7674755369545411149892) (lf 13892706443)) (node (lf 135801968418967) (lf 109955995140142) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549304248956157976) (lf 909832139229970470) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 141304224719037) (lf 8560172032700990390284) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642887) (lf 85764994203664) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 1117002666804314176) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 1044943978019749958) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 8707745989688981749780) (lf 3522833) (lf 3522833))) (node (node (lf 1319067) (lf 8264843990133075312664) (lf 1319067) (lf 1319067)) (node (lf 7047028745) (lf 1117012562409291866) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930661) (lf 936830091722391560) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 945870276460675108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 10939269136) (lf 7453367412465659838520) (lf 1006706695)) (node (lf 1466419) (lf 8264979100320919928860) (lf 1466419) (lf 1466419)) (node (lf 15034097870) (lf 801722103908155412) (lf 15034097870) (lf 15034097870)) (node (lf 8121147509) (lf 7453151215494289850380) (lf 8121147509) (lf 8121147509))) (node (node (lf 3422773267) (lf 117660831105088) (lf 9002947965552190685254) (lf 3422773267)) (node (lf 1515703) (lf 1008923970718318638) (lf 1515703) (lf 1515703)) (node (lf 8389353501) (lf 882803389875388466) (lf 8389353501) (lf 8389353501)) (node (lf 909407) (lf 8560235083095773691916) (lf 909407) (lf 909407))) (node (node (lf 101165808427158) (lf 100059853537296) (lf 101165808427158) (lf 101165808427158)) (node (lf 1728707) (lf 136347495825472) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1062960569982378058) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 9003056024455457079316) (lf 3326245) (lf 3326245))) (node (node (lf 2214830097) (lf 7379517368183718068248) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 105015306240008) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242088) (lf 134148203511816) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195219) (lf 7231970444888118886438) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9740205138888510980100) (lf 107212584779800) (lf 9002947957855609290808) (lf 9740205138888510980100)) (node (lf 12416606357) (lf 9150485866255372320796) (lf 12416606357) (lf 12416606357)) (node (lf 16443400341) (lf 1044940126843371540) (lf 16443400341) (lf 16443400341)) (node (lf 1121531563521933496) (lf 1098955282677268492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1243008891927830546) (lf 981897979403911246) (lf 8707908153360427843666) (lf 1243008891927830546)) (node (lf 94905178124558541550665754) (lf 9297996782744185028662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794705) (lf 1044940129259290680) (lf 794705) (lf 794705)) (node (lf 2105473) (lf 1098959680723779604) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 963880277192015888) (lf 12550627467) (lf 12550627467)) (node (lf 113812943986823) (lf 1008916275210747976) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642343) (lf 1062972121699680338) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195187) (lf 1044932977064558628) (lf 3195187) (lf 3195187))) (node (node (lf 352291) (lf 1008889885857677336) (lf 352291) (lf 352291)) (node (lf 663621) (lf 127556167467016) (lf 663621) (lf 663621)) (node (lf 16846332147) (lf 1062947375842476040) (lf 16846332147) (lf 16846332147)) (node (lf 3514795) (lf 9002947947960004640806) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 7305757427780161077298) (lf 77978150488493595035746308)) (node (lf 1908921) (lf 9150548914451132366872) (lf 1908921) (lf 1908921)) (node (lf 113813078204559) (lf 882810539720867852) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 909834881834975240) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155085) (lf 1134996726765027356) (lf 7748569363040101335100) (lf 1155085)) (node (lf 65424767508503) (lf 100059853537326) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967255) (lf 127556167467044) (lf 8120967255) (lf 8120967255)) (node (lf 68727732084797) (lf 8707691942095406694412) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691192343) (lf 83565970915344) (lf 3691192343) (lf 3691192343)) (node (lf 1548475) (lf 102262098100282) (lf 1548475) (lf 1548475)) (node (lf 1892547) (lf 1044942872669577284) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 1135030259721961488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047028807) (lf 981902374027870294) (lf 7047028807) (lf 7047028807)) (node (lf 16846266603) (lf 936825693675814920) (lf 16846266603) (lf 16846266603)) (node (lf 3326269) (lf 891820483057057828) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 9002947954557074407474) (lf 4630585349)) (node (lf 1548429) (lf 927827290380156956) (lf 1548429) (lf 1548429)) (node (lf 7583965257) (lf 1044940126306500620) (lf 7583965257) (lf 7583965257)) (node (lf 7986667575) (lf 1098992666072973320) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143082815497) (lf 1116992774085738550) (lf 7748569367438147846212) (lf 18143082815497)) (node (lf 9076653869361651925142) (lf 136347495432238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1062954526560845862) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 7674737324360576057356) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31337759301641) (lf 927827290380009488) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568160) (lf 113257214492736) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 1098987173548294214) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 8560181044298291658772) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 819738698689396760) (lf 1826977) (lf 1826977)) (node (lf 128107132035269) (lf 1135043453861691504) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484331) (lf 91262015537160) (lf 16980484331) (lf 16980484331)) (node (lf 3227975) (lf 1062977062656868388) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617434119) (lf 117658683621392) (lf 7453376419664914595896) (lf 2617434119)) (node (lf 11289920813158002606098) (lf 927827290380304412) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12470512453668972421186) (lf 882786895388991508) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 9002677717688710758412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 123158389325888) (lf 8560226109981379395658) (lf 10403094675)) (node (lf 16711622839) (lf 1008926169741606958) (lf 16711622839) (lf 16711622839)) (node (lf 1024029) (lf 945860937054306354) (lf 1024029) (lf 1024029)) (node (lf 2105583) (lf 747678904554389524) (lf 2105583) (lf 2105583))) (node (node (lf 1946378251) (lf 900822184887795728) (lf 1946378251) (lf 1946378251)) (node (lf 13490495621) (lf 8043708267617806041160) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 1099000918181838922) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 891803990382395428) (lf 3326247) (lf 3326247))) (node (node (lf 4362346521) (lf 819738702581776408) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 105015977410568) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132188991568) (lf 828755793682972680) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3342675) (lf 8707709970787567370278) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138699) (lf 89620399128600) (lf 9003074058645175894072) (lf 1138699)) (node (lf 16443138197) (lf 927827292662120476) (lf 16443138197) (lf 16443138197)) (node (lf 16376283284) (lf 1062972117538930708) (lf 16376283284) (lf 16376283284)) (node (lf 8389615707) (lf 7674593209172499939340) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657363) (lf 1008923975214694486) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816351084699) (lf 100063074844726) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 882810542942093372) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034801) (lf 9002758786880050085908) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 1117002666804314128) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 1135017065582559304) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 1062977062656868447) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326259) (lf 882806686598234148) (lf 3326259) (lf 3326259))) (node (node (lf 1466531) (lf 7600959361861928157208) (lf 1466531) (lf 1466531)) (node (lf 663565) (lf 134153237331976) (lf 663565) (lf 663565)) (node (lf 16577880243) (lf 891813885987192840) (lf 16577880243) (lf 16577880243)) (node (lf 3342691) (lf 8560118005998136262698) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 7453367409167124955186) (lf 1335429)) (node (lf 58827831894059) (lf 9150566928849641881624) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297806) (lf 891789698409218060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114405) (lf 1098986069003108360) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887580933094851559428) (lf 13086752814) (lf 8560235109484052758588) (lf 9887580933094851559428)) (node (lf 65424633159703) (lf 102258876825646) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120885273) (lf 134153237332004) (lf 8120885273) (lf 8120885273)) (node (lf 8389566573) (lf 7453331359479384997900) (lf 8389566573) (lf 8389566573))) (node (node (lf 5838921751) (lf 900803493189845008) (lf 5838921751) (lf 5838921751)) (node (lf 1548445) (lf 9298059835337991585850) (lf 1548445) (lf 1548445)) (node (lf 1925283) (lf 1062972120760156228) (lf 1925283) (lf 1925283)) (node (lf 3260681) (lf 7453331363877431509012) (lf 3260681) (lf 3260681))) (node (node (lf 846763051944411276) (lf 702645107840745496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874309) (lf 9150593984532266614870) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 1098955282677071880) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 1062957271447273508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 10939293712) (lf 9003074055346641010738) (lf 2483200005)) (node (lf 129754989936780) (lf 85769423536156) (lf 129754989936780) (lf 129754989936780)) (node (lf 7583965201) (lf 1062926485121916940) (lf 7583965201) (lf 7583965201)) (node (lf 16712130743) (lf 1099008059235991560) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389081661512728588) (lf 963872585778118714) (lf 8707809066472044118084) (lf 10035389081661512728588)) (node (lf 35737953558553) (lf 109958679560238) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021967331868826) (lf 882798991828877354) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056891) (lf 7674755338759085572108) (lf 1056891) (lf 1056891))) (node (node (lf 3825410069) (lf 1116978477548142608) (lf 3825410069) (lf 3825410069)) (node (lf 11806492703664705568800) (lf 1008923970718318656) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 945866985240674378) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 8560199058696801173524) (lf 3473695) (lf 3473695))) (node (node (lf 1826971) (lf 963853888912736280) (lf 1826971) (lf 1826971)) (node (lf 127557309112518) (lf 122604941836296) (lf 127557309112518) (lf 127557309112518)) (node (lf 7584210991) (lf 103358119837704) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 6936777503711955402790) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 138549404860432) (lf 9002902921859335503928) (lf 11208417415)) (node (lf 12282388627) (lf 85769423683612) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 891794096455729172) (lf 14698602707) (lf 14698602707)) (node (lf 136905775554793) (lf 846753699786424332) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 136352529055808) (lf 9003056054142271029322) (lf 14161207443)) (node (lf 16711622809) (lf 1117015860944044078) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 882810542673657912) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 846758097832935444) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 109955995140112) (lf 3959644171) (lf 3959644171)) (node (lf 47834058006599) (lf 8265105225299742343240) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 1062963874087403600) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 801734195516096548) (lf 3309867) (lf 3309867))) (node (node (lf 6510092321) (lf 7379535382582227583000) (lf 6510092321) (lf 6510092321)) (node (lf 7315529803) (lf 108858027065352) (lf 7315529803) (lf 7315529803)) (node (lf 7852679251) (lf 1044928579017981960) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 7674728331454972461094) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2885902347) (lf 819744752848519196) (lf 8560172059089269456956) (lf 2885902347)) (node (lf 16443220117) (lf 8265105201110486532124) (lf 16443220117) (lf 16443220117)) (node (lf 1761367) (lf 97862910623780) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 7305676342096147333132) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220755) (lf 1135024766928781398) (lf 1220755) (lf 1220755)) (node (lf 9224227824150620029082) (lf 900819988549009462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 936852082962071612) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 8707628896098669903892) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537319477269) (lf 113257214492688) (lf 33537319477269) (lf 33537319477269)) (node (lf 7896134315035445444742) (lf 963883577471844430) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 1099008064269221996) (lf 15638257865) (lf 15638257865)) (node (lf 3522871) (lf 945857082320945188) (lf 3522871) (lf 3522871))) (node (node (lf 1315106069256880132) (lf 900803495874592792) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7315431437) (lf 1004384090159480844) (lf 7315431437) (lf 7315431437)) (node (lf 9224480056519836713138) (lf 1044936275599491080) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309929) (lf 8560172049193664806954) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 8707908131370195288106) (lf 155653)) (node (lf 10847144912192639614982) (lf 8265069170114444247064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100949364644900102929432590) (lf 765688908842614796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675405039932162148) (lf 909830483788398600) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13624254603) (lf 963877533110681628) (lf 7748524327043827548220) (lf 13624254603)) (node (lf 134153036562580) (lf 9150566931048665137180) (lf 134153036562580) (lf 134153036562580)) (node (lf 135804116066455) (lf 108858027065380) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 9002812825677532119052) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876933) (lf 123156241973344) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311931) (lf 9150593966940080570422) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 141304157634784) (lf 9002812830075578630164) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 4093878285) (lf 117655261069328) (lf 4093878285) (lf 4093878285)) (node (lf 44535120453701) (lf 9298140911126400680014) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 747674506507681800) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 891816085010481188) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3219847) (lf 7674737345251296985138) (lf 1335435)) (node (lf 12550758539) (lf 1116976278525575192) (lf 12550758539) (lf 12550758539)) (node (lf 6510223439) (lf 936853735249412108) (lf 6510223439) (lf 6510223439)) (node (lf 2007269) (lf 936859778536783880) (lf 2007269) (lf 2007269))) (node (node (lf 3154255887) (lf 837769597188259894) (lf 8560181070686570725444) (lf 3154255887)) (node (lf 135802102669491) (lf 102262098051118) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549304248956272712) (lf 882796790993641510) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 139105067245805) (lf 7305793435686459179020) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 83570400100368) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 963880277192015936) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 936857580520210502) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 7453367392674450538516) (lf 3440913) (lf 3440913))) (node (node (lf 221199) (lf 7600761203478323494936) (lf 221199) (lf 221199)) (node (lf 7047094345) (lf 1008926170815397978) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 882786895388639240) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 1044946171204288548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 89620666875920) (lf 8707709980683172020280) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 9150404801462079504412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709085573321) (lf 105013292859412) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577650871) (lf 6936642381429482881036) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 109962102112320) (lf 8560199086184591867974) (lf 1812111379)) (node (lf 1405189058732695606) (lf 1008919572671741998) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6510305309) (lf 1098971775352168490) (lf 6510305309) (lf 6510305309)) (node (lf 1007711) (lf 8560226075896518934540) (lf 1007711) (lf 1007711))) (node (node (lf 828750302635278484) (lf 123151745138704) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1614019) (lf 123152819290176) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 1044946171204460618) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3227941) (lf 8707800032884510294036) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627507527822) (lf 1134990677302951960) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 105014500835336) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 115454224138248) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490127) (lf 6936804525309719674918) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13745036271621) (lf 83567178965016) (lf 7748569360841078079544) (lf 13745036271621)) (node (lf 133602945163411) (lf 8043681221830785957916) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056095482002) (lf 936830092729516052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284712) (lf 945832893064970252) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220629) (lf 109962102440008) (lf 8707908152260916215888) (lf 1220629)) (node (lf 32439015923739) (lf 837769590544482358) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 936853738202202168) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 945837291111481364) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 136347495432208) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 981894677446475848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1044950575089516626) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 846774590507466788) (lf 3506479) (lf 3506479))) (node (node (lf 1335331) (lf 927825091357048856) (lf 1335331) (lf 1335331)) (node (lf 893003) (lf 114355585286152) (lf 893003) (lf 893003)) (node (lf 8255332403) (lf 909824986230177800) (lf 8255332403) (lf 8255332403)) (node (lf 3293533) (lf 7748569350945473429542) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 155655) (lf 3506545) (lf 8560118010396182773810) (lf 155655)) (node (lf 1035927981061849222) (lf 8043744270026546003992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967751) (lf 828739303625916428) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114419) (lf 1062952873400696840) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624369291) (lf 89620667564060) (lf 8560199080687033729084) (lf 13624369291)) (node (lf 65424767508531) (lf 1116978477548830748) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553853078) (lf 114355585286180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 7453313345080875483148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286293) (lf 138549404860528) (lf 1286293) (lf 1286293)) (node (lf 1423205656265465914) (lf 927843783054721082) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876131) (lf 945863686705791044) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 7453313349478921994260) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 119854284357648) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436416071) (lf 1135020364117442638) (lf 5436416071) (lf 5436416071)) (node (lf 8255266859) (lf 882782497342062600) (lf 8255266859) (lf 8255266859)) (node (lf 3178813) (lf 1044938474622779428) (lf 3178813) (lf 3178813)))) (node (node (node (lf 872488965) (lf 3473789) (lf 7748569357542543196210) (lf 872488965)) (node (lf 1548459) (lf 837755296490569756) (lf 1548459) (lf 1548459)) (node (lf 53331750412305) (lf 945832893937762316) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 945870276460675080) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 963870386754863158) (lf 8560199085085080240196) (lf 13892706439)) (node (lf 135801968320663) (lf 117653516058670) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 936853736994242598) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 8707745985290935238668) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429905047) (lf 837755296490422288) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 1135017065582231616) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1044943972181205062) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 9002893894868871446548) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 702645112269930520) (lf 1319063) (lf 1319063)) (node (lf 114912455614661) (lf 9298276025712291807322) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194661) (lf 1044916484389896200) (lf 7584194661) (lf 7584194661)) (node (lf 3342661) (lf 1044949469739221028) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 13086752784) (lf 7674728341350577111096) (lf 1543577607)) (node (lf 63225878470707) (lf 837755300114546716) (lf 63225878470707) (lf 63225878470707)) (node (lf 123159329751240) (lf 860288693830090772) (lf 123159329751240) (lf 123159329751240)) (node (lf 66528440295481) (lf 7674512144379207122956) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570256915) (lf 119857706909760) (lf 8707908146763358076998) (lf 5570256915)) (node (lf 12416639129) (lf 117655261069358) (lf 12416639129) (lf 12416639129)) (node (lf 1024097) (lf 891817741525762098) (lf 1024097) (lf 1024097)) (node (lf 115457138689183988937637950) (lf 8707908114877520871436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101165808427156) (lf 900819985864507408) (lf 101165808427156) (lf 101165808427156)) (node (lf 1613893) (lf 138546787516480) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1062972121162809418) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 9003074038853966594068) (lf 3162407) (lf 3162407))) (node (node (lf 4362346525) (lf 7600878297068635340824) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 97862910623752) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577312605488510992464) (lf 846767993437601800) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3227987) (lf 7453331373773036159014) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740205143286557491204) (lf 963859940656201752) (lf 8707809059874974351416) (lf 9740205143286557491204)) (node (lf 16443187379) (lf 9298059818845317169180) (lf 16443187379) (lf 16443187379)) (node (lf 16443285653) (lf 1044916484390510612) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315186360) (lf 6936723446222775697420) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1243006692703223812) (lf 1008919577168183374) (lf 9003074072938827055186) (lf 1243006692703223812)) (node (lf 94905178124558541550600218) (lf 900819985864589366) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794657) (lf 1044936275599810616) (lf 794657) (lf 794657)) (node (lf 8658067577) (lf 6936723450620822208532) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 981894675969933328) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 9150593976835685220424) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 1098993770618060882) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227955) (lf 1062947375842476068) (lf 3227955) (lf 3227955))) (node (node (lf 417827) (lf 83570400428056) (lf 417827) (lf 417827)) (node (lf 7315529797) (lf 127550328922120) (lf 7315529797) (lf 7315529797)) (node (lf 16443662547) (lf 1098976173398310920) (lf 16443662547) (lf 16443662547)) (node (lf 3162467) (lf 8707908129171172032550) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 8560136024794692288562) (lf 1106053)) (node (lf 15570763942) (lf 9298122867041077215256) (lf 15570763942) (lf 15570763942)) (node (lf 131405532717199) (lf 882782499154460684) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007283) (lf 936856480001851400) (lf 2007283) (lf 2007283))) (node (node (lf 1946263563) (lf 1135014318951071772) (lf 8560226102284798001212) (lf 1946263563)) (node (lf 30239992635415) (lf 900819985864507438) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 127550328922148) (lf 6510272537) (lf 6510272537)) (node (lf 68727732019261) (lf 9002839847275296391180) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5838675991) (lf 819738698689216528) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 1116994970222854202) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 1062957271447273535) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 9002839851673342902292) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 136347495825424) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4899528713) (lf 9150566962934502342742) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 945832893064773640) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 909834881834975268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 9002956961756329164850) (lf 1409392645)) (node (lf 1941693) (lf 963856087935991836) (lf 1941693) (lf 1941693)) (node (lf 5436416017) (lf 1044912086343999500) (lf 5436416017) (lf 5436416017)) (node (lf 16712130803) (lf 1062964968028782600) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361882121) (lf 102265520652346) (lf 8560226106682844512324) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 138546787123246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 1062972118746890278) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606910140) (lf 8560181039900245147660) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1677910025) (lf 963856087935844368) (lf 1677910025) (lf 1677910025)) (node (lf 11806492703664705601592) (lf 1117005965339246656) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 1098987168514957382) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 8707754996888236507156) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 837753097467314200) (lf 1269911) (lf 1269911)) (node (lf 1044949476249747652) (lf 107764958093380) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484325) (lf 93461307228168) (lf 16980484325) (lf 16980484325)) (node (lf 3260743) (lf 1099005860212703268) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 123156241842192) (lf 7674737348549831868472) (lf 4765048839)) (node (lf 11289920815357025861650) (lf 963856087936139292) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12470404365078690807826) (lf 882810540257738772) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121131065) (lf 747674506507878412) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013707411) (lf 10939662400) (lf 8707800062571324244042) (lf 12013707411)) (node (lf 1515673) (lf 1117012562409111598) (lf 1515673) (lf 1515673)) (node (lf 1567320846489042972) (lf 1044940128856637490) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 2105567) (lf 765693303332306964) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 963872580610506768) (lf 3959660571) (lf 3959660571)) (node (lf 15369543813) (lf 8265069196502723313736) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 945870277333106768) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 909818389160312868) (lf 3162411) (lf 3162411))) (node (node (lf 6509830169) (lf 9150404799263056248856) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 107764957872136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 846770192460890120) (lf 1990771) (lf 1990771)) (node (lf 3539287) (lf 9002857875967457067046) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1812045835) (lf 1116982327987077144) (lf 7305793462074738245692) (lf 1812045835)) (node (lf 12685090965) (lf 9150512887853136592924) (lf 12685090965) (lf 12685090965)) (node (lf 134154513055892) (lf 1098983322371915796) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615675) (lf 8707610877302113878028) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876947) (lf 117658683834454) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109995) (lf 1116992771199598646) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564843680) (lf 882808887433527356) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658034785) (lf 7231889370199221420052) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025429) (lf 1135017065582231568) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151111) (lf 9298276015816687157320) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044872) (lf 1062977070374420584) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359031) (lf 891813885987192868) (lf 3359031) (lf 3359031))) (node (node (lf 160531180961796) (lf 7896107267041817853976) (lf 160531180961796) (lf 160531180961796)) (node (lf 7315529741) (lf 134148203995144) (lf 7315529741) (lf 7315529741)) (node (lf 16846315731) (lf 909828284765110280) (lf 16846315731) (lf 16846315731)) (node (lf 3178857) (lf 9002839863767970807850) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 7674728338052042227762) (lf 1138823)) (node (lf 10994520702000933650442) (lf 9298140881439586730008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092566125265038) (lf 1004411577950584844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114405) (lf 936857579513495560) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246859) (lf 119857706909742) (lf 8707908141265799938108) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 900822184887795758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967241) (lf 134148203995172) (lf 8120967241) (lf 8120967241)) (node (lf 68727329366077) (lf 7674692288364302270476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268893331) (lf 927825091356721168) (lf 10268893331) (lf 10268893331)) (node (lf 2072765) (lf 9298086856935755857978) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 1098986074036666436) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 7674692292762348781588) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413179532) (lf 6715317487938654404632) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 44535120437257) (lf 9298167937122211463254) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250187) (lf 81366276538376) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 1098986069003108388) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 10939293760) (lf 7231970454783723536440) (lf 4630683653)) (node (lf 25841409253391) (lf 1116978477548290076) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 1062972117002059788) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880279) (lf 666609713080860684) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728584) (lf 981886984287633466) (lf 8707908145663846449220) (lf 10035389081661512728584)) (node (lf 66524816023607) (lf 1117002666804314158) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126021967331803290) (lf 909832139498405930) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056879) (lf 8560199054298754662412) (lf 1056879) (lf 1056879))) (node (node (lf 2214797321) (lf 1134992876326060048) (lf 2214797321) (lf 2214797321)) (node (lf 565315) (lf 1117010363385823296) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 945866978798223434) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 8707773011286746021908) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 981868287690653720) (lf 1237135) (lf 1237135)) (node (lf 127557309112516) (lf 105013292728328) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449731119) (lf 107756703219720) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 7231925408891845099558) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355901063) (lf 734172511369134104) (lf 7674755362948341383224) (lf 13355901063)) (node (lf 16308953267) (lf 1116978477548437532) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 909832138022010900) (lf 16309215443) (lf 16309215443)) (node (lf 136905775456441) (lf 882782497342259212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 138549404860480) (lf 9003074068540780544074) (lf 12013756563)) (node (lf 1531963) (lf 1135030259721961518) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 882806688410271800) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 882786895388770324) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 113254932676624) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 963880278936961096) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 1062963868517261392) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 846770192460890148) (lf 3326251) (lf 3326251))) (node (node (lf 10805813401) (lf 837753101091291160) (lf 10805813401) (lf 10805813401)) (node (lf 5436432397) (lf 111063492804616) (lf 5436432397) (lf 5436432397)) (node (lf 7852679219) (lf 1062942977795899400) (lf 7852679219) (lf 7852679219)) (node (lf 3293529) (lf 8707745999584586399782) (lf 3293529) (lf 3293529)))) (node (node (node (lf 5033517067) (lf 837759151358033948) (lf 8707746011679214305340) (lf 5033517067)) (node (lf 103366442500244) (lf 963856089681149980) (lf 103366442500244) (lf 103366442500244)) (node (lf 5839151175) (lf 105015708942372) (lf 5839151175) (lf 5839151175)) (node (lf 16980599019) (lf 6936777489418304241676) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657349) (lf 1008926174237950042) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150619963546) (lf 9150485880549023481910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 1044940129527726140) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 7231925398996240449556) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537319477261) (lf 1117005965339246608) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486430125394151096454) (lf 9150548944137946316878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016101) (lf 1099008059235991647) (lf 16712016101) (lf 16712016101)) (node (lf 3178809) (lf 1044936275599491108) (lf 3178809) (lf 3178809))) (node (node (lf 1315106069256880132) (lf 9150485864056349065240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 892941) (lf 105012755988492) (lf 892941) (lf 892941)) (node (lf 2007157) (lf 1062950674377408520) (lf 2007157) (lf 2007157)) (node (lf 3342697) (lf 8707746001783609655338) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 9003074050948594499626) (lf 286725)) (node (lf 12282290311) (lf 927825093638864920) (lf 12282290311) (lf 12282290311)) (node (lf 114912858300615) (lf 860285394758287372) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407238955417700) (lf 936852081955274760) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11476787339) (lf 981891931620196380) (lf 8560181066288524214332) (lf 11476787339)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 111063492804644) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 6936804511016068513804) (lf 16846250203) (lf 16846250203))) (node (node (lf 1253525) (lf 1117015863829921888) (lf 1253525) (lf 1253525)) (node (lf 68723570860061) (lf 1116992771199991862) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 6936804515414115024916) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 1117010363385823248) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4899528773) (lf 1008919573745631310) (lf 4899528773) (lf 4899528773)) (node (lf 7315742795) (lf 801717702841434120) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 909830483788398628) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3391869) (lf 9002902918560800620594) (lf 1335443)) (node (lf 15772115115) (lf 1134990677303492632) (lf 15772115115) (lf 15772115115)) (node (lf 7583965263) (lf 936825694683004940) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 1044946171204288520) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 100066497396790) (lf 8707755023276515573828) (lf 5301739535)) (node (lf 100617327796375) (lf 1116994970222805038) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054145536024) (lf 882810541465698342) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 139105067245757) (lf 7453367388276404027404) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642899) (lf 1116976278524854288) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 1008916274136809536) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 945864786217418822) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 7674728321559367811092) (lf 3457297) (lf 3457297))) (node (node (lf 778267) (lf 7895909108658213191704) (lf 778267) (lf 778267)) (node (lf 5436416009) (lf 9150593986731289870426) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930667) (lf 891794094777597960) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 1062960569982205988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 107762072780933) (lf 100066497314832) (lf 9002857885863061717048) (lf 107762072780933)) (node (lf 11142328850567594819598) (lf 9297978754052024352796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159329751240) (lf 860278798225293332) (lf 123159329751240) (lf 123159329751240)) (node (lf 9150697582724241866934) (lf 7231790286609372577804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 113260637044800) (lf 8707773038774536716358) (lf 3422724115)) (node (lf 1405189058262908952) (lf 1117005965339246638) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1024091) (lf 860290894866645042) (lf 1024091) (lf 1024091)) (node (lf 974959) (lf 8707800028486463782924) (lf 974959) (lf 974959))) (node (node (lf 87971199107220) (lf 136347495284752) (lf 87971199107220) (lf 87971199107220)) (node (lf 1630403) (lf 1117015860944044096) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1044957722653294666) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 9002947938064399990804) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 6863008534118911098904) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 105014769303560) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926084186217) (lf 127550328438792) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539279) (lf 7231952430489609371686) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40133852274697) (lf 89620398735384) (lf 8560226100085774745656) (lf 40133852274697)) (node (lf 8929061901273685835922) (lf 8265042150715703230492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443400389) (lf 945860935041040404) (lf 16443400389) (lf 16443400389)) (node (lf 9445854497302812360888) (lf 1044912086343516172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182728842672787832836) (lf 1117002666804314147) (lf 9003056057440805912656) (lf 10182728842672787832836)) (node (lf 67623924949035) (lf 7379535399074901999670) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 936849883938816056) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 1044916484390027284) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 138546787123216) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 9150566955237920948296) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 1044950569250971730) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522863) (lf 882803388063301668) (lf 3522863) (lf 3522863))) (node (node (lf 303139) (lf 963853888912883736) (lf 303139) (lf 303139)) (node (lf 614413) (lf 115461539381256) (lf 614413) (lf 614413)) (node (lf 7718199347) (lf 936846584397053960) (lf 7718199347) (lf 7718199347)) (node (lf 3342685) (lf 8560226090190170095654) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 155659) (lf 3539313) (lf 9002839868166017318962) (lf 155659)) (node (lf 1515687) (lf 8265105198911463276568) (lf 1515687) (lf 1515687)) (node (lf 114912858267791) (lf 860290892316508172) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712114419) (lf 1098981670956531720) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624500363) (lf 1116982328255512604) (lf 8707773033276978577468) (lf 13624500363)) (node (lf 31339772698647) (lf 1134992876326748188) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 115461539381284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 7674674273965792755724) (lf 2072701) (lf 2072701))) (node (node (lf 1220741) (lf 1135043458626453624) (lf 1220741) (lf 1220741)) (node (lf 1423205656064114716) (lf 981886979388473402) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925351) (lf 945863680263340100) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 7674674278363839266836) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 123152819290128) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729796874311) (lf 9298276019115222040654) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 891789696731021320) (lf 7181262891) (lf 7181262891)) (node (lf 3244349) (lf 1062952873400696868) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 8560226096787239862322) (lf 1409359877)) (node (lf 1400973) (lf 85766202310684) (lf 1400973) (lf 1400973)) (node (lf 62127843434513) (lf 1004418175020449804) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986896983) (lf 1044949469739221000) (lf 7986896983) (lf 7986896983))) (node (node (lf 113259295359110) (lf 1008906383028650038) (lf 8707773037675025088580) (lf 113259295359110)) (node (lf 7010591510958326464662) (lf 119852807749678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107586635) (lf 945860936248999974) (lf 6107586635) (lf 6107586635)) (node (lf 1153060609606975724) (lf 9002893890470824935436) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7896026202252887867526) (lf 85766202163216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564855) (lf 981897974504865856) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1062958370959122502) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 7674737328758622568468) (lf 3195157) (lf 3195157))) (node (node (lf 1319055) (lf 9150287705672744402968) (lf 1319055) (lf 1319055)) (node (lf 128106595147973) (lf 1117015860944175200) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389533805) (lf 1062930883167813640) (lf 8389533805) (lf 8389533805)) (node (lf 3162439) (lf 1062963868517138468) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 109962102112272) (lf 8560172056890246201400) (lf 2617319431)) (node (lf 11289668611578869858322) (lf 9150422815860589019164) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15034097864) (lf 828743701672427540) (lf 15034097864) (lf 15034097864)) (node (lf 8658034805) (lf 8559955859918876213260) (lf 8658034805) (lf 8658034805))) (node (node (lf 5570453523) (lf 119859854393408) (lf 9003056051943247773766) (lf 5570453523)) (node (lf 16711622839) (lf 1117010363385823278) (lf 16711622839) (lf 16711622839)) (node (lf 794653) (lf 909832140035276850) (lf 794653) (lf 794653)) (node (lf 2105595) (lf 9003056020057410568204) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1116992771199516688) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 1135043453861691456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 1098989372571549770) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 828753594659684388) (lf 3211559) (lf 3211559))) (node (node (lf 6509830173) (lf 7896026202248525037592) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 105015708942344) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242064) (lf 882796790993436680) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3277139) (lf 7674692302657953431590) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740205143287027277830) (lf 963877532842246168) (lf 8707908139066776682552) (lf 9740205143287027277830)) (node (lf 12685041813) (lf 7896134290838605381660) (lf 12685041813) (lf 12685041813)) (node (lf 16376283332) (lf 1062954525352886292) (lf 16376283332) (lf 16376283332)) (node (lf 1153058410180968632) (lf 7231871351402665394188) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1243008891726479364) (lf 1008919579315667022) (lf 9003074085033454960744) (lf 1243008891726479364)) (node (lf 103916399648939) (lf 927841584031465526) (lf 103916399648939) (lf 103916399648939)) (node (lf 140752589668560) (lf 1062950674377728056) (lf 140752589668560) (lf 140752589668560)) (node (lf 8658067569) (lf 7231871355800711905300) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 1008916274136809488) (lf 14698373275) (lf 14698373275)) (node (lf 118210990497927) (lf 9298167929425630068808) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820872) (lf 1098993765584724050) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277107) (lf 1098976173398310948) (lf 3277107) (lf 3277107))) (node (node (lf 1368227) (lf 1116976278525181976) (lf 1368227) (lf 1368227)) (node (lf 5436383245) (lf 129755190755336) (lf 5436383245) (lf 5436383245)) (node (lf 16443662515) (lf 846777889042399240) (lf 16443662515) (lf 16443662515)) (node (lf 3195235) (lf 9003074048749571244070) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 8707709977384637136946) (lf 1138821)) (node (lf 1400875) (lf 8265123213309972791320) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1004410478438940684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980582645) (lf 1044942872669356040) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944059559941) (lf 102265520603182) (lf 8707800054874742849596) (lf 15944059559941)) (node (lf 65424633258023) (lf 1116992771199516718) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120885321) (lf 129755190755364) (lf 8120885321) (lf 8120885321)) (node (lf 8389615677) (lf 7231970430594467725324) (lf 8389615677) (lf 8389615677))) (node (node (lf 3691175955) (lf 837753097467133968) (lf 3691175955) (lf 3691175955)) (node (lf 12685107357) (lf 1135009369000771642) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 1062957277017636932) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 7231970434992514236436) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228692) (lf 138546787516432) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 57729259986953) (lf 9298140915524447191126) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1044912086343319560) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 936856480001851428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 8707908135768241799218) (lf 2483134469)) (node (lf 1941645) (lf 981870486713909276) (lf 1941645) (lf 1941645)) (node (lf 7584096337) (lf 1044957718492545036) (lf 7584096337) (lf 7584096337)) (node (lf 16712130791) (lf 1062977062656868360) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 900822190994817082) (lf 8707800059272789360708) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 981894675969933358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 1098983323579875366) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1139548161054703804) (lf 8707754992490189996044) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31337759285257) (lf 1008892084880637968) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 1135020364117164096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 936859779543466058) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 9002902902068126203924) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 83567179055128) (lf 1269903) (lf 1269903)) (node (lf 114362699792580) (lf 105012755791880) (lf 114362699792580) (lf 114362699792580)) (node (lf 138554371817700) (lf 97859890610184) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293511) (lf 1099008059235991588) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 10939662352) (lf 8560181064089500958776) (lf 11208351879)) (node (lf 92487031319406406267060242) (lf 981870486714056732) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12470512451469747699730) (lf 882786897200971796) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121032761) (lf 801717702841630732) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161191059) (lf 13087146048) (lf 8560235117180634153034) (lf 14161191059)) (node (lf 2039993) (lf 1135026961187029038) (lf 2039993) (lf 2039993)) (node (lf 1826911) (lf 1062972119552196658) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 801722100888141844) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 102262098051088) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 927851481917931592) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 1044949475577888848) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 936839987327189028) (lf 3244331) (lf 3244331))) (node (node (lf 4362346513) (lf 9297978751853001097240) (lf 4362346513) (lf 4362346513)) (node (lf 5436432453) (lf 107758515421192) (lf 5436432453) (lf 5436432453)) (node (lf 7986913395) (lf 882798990016725000) (lf 7986913395) (lf 7986913395)) (node (lf 3178841) (lf 7305793449980110340134) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2885787659) (lf 1135014318682636312) (lf 7453367414664683094076) (lf 2885787659)) (node (lf 16443220153) (lf 9298086840443081441308) (lf 16443220153) (lf 16443220153)) (node (lf 134154513055892) (lf 105014500835364) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255332411) (lf 9002758782482003574796) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537312403) (lf 1117010366271782998) (lf 10537312403) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 1135007169977516086) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 909830485197799484) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 7305676346494193844244) (lf 8658034753) (lf 8658034753))) (node (node (lf 4093878299) (lf 963883575726948368) (lf 4093878299) (lf 4093878299)) (node (lf 127008023044231) (lf 8043744299713359953998) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196226605860028488) (lf 1099005865245966440) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424567) (lf 909828284765110308) (lf 3424567) (lf 3424567))) (node (node (lf 160535408844834) (lf 8043681219631762702360) (lf 160535408844834) (lf 160535408844834)) (node (lf 892997) (lf 860268902083624972) (lf 892997) (lf 892997)) (node (lf 16846315699) (lf 936849882931986440) (lf 16846315699) (lf 16846315699)) (node (lf 3211625) (lf 7453367404769078444074) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 8560172053591711318066) (lf 1204359)) (node (lf 10994736881380318601250) (lf 1008889886931681304) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092016033906830) (lf 909832137485139980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2040053) (lf 1044943972181000200) (lf 2040053) (lf 2040053))) (node (node (lf 10537246853) (lf 123156241842222) (lf 9003056046445689634876) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 927843783054671918) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510157849) (lf 860285396503117862) (lf 6510157849) (lf 6510157849)) (node (lf 8389566525) (lf 8560136003903971360780) (lf 8389566525) (lf 8389566525))) (node (node (lf 10268893319) (lf 963853888912556048) (lf 10268893319) (lf 10268893319)) (node (lf 16980091037) (lf 9298167921729048674362) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 1098986069003329604) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 8560136008302017871892) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 6862891440528599253016) (lf 270351) (lf 270351)) (node (lf 7047028805) (lf 1117010363386036310) (lf 7047028805) (lf 7047028805)) (node (lf 16846250155) (lf 747678904554258440) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 936857579513495588) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 123156241842243) (lf 7305757431078695960632) (lf 4630814725)) (node (lf 61026049810471) (lf 1134992876326207516) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750363153) (lf 1098983321835044876) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 6124985642184786214924) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512712200) (lf 1008908582051905594) (lf 9003056050843736145988) (lf 10035389081661512712200)) (node (lf 66524279136281) (lf 1135017065582231598) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 1044940128319766570) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 8707773006888699510796) (lf 1056863) (lf 1056863))) (node (node (lf 3825410057) (lf 102258474074128) (lf 3825410057) (lf 3825410057)) (node (lf 581699) (lf 1135024762163740736) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1004418179181199434) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 9002920916466635718676) (lf 3522847) (lf 3522847))) (node (node (lf 1564823) (lf 1008889885857529880) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 81370235961352) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 108856349065224) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 7674647266661679644710) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13356032135) (lf 878287699444989976) (lf 8560199078488010473528) (lf 13356032135)) (node (lf 12550824083) (lf 1134992876326354972) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 909808494965243924) (lf 14430134419) (lf 14430134419)) (node (lf 141303956283625) (lf 891789696731217932) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161240211) (lf 138546787147840) (lf 8560235120479169036368) (lf 14161240211)) (node (lf 33539064487979) (lf 136347495825454) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 891817741928415288) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 891794094777729044) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 117653516058640) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 9150548940839411433544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 1062972121565462608) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 936842186350477348) (lf 3359023) (lf 3359023))) (node (node (lf 15100813469) (lf 9150422813661565763608) (lf 15100813469) (lf 15100813469)) (node (lf 614469) (lf 111057050353672) (lf 614469) (lf 614469)) (node (lf 7986896979) (lf 846774590507466760) (lf 7986896979) (lf 7986896979)) (node (lf 3342681) (lf 9002893904764476096550) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9597722763) (lf 89620667170844) (lf 9002893916859104002108) (lf 9597722763)) (node (lf 134153036562610) (lf 9150548916650155622428) (lf 134153036562610) (lf 134153036562610)) (node (lf 103367511432038389123694614) (lf 107764957872164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599003) (lf 7231925394598193938444) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537345173) (lf 1008926176385433690) (lf 10537345173) (lf 10537345173)) (node (lf 9224227823600260169882) (lf 9298059833138968330294) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 1062952873400983612) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 7305712375291212873748) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 1135020364117164048) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 8265123242996786741326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 1099008066416705644) (lf 15638241481) (lf 15638241481)) (node (lf 3211577) (lf 1062950674377408548) (lf 3211577) (lf 3211577))) (node (node (lf 1368103) (lf 9298059816646293913624) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 76972189581324) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 1098979471933243400) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3244397) (lf 9002893906963499352106) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p32664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfe412877e8fdb208c3f6470790461c1a3e4c8230f911b3641a86cc8fe720e436647f1906e1b323f7c8310d99140e3f785028fdb1fb4281473f8fe6140a39ec7f10a0506a639e81a88e771cec0d447398e7e06a2389c7390351004e38980128e1f1c3c009470b8e16004a383c70700250bae19382ea85db0c9c176447f89ba11fa202c4df080911661a18458a39f138c8e751c7865a471a896c4e3225946d627091b4a32f13948cb51b983e246e28a9c6fd22a5464e2c79192a2df0d248b75171869245c28bac5f922e945761a4915ca3af14c40fe51d583be453a8a8c32722a1457e1a4915ea2970cfc8a5514d868a4532897c345225d456e271915aa2470cb4891441f89ce107a1abc34506ad12de27184b687ab0d241ea43cf86920f3a1e6c349079910662738418882f139c20b441d89ce1072158c32f05610ad619782b4856f0cbc15b42ff865a0bfa17cc32d05f10bde19682f6841b07bc1064465869611921bfc34706fd123e272848e891b1394246448b89ca122a157c32f055d0ace19782b284cf07cc133422b83e208aa1c0c34707010df61a3837c86f30d1c1bc437b868e0dea1e8c34907a10f4e1a483d2890f1394243448989ca122225fc4e3097d12ee27184ba8973138c25c44bd89c612f2278c4e109e113be27084eea3970d1c8e5513789ca44da89fc32f227d474e02187b0a31b04040a3481fa31a0d3a3bbc81f0eed43ce8798252902f18141a787ab102d47463998816a39f05b489651cd80be0ee28e5c05f0aca0e028e4c1f30d0219ec133434f867a0d3a87cc16b21f1471e34082f8a38b0cbc09082ae903b207c40e51c39c16365c0bf8daca38347040c181851b0147066d181811b153b061f083fb1d8146fe36886d90d5d46f60b0809d032546ee272864106da12328dcc3490b421482279c4e103c21c0427942fb865a0bea8dbc1ab036a05128dac1e109e51d763ca875c8ac746cc0ee81b5032d157e2b1855f0dd1094e0f68252a36707740a251b18a9a01442b991af80da1fee3fd871d8fd21c72894c5d10ebf44a43af4715814a091a2f0c5510bc20a5c28182050e2a1fca17ec32d05f946b6196868105f946ae0b18198a35314a42b951a783d601dc11151a5877a0ee42068380a347128c5ad51a18936125424c8b6ca33b04fc09c8e42a337466c8ce83df1d59467e1d18529069d46761f2919b9d7e0fdc75351998db21b3c33651978246122a8cac1ab036a051a8c9c1eb00fa088a3d5c7e90f5546460d581b50295463e89980ec8e671fa4399518d8f5a1cd63ca8734a3170fdc1fc8d98a313143c288868ca30f16ec19580a504891ae604e86b900ae00a28c2c52d230700c487d51818eaa1d028bfd1650dfe1ba28bec34709ce13941c0517b827e04e4784465d8cba198c3745179827203b28bbc07d04411da641187688c17182c29a85312181182e7cd852d1f390536290860b0b6d05260a481ad029945d60708464853b0ca414e51738cde1e9a8a9c32522a50996014910b04ca0aca8b8c085079d45be0b28161079d45b63cb916b90661d7a8b4c6f909b216e420285d122cf44a43e051658cfa19ec290515f810a0f4286ad0d5216e457c85550d5a1aa0f8c1f08ec6a1ab43541fd8ebaa2c716741e883cd004a1a0c2904e259c2a38c41f08e24a2c319fc35a515f87d20f84754515d810a0f4a8adc68308c212ea8acc3210d6d455e70a8e3107f6364a8aad155216e0fe4763515587ee0ff4754515383b60cea8a8c67902ba0baa8a7c4e109e545360228356833b185c359419b833606ac0ce41fb8a5607ea8a5c55300aa0d8a8a4d0fb228f01ac38cc7430cdf209438c466b8cde1b4433551458d36181a0fbc1e703ed07f60f3803703f91ffe40d87fea2871a7430351418e9243ea89fc645025a0aca89ec3ff08911eee3dd88230e8107e601c81eb0a6e07e289dc0c901dd44e629a81fca26f1914096848aa26b03bc899c7470e63200c39851318cb6197c374512f80860d5a896c67f097513d627084f4a24f0d242d0808f07a1448e34482f88ea713f42b84007800e00143a940d181a603440e250f38ed2208c408474d8a9e449c2b991230e991ae60c4818d013a071406890f28d6f1adc36786b8a1e707bc05080290312063487947538bba094a20dc4e708351c5638a87528ea31d443dbc7e90f6d44ae36685d1106244a641988048f5f208c3dd47098e121eba893c0070002153c10151258f5e448e41187f4a2430f94770475590461d5288fc3e51f29447609181c4a23716242c38ff68f9f1df416347118e221f3a004c009000244662a683608fef15cc386c70d0fed444e2b984ff0bfd1ec629e91128edf1c443b7476b8e1a1ec23a7c74f104a1daa888c033006200b401591111cba398c8898e66a22f1bbc2e85115904a1d3a889c34507660d5a888ce5d0a7a399a3b6c8230e991d5e3b6881b0ead443e2a785728e4f202c393510d824e04ac014510b82520494014411d823e047401451098cfe059425d5107814a02f219cc325067144160d681b50331440e1f383f920954406880906107f6412a880c3e907c6414287fc3fb20ed43f61fb83f91d4143ee0f381f8a1f31b5c367822505f943de5b5843912e143d62188435084625e2879c05b038943c687890f3005a00c471e50f3a1e2367401b8d80a1e300bc01a803b1b05) (ReplayFast.packedGroup 6 0x1d243a3873310064b6a650ccaf18ee00ec5e28ca30e921ccc07780ed030604dc6504ca3a54231da650cca304ee328295bc13b256d4b6e4148cb325b603ba975c6510c094ba6600823719654aee95d81f6a5cf1d1c401860095272a4c15f89b6a5cb1cc43a392a0a5b706040c18ca30472300264fc5dd25b6327a657c0c9018e32bc64f92e3865a0cbc970c0e10bf2099a96fc5950b6d4b761198284a5b70cb419785d50bb6099c0708caea5b31ffc2d852d780060014111875704a92bce5a582bf15e54b563b387f28ee3177406392d504a61dc43b48733102203b41608604a5ab0af415d80ed23a21812969c589234d4b461d0834ea59f03b489981faa59b0e5c2a692cb80a20d8a964c03b256d4b1e1c4854d23514b1601f927aa58715641bf52c18bce033c22b52bf827603b295ec6d70dc619a295dc6052573200c3a352b781da4ad6398874721f54ace2ee8604a56314d42ee92af8c0a4ab640c92ab8e9643ea954c5bb0b9d4a9e19386750fdd1dd63ba8796a54b1bec8fac1d723e94a8e3d087f28be717dc2f952a1807607d294fc543225d4a768a7929b8da2123294cc5bb0882174294bc1af08354a560da84bea52702a490d52918246051a947c0310a6a4a36036928b8e3243ea944c16f0d1612ea943c7030cd14a1638191d4a507476c19d528182aa19d41754319863246b2917c703229d10b60ec842d245d49fe319811b053d49f63a5873ea4f714dc1a75279894212545d15277a21600a412d82b2a4eb0afc937c1130c5a0a7a8d1d1a320de195487751a38ca2195c83951a1a34228844fc8497141d46868d091a31735037e06f926ea4e7127c24e89ae81bf127c06f5271898626c2937d26d16be12844fa526d892612544fe40df893a124450940db81be036c0e2526b8926269a543c4cd099e1304543526988b6121a933c16305f92e265c48baf132a10b45c54b89a4ce110c2178b88a4cf2644215897ca48f046c92352658b0608523ccc18f01a11e1e3c38798a363076c8d85263884a10e42188968a4c310848f4925fa4be264421b8994a4bf10e421d8baea4bb075c8c386fb22d61e5c19d525b83961bbc04c922ca44f1fbc9134105823618cc0d48779053903d607a8105005148a691480baa4b3116c2455257809e081292ac4cd09a62a220afc15f01f20652929c12d091949463bd87f2958f029c0528ac6a49f116c36c84baa49b0d2c1a484b8a49712545ca524982c6065a923c63305391f1e0a58149020a047239cc7390f8d491636786d3248712f4920c1b7083548fe0db84bca47b1c34281475b8446013c009875aa4771c343d3523983be13c291bc689044e0bf290cc32d243148d638084eea46711b435b523182ca06628bbd177080548be05380baa40348041a7522d8b5e482a8f4c70123d148ae0af8161005148a6393873aa44f20142e7522582be03e40cb52238da21b6435a5221845608ea90fc7c10805487631e86e8a43716f420152198d0a0bec2f9c5f30dd1485e2de8244a42b15cc909c70d0e85484634482fca41f1d0487d520d8e02453a905c0a50b7644628f5c30923d545de8bb80baa413029405d511d842e461a40ac4e5223903f640a879881e703f40798028a40f019c05e520582020522901c42109dd47c637d91f0a4031d2c3d651ffa2d61c8a8fed10b056947ee0548404a3f302948fa51f7808202828fac33923b602ea8f9c5bb23e3477c8f7d18d0b9d47b61b48520a3d71bc419c51e983be13d28f3c45b096d47962b2837ea3c707740808194a3c305bc34584bc8ba70d9c20e86df091917362e986bd0b99477e0e691dd8df60ce28edc7290f3d4766272845b221146c637e8338a33f20242e8518d8f42203a8bcc72b017945de3e08722a2d302f48b1c72b0ba1452638887a8a28b06f40a5475d8eba1cfa89cc1a90fe1446605d85cf0e571cac40748178a66205a889c1dd2319441e1b3848c9073029c05e46b980821ae2132c32f04c9053629f814c906f149c88945e183d2178241ac397236120ce0189148906300bc8bc48298a5a4512413c535228520962159168904700cc8cf471586561c5240dc58f22ed202e19f91188fd700ec89c47e98a6a43ea0fdc1e703f51f161a49162833b1bfc0ce424f83da093a0fac1e703e90cee192833a848b0cac122421f83d6087a111c1eb044508860f5822087870d041e147a383ae441a1aec33f06b90d8e19f8362853f0ca414f420583d20812101c1e90405091e195824685430ca4150424986560922121c32b048508760f5821c84af07b412b425583da0952128c1ed04a10cde1928336866b0c9419a4333864a0cca22bc34308ad0d7e19f835e86c30cfc1b04365867e0d92229c34308a511561a184548807137c20147398f461ce23d0c7a30f411e2e3d1878a8ef71e8c3bd47678f461d9a395c7a30e5506a63f581a88e6f1fac39b47958fd61f12394c7eb0e511e4e3ca87928e971e543a5471f8f2a1c7a3b9c7950ee5004e3f480128fcb1fa43f247dd8fd21f72390c7e90e411f463f487d09013202c40447c390161f0a3b1c80b0ec5205641488268f0f20a43c347ef90661fba389c8330e251f0641987c08f0b20cc3c2477590661dd2401c80310291f8e40187e28fb7200c3ed479190061e423c0c8030f011f8640d87e08f7b206c3de478f90361e3a3ecc8250fb1)) (q (ReplayFast.packedGroup 6 0x318a08dc0c70faa47444184095978a32c462e8357012a24541d992f90dc632b40df848d07061b5c0d887c3023605e45de8beb19be2fcc2338cb317ce453c30f8bbd019211f42a68bcf1796179c22b87cb0ed60d741ff8c9f17ba12bc5068b9509422e425e7cbbd036206e41368271179e2f4c0cb86570276060c4d74cdf8a9a149c32885730fea1fe43e488030faa2f2c9718be708fa03242ed84568fab149c6904179867e32c462e8357122a0ecc3e183830dba1b5c0d881b900a21f5466f817918d62fdc63a854d0a4e19442b987f50e12202c1b183ff08fa319c9718c49229e07b42ee92fd0fda12f42c2915e82f301441c1802f027201b43378743243600bc09c817919d24b8c66c8cbd1935329e1078ca699bf24541d987d525f20e0c36b81b108ce32cc8a78cdf005e014409c806d0e2e1c243e48d271aca11f40648d3b86c613fc22b4d278a9a202c1b183ff08fa327c69d89910782124c50b4cdf80a231ac633854d08fa0d8c3dc874b25f631123eac6d70dc6187c332477188ae11fe38887b488a314ac90a81fa82372f146568d2b17b2316408d8cad005e18548ae8c8282372f146568c59027200bc69586e3037e123436b832f0cca34cc2938651142627544f78633023611cc22892e308fe33343ea877b0ee249fa3e1ccb118ba0d5c97c8383195a1b7436b81b103721b8c23684690cca12ec8a78cdf0f8634ac6998d270a4e19442ed92cf195a20643a592fb19054bf629385730ff2200c967c5ff099a286e2638ba68f8706c436b914f03721b7425d86e30cca32b40df848d1436359423e87c31aca11f46bb81b10dae453c3718cad037e123436e8ca7192600c413a92cf0d6633f4250869f1739286e02886d70dc619942a68a1b1ada11f41b187b90e96326c97dc03103f5286e2a685270ca215cc3fa870910160d8c1ff847d193e34ec1e08a1b092a2e9a66fc1b10dae453c0dc86dd09761b8c33281bf091a337a97cc1bf0362041c0a352cf80a201b4337874319d2486e6bb87e9192533a6028806d0e2e1c242a6817906c611f46b64915995a08441dd4095978a0254236821108d206fc0d88915041e052a48ac6d70dc619940d8914f03721b7425d8cad037e123448a8cdf97b22fac5f98be70ca22e6e23e87c2922b1b5c37186650362453c0dc86dd097632b40df848d041e329c3e18915027e264651084c11435245666f847d19d11f0e5cd84c117291de624d84a1130509264c38927092a264204acbc5196231741ab821107062f14656809518d631645de802d049204fc1078c4c849301442a6806d0e2e1c241b1847d18ce119c63a81798a4e194441a40958dc62f1465681bf091a02545ec81790276083c5e74179812606045f581b1037e051c36b81b90dc605e45f38467032a2fcc33292ce82f306c40dc847d032a269a04ac1b1037e051c01a8bc50706025409c92f900a201b438b871b0eaa1c2439892fb25fa031406180f1064605e40bf809912262454124880b1925092626f80a90b7a4bfc39d87650ef21e243e182490542486c36082eb232524561978914a5ff137c05481a8a5fb00d407652fb806a4bd297cccad19054bd6063806d25d31c6c39880eca59f19444d75141922a0af448c4095870632b41979141041a012404a81390a5600d49464095806a0e0c6958139012a01b427b928aa2830e0c2a391411a56025609c8051067e00d403687170e120d8c23e8d6525c6119c04a8cd4a283144401a83830a5645748a08051006a1c74931c13900d94576196832f027232f4666826701824b3a65ec0c7259d3176656832d065e005400b8019005601140218353041a143c28885470ab6099c65e8c5d1a5631646418ccd0a56031c8ae90fa98bb31746358c63177a3114295839700a243ec3a08709227a0d8262ec32d065e099c62e8bc11796031c0fa915d8e921ccc0c080ee9a4317749754c5d867e0cb419782670456014469083d307ce3172690c1bf0dae06c43718cb3028e19948ae80951926348464d515d8dae1b8c3328cd519b234861d581390ca227f204ac1e7018e02540fd90fb199f14d46bb40958e821d243838733012a03ba65ec32d045630cc60c8bb717fa45741cb805107a207ec1ff87410e12202a62ecc5d1a4232f45ee8c87199e0cfc0f5807700a2031c67892a0a2bb30cc5fb8c19180e307c5db8bfd18060cfc0f680c700a201f40fd8cf180261d22658c42103861b9c656841d0dae06c4658835309ea32de93190f516aa10a44b74cb38dba06e423384ba99630d5c1088cad08420eea656c32f1957159402f820c994f329c32b86551aed329e675865119e1328601d8137259d327e19783cd079e143c623c01d041930062ca915c978b1b740dc8ca1188e4ba46538bc5195a0fc41f983d91966300465580850b2a0f4c23484ba978b4ba46538ca1188e2f146588c778a7a0ecc8a64bc598ee14ac5e2874710064ba46538ca1188e11b465b8c9f25d52f1663b8bc5180200dc6508c4725d2329c02287b103f632c25e2cca1188e4ba4653846d196e327c63b91d3196214ac328860510321d2c97a803117894bde00e80a0a5eb07ec63b52e987ee0fe497452f3827e01b2978c0310a6e0e8465752ef880e449a976c52b25b700fc1cf8cafa40243ea651c54d06b9328663b81e7194232dc3f58ca1196e327c63b8caf0076) (ReplayFast.packedGroup 6 0x31262838505080e0df4615c01d07a11e3e87d830f0f1e1d1260cc037006236325fbc22502d60bda3b7c0cf04aa4c9487d47598eb213ec0fb87410eaa1da45fb475984a24b5c3b7874703e912be01d82df018e088c3ac87550ede1d0412a84fb21f5111e36b81b1180e453c223846b1855111e29b803f256e033c2f387410e921f243d5931f08ae0d3c257847d07d60e0c60f8c19184a101c2234c0fa22a1d0a5fbc251049e14040078222904f337c23b8c0f17ee0a0c29b803f104e43ec3a487ab069e0e845e94827807e14dc87d87490f560d3c3998c49104e0e845de4827818e209a624c537007e312466390fb0e921ccc3d5834f0c3e060c62486d7036206e40788131032e453c939932189462a225fbcc0f19be11dc9908537007e08cc5fb52b78a6e00fc87d4bf7980e2fdc60580c7256d4c8666f8c0f08ee08cc6038bf7264209dc61f53218a6e00fc99090fa981f337c23b8c0f0466304a607cc55254233cc6648c55018e00ec60753278a6a177487d8253264b1da43a0532387c230e2990c5dd018e1d243a387330f56200c076834f0946181298fc0cf0bce116298bd2ff0fe14c5614482c6a61b003c12a53098f422082400c80310011cfe12a87730e7d4b6e3d0833a9adb1bdc19d4d6589fe094a23bc47719bf31fc5fe823719bd34ae1d8858298cf1db4101447788ee14dc29a8d1d04e209cc6798c55007635b49508c0f8e921ccc413c18301dd11de97192db181e4c5401f882718562fdc0648477187e09b460590fb0e921ccc0768137176d11de6078476904f4b8c4138c671aca34ac01f93169a574b8c6b280c9007e35dc1368ceb21f61d2439980ed026e2faa633cc670c924c246b6803f065a0cbc87d87410e921f2439987ab01da03bc1a781732616099c69585d50932115a984c03f065a0cbc87d87490e8e1ccc40186050baa4c341334c6784264c24633531d86360a12984c5fd25b9319e01f832d065e35b487d87490e661eac077834f02e60e0c985826718a314442848582989b084c6264827a5c6319c01f823318a243ec3a38803263a31d42ed882726114c76196832f0bde099c0118019014206c40dc81969adb03046b644778bfa4b8c23b531b89ba115a98bd31721f54c6629c8582a62b303c609931518a94c5e2ed80c90e821d243a387c90e66200c22b80ed0936181298ad315046633ca98ac03b25c6343487d87490e66060c89d52658bb6450a607c273259e17541378c0f182607dc3a3880319e6347411b88271a2d303e01f92ad04de4b3c2ea827324ca30fc607869f0c0d4c4e15e82c11365499696785d504e64994302823707ee35ea988c5af2231499601f90fb0e921eac13592cf0a1214441a783830c9202540ff9264a61f194c3025309846e31ba96dd2db26114c3606080ef02e64c2e00c802301414c260fb8c13261208dc68b53098e8e200c609856925c6343404a81ff042a08cc1368cf31a3a176c41353078e9607da982c39724294c0e03587fb0ae14c0632b857298070b7c96b4bc798062f1c60f52f98a9a15c290dc71925412f1601d8bcf177902565e28211012945de57682bf1655457628b822a9adb0324695c32d065e4b8c13385ef1ad9349e06380c918f24b8c647407980ee01e465c8bc71a091cf63db873c99d31c243aec7a5069d10062c7875d2325025604a8401195b32b4295852918fd32b668885371925100604a8bc524361004688803f195a34ac87d87490f562fac1c5834e995f143c2db4401978a025490d840119d20cf401f90fb0e921eac4118caf2435340618e85b699d3025467492f521f533a63a1870d178a32b404a8d010a9a33a48ae85729a430a14967827e99d345dc5e24401978a02546568d27178a025490d8ce91a42025468e853f0c462f1465680951a0215340f385a5065e07dc3a087490e861d54384871d0e1a15cc2b886f30b6e143c2ca8597041a341465c804910360d845ea85bb080200c491e806aa5eb00c45ea52cf865a0cbc963c0d504cd48f6954875f0e29486e63f8c93195a320c5e0854d00a20e2419e88230f4a1c241b187a70e1a1eb438f8033258e126c036521580a201b28e8c03b026e4a328bbc653041e336a693cd271a0245761cb8bd49a4f32b41c483a317b133a66748d1107ee35c2674cce91a4e2f54657c03f195a2f641c48cae9a4f2f04674ccad19d2340464183a31a4300fc6574ce9996631fc66fc3f7192d329e01983ed07f60f846534cb38a9a0e5c028803121f61d043a487430e121c74386836300da126c2b94ca78a9a0e5c02887410e921d0c384871d0e1a202c036806b0ae2074405385c522ed2f1e196824d8b42023c1154095812a0d445e280950a4614f42a18541065e1414106832d0a0e0074284801f04ce0124196822b195a09345f98bef17b22fac5e08bc71796162419f854d072619440f385dd17bb48f42b9424d995a1b8c0df848d17ba329c12648e7a42615c2126c3950dae1b8c332832d065e2d7c4738b1915fa11f41268c931aca3354018846918d604e497a424d872a0cfc196822b0a9a15cc3fa8cb319b235ec661824d199b16243f64cb3872a15342b987f9100632c43ea8c7899630e542a68573193f1ff462ec74b25f52f766958c83199a34cc01885dd0ca2181495c81fa979f00c40178c44922b00bc09c8cbc8f87143c1e841798302))) (q (q (ReplayFast.packedGroup 6 0x11d69f0847485ff07c40f988cd05fe22d29fdc111056d4fe60d682b2a7ef00841be53f5820e0b540a447898f120baa953c62b254d44b60da912ca7e70b5c30f92868e7f07b439f53f183de07cc15853ef8aaa160a9f6c031228e4bea9f5c36727b54dae2e0936aa7d3098417d5379a11e4de483e53e785ae183c94353e58916121c095837ca7c70d2c1a38486a7c307cc1a585f90a414f7e025806aa7bb443424653db88ba121a9ecc45d226d4f5e05781c4a7ab073c497526d819249b29e9c12d056d49fe1338280a4a30ca4319925124fd4f460d584baa73f4e7c5b584a3175d4f3e16082bb160d4f361658284a79706d415b538382264e0a385c66f0e154f262a6845081a3034409753c7893e128459553c586a218942a2534f80624d3a880d1011d263a241f08e8ca787154c1b253c180624bec1cb8051228d4efe09682b498cf319c3a053bd806200dc6cc53bb9c6e42f41c590cca5b34b643a253b9835a12329dbc39521914ed69da8e21070e38629dac3a1072a429a177c2ef05014ece0638830a7632ebc5128495173d4ebe0338570a75b3e6c73483e31f4d4eae9d583a7073236f29d5cf970742370a5a2cb45084a2cca17fc16f05fd447e88f8fa707be3e6a9d4c4a112494e9e1fb8e5ca74b25ec212898ea74704540898b02a743388c71c83891c354e7e24f84a116e14e7622d846ea73718b408991389f273e4c6de83871b7d3e4e1ca83a11f254e661f48402a72f126c8a55395805e36f29c9c44509e94e461cb83a3214d4e3e0838284a23f0fdc88f538d85be40da74dce9b07c23a5a9c5d38b1f2a0fa472e538b87f60f84730537987c63a829b9d0c121ba0f8c76846b983de1ae2034c03100d11cfe1a1873e8edf179c3b75135806e44d2200c3410801041626e810484cb1474132530f8a4e4c3a223c477088d1b5629686d4a22b149488a4ca78a5e329a65ec03b197948f62dd923ca4b710ec92d51f38df647ca8fcc1d723f14cde2aa93788ef3153c3bc4035806a4cda97fc32b25fd48260eb9208a60304a49b9528182424c0260cc03f183148c61839280a3d707348f5482383be48c219ec33d1045206e0f5881a8fd7079c3f5510989c644229c4c58904414b4629992d0a4a7191492953878aaa155c37453858a7a44ba9c1c62d05394e0622d937f82ca12ea9bec05d06f54dee0da81ad03294de62c885390a414dde2ae837c80b301640e25375886210d4219898ea6e7081c15a528b818e49b2675c09519d632fc66a82df05121d62034d28b00d1111e2238c1290df07bc1a3856522c921b6436886f0a414dc60e681d703a624429b7c8f7092a241a9b6c3f707ca41da9b5c5bf0a414d8e053842f0b7210129b0c6ff0cc94cce30f866aa6630af415d8a20a63f17741294a0f8272283a97ec4e109ca138c53c84c114f54afe2f68464a4db00ec998523b80020d3a879c0c70bba43cc3ea47b7a6561edc3a44ca18a56328400691d0a35300ec9994d7f807643ea6a9c0c9257d34fe2698bac8e5f19bc3974d09807603b2660c0311981335e3b68716999b1c7c3dc4cc1809e4a325cdc541225d2d7e0f5852519991d762608bac8e7f033c2f3873e87ab2d7c9a583fd07a915be2d3856e8dc348ec8d446d58d3617fa1eacc3718e60f5429485271a7e346a1eacc3716be31cc9b48d6b07aa33046848b9b09c6139c1e685850daa346c01c875d03d6335a36ac4e3186e34245cd86d509c21b842368d7f0cca176c32892fc9a7f11b46bf4d238bb618125cdc4e509ce153c2a68b9a99af0d0c3f685e70bb6335c1398d7e9a130e0c9b083931a6132d6027883291cf239c87d4c61a4760d3a5f0c76904a1080e2a7804f04052e6e69891cb19692d9e27f860496bf318498f8d0907ce30dc6a98b670ca22d7a5b3c6d50dc219925afcc3708d234fc9b18b9b16be0eac5f04b5f89c213942718b6716da2d7c93684c5020229aa5cdc4e109ca138c1d68b9b1a454d8e1f98d388e731ce4201535f8fee204a98fd31f18c30f9c630531f88da34261f383f91a11452616f91929aeb452498f4d4780aa154c1b0470f8e221c3a61bcc371aea0f946a34c37a6be4d8c61b535f9aea4d7a9b4c4e509c6139c1e783cd0046145c2324d7589c6139c6ba9171186d0f5627184e7011e16841ea4d7587fa4d2c6ba5367886e281a9b2c4c114394d8e11b8d7481fb03f435152b5a56a039a9b0c4e509c6139c1bc837b0a1e00741ea535f87ce351a9aec2b3056a09741048520a4e349c49ae8a1709a228729aec4c50996288a9adc4e109ce112a90bc0a9242d4d6625387d90f4d4d5e37d85b903ae10bc9aad35106754d4e37d8334a6a3467c3ce534fa51601c29a6c8030ff145d61a59174a697138c27393498b2a0f329a3c70123a94d16345816f05f94d0e184830713b1479602f91e4a4e326a493889aaa6030b4415a4779873e14a498042498ef20922975c52725d51f4639987d101da126c22b534187fa372232ec5b70a1e164c2c8865d26314cfe29890faa27715641be5135a26a475a22cd13b08b24cf63e4872ca67711fc22953398ca2129299bc17f22754cd633f84b6a66705fc998d13521f54cbe2ca83d0a65b17fc2d7856e819b16841e940758686033403a8706a65715341cb805106c14ca62a79256a5af15341cb8572a22b0ea42e48570998f162487d9181234d) (ReplayFast.packedGroup 6 0x46d2949c69d0a5a16c25f0c0a925251d6614481f50eb21d042808be0819b023c06654e580be5392a75d29709e153a60f084f0a9cf1b4c20e54e58aca0df2a71c64109194abe29a92ae9bc7378c1c38de0a9c33cac1ef8f3c8beb17d42f886e8a9bf15041ab45e98bd617a437452998c6e18d4290472b88821bec3d1872b25314ffe2d993fea9b3075ca6c516983ae029c37d85b9085e45a2a6ec6390cc9536e1b39107037a1072a6cd2830179535e1b383baa9ab1bfc3574071890601741bf406f80e200040374315862a499aa69c703088a13baa68c5610dd1533e9c38582a99b075ca4752bf88f24afc23854cb83ae0ce2a64c31b01fe066a3afc5bb0b9e1d7c12353318de64cc2949c5bd252647bc12352d589be0cac2de92d5048d531e94180baa56b00ec95a54c58ab2160a9fbc51527ed03c62dc80f0a98710bc95254c1891a09228cdc79b0f2e1ddc3c2919b053952fe19094baa97b0c74a5dc6230d6d52e6049823aa96f1864a5ac31d0d6d47be3ca876481e31bec8f7833481d703c400280ea99e3079c0278cf103e92cde0da81bd01212c462a085b6961b294c5868307166d2a3e1828a8e9497292c588549b96de2c9c1848a66a4cb14b4932547d844a526aa23c53728f946962d291a4a84b1bd4a12543f83a250fa9c1c2bf27054f6e31e93daa3f716f48fd52d180664b429dfc645277d1ce626f87388fa303243e8465d8a721972916c43b24592d16a238b44a967188c14254b1820e11e29bbc40d26ed43561fa83db1d193afe86a8ebf07da0fd41ed8ea6a95f52bca5883ed07ea3a22a58ce8f07f64132a57d06920a20fbc74954ad87b6412aa55c3f907d63a3a9b7d4a926de21d2a54d4a910e2126c47954a98942124c43654a78b320f3275fcebf07ba0fbc8574ebf9d5a0f5c75f54a58c460a0a864d0c921460e4c85a50c9873e0e1c86454a381160bcc06e81708b870e1c1cf8399219115562aa85c2a94307dc95c8608a93f1b6c36f848f293b06d425d4ebb87be3aeaa43d4871cb5526e0b59438a89f513ca30545fa8be2d1aa4cc623292f0c749c75489a9125182a4ad45b0df6074c96dd2db101d524e0838148a923157420685c2a89f4634a27548fa9124772a46cd8f0712365aa45c3a30716433aa44d18d28b5521e7c183e31f0d52168e7932e8e331c640fa5201a56e14dc01f9200a90714cc7da4f53809e01447a954818a5643baa3fce2507ae0fb4714547d8a5e14a47d9547b8a5614c429b90bca8f33ebc1f08fa2a8ef153c22854758bba181aa39c5db0c0d10c62188433120951c601381f3238e05c29b0c61926c151be15e89cca8db013c2988832a8d701440278e709fc701440278fe2a8d300ec6d251a58a5e182a310c6210a892c7e58f91a4a8cf10dc2198b26a6a31bec9a891dea8cb2dc415e8afa95df0afc5774a459d260f74830499d933a2912a0bc1d3058251828d2d41723492676160899ca66315b42e84b0583b6074c43849d1a6622c1416089d0a8c7074c0e689a2a8c31bec19d545f9676126c4f5545d891a037aa2dc6fb0b9d51661c58eb4a8af043414254558942128c593545385820af443054519012172aa27c6fb0b95513609c8f06a8971bec2e59449a31a47729aec2cb27e24d72a23c347068a0ee258fd41703a607344d54a4b963e0c141848a4a963f2c7c1818a8a948b291415d89ae9a7f132469f4b2384ce0a0a582d33116092ba64ef82bb15d1293e59183050612293a591ca9106062c8a93fd27f0509511651482bb16114e4e0f0939292cf24b44b3540f836a06f4048811c8dcb1b9c372859b0456503c04381c4a337068c1754951a3360f9c1fe83f9215d015602a8204925f04340cd492d925a24bc1838950a88706b48a75441a07a41141f09040a84b1bdca12492d860a0c244964b8788522e1aa1fc1d3039224baa1ed0670ca241aaa1dc5910b6d50e618982fca7ff16d4290527f862649fa9e1c25927fe0bea9dcd3b909e9450602a93c2929750e48a082c1057e252aa1cc965124e0aec4a754378dee1bcc4b1543586ea01829f5c6df27d64daa567c495159d50ce250849b159509260988248a863035c237542f80360094050542d86d6018297bc01525ed50ae0d682b4a85311a42fd5427a42607da4cec9a1057a26724e3c9d9057a271aa12c6ed1691508e46c82bb11655086189825917ed507e309825d04fd503e045940e8ebb1d74a0f43378dee0cda588ca5916220c1c5a44b1d86062c72a0fd25517611d7692a875c94930c1452453b1a7625084a0f8a1ea843128424d8b98a83f124c508541d87c63caa4d9c2bd13654f3e4e982bd13d92bce9e78af2a83714c48e851478062451c0fa541996522dc416089fa9507133c2608a82960718ac3168b02a82f076c0e781d5134150569809276a82745d423952a789ba4a9aa08d411073e0eac7005411a0f60e84705540f8b3608aaa06d25301bd502e29d93eea80f1414a0354098042007400a8207221601825a6cb4d14b60c1c58951a18db61b4c30886b081bf037c8d04265a60209929eed3e327b946964f581c914b111d62f78474968b46942ae83b896632d1421b84271661501e28385c2a8071b9c36d86e50da6500aa02c08100fe0712a01c55f04195006a008b9f09222dc2a00c49d09262d722b1c0ff05aa158a9ffc1b505654ff61a5834508dd)) (q (ReplayFast.packedGroup 6 0x23a631c91068a470cec258d3090cb1123e4b7843b16d5104e0e181bd09ae1084374848f068e0dcc209836709b210c41e38682891f123c2588416873717041b9841c870b0e141cd838f1a0512161a4853f2a450f1e069853f0a86148c6a583d71a31034e21080d309de0f1c0698a7908421b44242452387b60fb46834485972e4962231c6d30da2536a1e3c4df09ba0f1c5bd843b12ed0f1e1e380d314f2148c210923527fa13bc91c84f1248a06ac0d783c522b6107426e8463086a10ec5ae88f523d9118e26e84619312134c49a43c781a6108436984ee81a70f1c069846e878f034c2428421076e0d2c677848514f2148c26e84d908420d9c1b488f30d0611849b58521078a490a069ccef090a29e429184dd09b210841a280d311d20d9c1b588f308c611841a9802926d60f1c055841a91d30d1426e84d908b623cc231846106a64dac91f841d078e23a2069d4f501a61f2c3a1950f17d232440b4c5352305034e26e84d9084233bc242852301a629e4a7a939d075e512c1c1876b0fb2129425386490caa05a42e08557083a2e640de843b298105a626e84d911e60ebc1a286832a520d4c26e84d911e60ebc1a2838309be0f141e3852102d201241af821319c105a626e84d911e60d14014816922b54e761a2838309ba13641dd8bed1ace542c1b3836b06d231b44798683008a490425d83c7267133be2428a790a46137c26e84d916f223b44778cef273a116c1a9863d06da1a0c25b539d99de137c26c88ef11da13745bc848514f2148c22d83530c7a0dbc1b686830976023499cc169005133be6778a7885b30b640a452958dfe0b643344cef89b2137c26e939d16f118f622d93db24d2122436c8641036a443429083cb097d121626f84d9090a2d5431e8663871a0e9c5ed463d89b2137c2428b550c7a034c2ac83a717d918f626c84df090a2d54291837d002a0d5c31e448594f2121422d84dd09b22d6c26e84d92671121626e84d9090a534a31ec3a707322f5a242ca790842512c24286df0db6104494a848a890b1084a258373068e29e429184850d06006c1ab846e890b29e4210863d037a106c1e3812728960dd41a380d30a4653d42428d672a1e1c443d4866317da0e9ca9b466381a653d426c95311a26238c299834f005600a2242c421289618f424284d7037e1ba40de841b02460dcc1a391370a461364a97937513f22be42c18b6b22fe198ca338b6f25be0aec677553789b2048c4fc914d225e4e04533896f01322fe409c8bb8aa5f1364218463d8842512c1b9834714f2148c26c848b0db218f4a97841b078a148400d835711c654c4210944b06e6148c24586390b0554be0db8413097d512e2448487037a1b7c20e4ba58e06480a4c0c4dd09b62e4c21d8980972f06b42784a7989b613742108ba52a5e29e491a8b9694f310845d284dd09b654bc59c80d329ea1b2c0d08b93247229e4184869b289554bea978421174a54dc1b384df09b654e491a8b84aa73137ca978421174a54dc1b384db2472134c538553789be136c91c953509ea483436886d3091a06f420e8a7109a62e12a9ac1ad091a54ce36884ee99df16bc677553181a654ca4c6c98d2a622d924c6c43508662632a99c3991a2554be26d952f086654c621d896caa5f136c5b2843513192e9626c84db131610ec5d2552d882e106436f81bd091d54ae0db84bea47f105c20c86db247d490625b84b90db64902a94c4bf036e1062341c6830d0e1482a90c5350d3e51caa89c98308762e621c2cd2d070a344aa75c47f06bd534e5ad9339886a260a600d3ef0b06156420e4b7d974a2d8c220898a91ef1b7c208848e886310c447148eb8aae18f429040d381a617241d294f50ca2149c99c87db0ff215da069c3a52a2654841f980d291d302b401440d3868a148ca7a84210ca24ce43eb87c92a1e23ac2398c2d2a5201148a688f72a4e2df41b5836706d223a4290868322b612dc069808d00512df65be915f096e12e436c81b5091523aea7a93390fbe1d2c32885690a4610844758bb925f62ffa475c345008644bc1dd88eb11ee118c230845b16fa0dac9b5950300512df626f84dd09b22df45bc8b918e0613ba47bc4df09b630045c884ef0da61c0ca758b8291d7137c26d88e906ce116c47548e989be137426c88e911e6534c47b55298e121f24651950f1a51549e2c98595096d54963a587deaa471654290552197e253d41d284dd09b2194425287df0e964bec64c551387d6544aa8fc23717fd547633f951b8e021aca2c7c0370fd101f626f84db00fa163c1e14b9189be136c26e84d917220d9c5bf4523aa2a14f42a0852307e20e946b9551980860282291d4f52a2a54641f885411932148c99c87df0e96460c5f85519aa2a14f42a083f11ae54abe32a92aea673137426c9338aa2f0d9c1db551587d60fc4a89cd1907e608dc60a551187d60fc468c550f8bb6136c26e8452aa1b129c02887d70e120d7aa85c4dd09b204e425394ff2a131f243eb550788fe53faa82c7db0f69540e03f80850835328e26f84dd194554063ed84a6a9ff136c26e80c908a953f611b8c40a9f71c2496654f9835a1222a7bc05106bd53d61f98c41046e0fc46be54f3810a0282a78c03121f61d2438e804f00da110403447078eaa01ec11181590e0d53be2f38252a9db195c1d5857698bb31743dc51b58e06) (q (ReplayFast.packedGroup 6 0xf8c6a445918b22164c374524fa80a4f5a5a6c31b03352c8683c83f91d392a3e37f866c949b2d345478a4d06122c82547c303151d49169228f9b07ae3e9a922c3ed07b63e52921c0f706360a0a920c3e120b948fe04380890b45487636f86d30cd934760558d1ca41751eca238f9b0a4a3e628f6c6d10915477e386898c86870d0c76683431d8a0d0c1f68eaa931f4ea44c751db9efa19447c051298bda12126a9c2df261a088a68ec3c90835345e31c848a9a2310ec954481f903e03aa686c64527a5341609f921499e7013c9794cdba6764b32666c565041e44fc106456faa021ed2205c08908160f3a281cccd2429004623e854d067e19442ed8cdb002200341b187b50e121dac40187f50a0615bc2ff47c39892101c1ab8015002e1f0c1be4cdb8bb61534296847d0ca2115c3e587c90e1a20449964cc9880e0df265cc3b3089d32c604c80ea98ff01441ca847d29d61152633c3ff265531568ed80b89827072c04c920a97ab16ec21d9129230d2ed618191de970b0aeca444b83a60e20625c0c5390b6d2dfe272921c96fb17cc1334b798dde4c42597c5090b6d29c6217948e88b32bcc51240bf819246a427d8458817302e40cf80be884b109450f842714091096212936685f706d417d4a03814e530a4c0c68527d1255e30c866a91fb18ec3364447888e3b4475783ed1d911d661f983f11d591c8606794ee8d33033c99294ee8b1b14ac0fb458b819e4c9a27cd4072875111e22383ef07f643a2223d0c107ea42e21a1c34307de0fec8724343a17a0fd485a43318b2a0f4a185c5790afa1482127c6d905f508762238bfc81a303440e241e98a2a14342c1417d8a52520a04dc51b0a1a16da03cc50f0a0e160a03ac25b055d00d691581928027004c6798233046a29c46094013865a280c63f832d065e004c16f8cc925c211dc6868037006a3474136827319b631540fa87490e66354a01ac01305be332423b8c7f006e0cbc19692e11a1a1fa43a48733006a3154135898119b5004e63f832d065e093c66492e108ee343401b801304d613e462a87490e6600d2009c32f065a093c66492e11a1a0d0c63f8477006e01e404a81e9176a0c8c66d81f50e821d243a387550e421e4410e8223047e08f427e858d0b160804148828f002601d406082670bde347404d817d03521fc419886990619026e187809b06161a640eb91388b1731fc23b8037012a07d43a0876d24ae2f52127c24f18fe4bd427cc1f518fd093e63f80950e821da412784f919b5093e1448759000a093a27cc74111fa13e42c548fd8ed21d548d38223104e003c13c88fd04a9162e3a087690eaa025427e85010b1616342c4825504a2003c08b80c701960a5c10e8c55047a09e468e8d17046e304c3a1870d0e8e1e4463f8bb5012a0cb4191821305aa0b5c6888bd512ae2cbc185830d162a27640be86992735255e4ab93af13b92cbe37d86cd0fe220240d485cf03a653c2538c3fd1a2d280e65c824d046208bc6828d1707d2304a4c6c54f0ae1260613992cf1a3a175495748fd8bba347247bc34d07d64552477c1d303ae248a364c61925291b161c1914c8cc711f4966461b8a6a4ab4a3945eb8a824b7a2e5c52b1961148e63390fa886312d423844158d461b0c2e5441382ca077c0cb43c7814a48a21cdc61b0c1a14821c2c271227d03f62ac837881a70e6c06984212a2a03f40d0c4f10356119c1e340fd89be0e1426d842107362cbc06985fd0d8a068435f94e9247213bc5018a710e061c045c18b8101fa2e121e3c4bb0d9e13ba1cdc38509be137426c8b790736104c1e3836f06da10c41d784d909be23b447784dd16f2136c5bf845b082a123c0878470882b23bc476841489af116ca4e925888630e6c1c284df09b613645bf88ef11da13745bc8413078e0db4341836f08b610c41a984bb091f05b499c4431878e10841de44158d0612ea209c4df09b20e14209866316a9104e26c838509be0e6c47788ed09ba2de426d8b7f08260d4c31e441388420eda1dac1dd028d0e6e069854327390e161c283b50842118c1cd83c789b24dd424743b5873647b219bc6a9231d03f61608309076a03f419b439b87360e1438086cf01a6108492284f1078a06ac8c784bb08ce54421cdc39b13010ed606985fd0d92068435f85c90a450e6e1c284db0842118c4c64385a47e480c26d84d90736104c91f80d308420e142f6944a870b108426d920309b20e6c47f88fd247e0e149b5841d037a0f1c069944b29c6119c2429510870b034c26d84d90842150c29d8385076a2d8a1e3d20309b2136c1cd88fd11fe48fc0698421078e1054a9684170bda4daa20ac4d90736480c26d923f08270d9c5be439ba47e10841cd845b24810e6e91f9203073606dc20a924f08250e6e1e2923f2406034c26c84210736135c36d85eb083a0d9c218834901a6148424285432a21135e210923f09ae0d9c20e845b293d135e26b80d3247e23dc210839b078a0d249fe85210a86490a9fec01b0a1a0d5c92148f78bda12ec0da81b911ee17a2921d23f01a6135c22d84bb036a06e447b85e924864e7629f9510a48748fc210841d06ce0e6c1e28349240613642188520a47f480c8f6c4dd09b2544a8c7c53f0b6d441e3418521078a12f2677d2a10076031c8c74b9789b6137459c82c1141929e62f585ed26fd23ce0b7868b05f5) (ReplayFast.packedGroup 6 0xb4c0d48861115222ac088811511d222b214dc2cb1161095e18b80a50f2e1e7c19581f303de0bfc0698441085e110c3f781a90c4e044415b88b3115222ac457862b266a22b20d3c31703e607bc42b88470b76343499288cb10a62124953885882b3057437882ed05720cec03d879f04260c5c0ac81a31086044c97f885105ae2164251884f09361284429933510a9068e19d8797062e0cac0ad82ff01a60a6c3f7415b862e029419d879f065621cc08981a925fe136426e80d311e2241447a94d9266a019c4724159862e0cac36585bb10ae21cc0528113035101ee3cd877702ba0bb415c831703e607c40d1814f05ee01ec36385bb11822104182815902b60b2c458829f047e3d746788dd480f707cc0f8814f05ee069c0d2879722d6057437882ed04260c5c1958247048a1fbc2a8807b068e18cc315862f1046095c3a782e51bbe495c60786728e9f229446588c284af07cc6dd8f6524ae1d3c12b4823860a0b2c452425785ca032c12b4673806207d21a3c79722d6069418b824503e607c40a782f710a622ec47a867305fd01ee3cb916b034a0c5c122807b048e07cc0f8814f05ee0d1c41d8849060a05641728f6519e2377a1a3c1f303de34343cb916b034a0c5c123832b0de2069c3f7855103e2053c17b834711622304439862d052e0c147b28ddf202a00c40338450868f1e5c8b581a5062e09140f981f1029e0bdc17f8441085e110c1a38673116e4cd445c4673860a0b946ef9015016a172473e8237202d0d1e0f981ef1a1a07c40a782f711c623b445f88af06ce0c14172862d20263d946ef85cb20290bfe3ce88090f3e1ca418b81f128b61784904415d85da0c5c19581f303e2212c46a82ff0b761bbc3398347034e053c17b88b502aa057443f88cd22c608ec41185a511a2110c0cc922703ba189c882889e868f0bb433988d50dde0c5c2dd884b014a0bfc19581f303de0d1c4538d0d11960b4446488d910ce1374315811522710d1e176867311aa1bbc18b85bb1096029417f821306560b5416b886711b2044c316939b068e136426e88c711a2232499a84a3118919ce42581d105aa219a17fc6710ce619d417f510589862334882925885371e5c8b5879f065602940eb8715053606a299cc2bb057a21d28b1c6ef062e024c91642ed83e609f4086916284370bac10d82eca66b1114a6b4cf1806233c2996c2d504f9232e0f981ef119533ee0698cfa960b2c1446881d510cd4c9e45f84391091300e2f38c030edd4c960f981ef03e20be417b86d927954c5e2d2823a8bc31694a5c421b843617828b1c50d0a3607c42db8ddba85e08ea5bcc1f303e2376a167c51f03e6143428d81ef0a2a34345bc82cd059e4dba5bcc1f303de343428f850d0a3614548e288cf26dd10b637c85b922c610b2451c569042922861738295052e44e244fc8d110ce1254464489d91120c0c45f4899909621241818844912f16e4a44487983ae5182289c1d70a2520be21d8b78862f07cc18b882f112e21e41909316912f20bc18e882f062e133c264889f2a3a2272417c8a3105e134c43c482f862e07cc18d9316862f226431188a3105e0c241828879062e225a417c8a10c46228c2fe88990df64c9443c83170636225c2d786750d4620bc3d0935303e60ae4086827ca64b188c26988a291970b4c467431783e607c418b88ca9bb7376c16f8de8a62f0434141531183be0652876c46d08d243b2986c08523ed4c1e5b78a6709962d8a979c54f0a5615ca93ed2f324fa0e641c38e1ca5e749f4708838d1c2949f61ca83a70742428a926ce9d03023c728ffc1cf039a072c4b04ec1839a072c42540bf82fe02fa538d3710665247637d9354921f10ec213891c921314cc1a749038706113a47dc77f058d21b62dd886c91f31c0c22747a38f4647fc38a477f8efe1d0a448c6db0d65221e2c09332910b16bc3af48778c764fca436c1ff048d217e31d82b4909b1b64359470b9d560f9c85645bda6e63b0485883e91d5d0d1e26f83468a3b1c2c03645198b7644aa285c1d328c10d2e15e915286930c4c12c827c868f16f498b4345868a0d1c1a4834b0a164f8c24486d10db206b48a784b708de242431188868a17142c1a2834b020e11c2289c5b914e1142e484885f109a1464289850b0a3a21b41a28349069622142378471120623e4311827904f60b0447d8309207a0f7c820485f920624241a2834b10be188c237485f90be126c48784d31121217e43b84d310bd304e20f844a8eaf179c3ab48ffaa12115a470c3a52149236e37d85d091af10ec60947878f0e48c2469c1bb0dd1233e31d82b08eaf033c16f82550eae464a465c16305ed222e1948325058522060f385310b0e49f487d42fb84b20ac415786d905f5154e36c86cf0cd101562a9805490d71b64358484d90d6234c42688e11116233c38084c923aa2202435c84d11c20d141a5886b08de185c46d489b814a076405d484d909a220492684c7119d225621094e890d7124c25088cb25e621aa426c8d71136496c4264887910e23fc44a4909868a0d2c086847091ff23fc4844903868a0d2c30f846e91ff1314481488b86920d2c99a4887910e132c26888fe910f222c2618886a5eb096413f52f3868e0d2c0918488a59f06d40d68196a49b059492642ef85de0a12957d38b27594ab630e866aa52b101c9974d4987f6))))) (q (q (q (ReplayFast.packedGroup 6 0x466010807b268e04640f981f1238e056c0d288c1120a235443981870346073e16b84a112150696010807b268e04640d288d110ce128444f88d90c724d820d2c317160a16ec08c802103e607c403d91c7030e2474993937503460b5c93094610f2e45ac18b85bb123a034ca2781f116f206941218f6124ba51b20d2cb790f2e1bec18b85bb065607cc0f782df05c60b847b58fc10fde51b43168256834707cc0f8900d05be3fca0c3c07b03e60ae413f8619059e045a0adc02103e603fc9964117a8a64ce4459402182320084422815b00f6045c18b888d0b7621fc0eb81cf23b9056e0f981f100f6471c010887d108a21fc44681a510f61bec18b85bb03ae07bc10a82b905aa497417182e10345008618b802110ae07cc0f8807b238e21240aa889910963b045da879f0e6e056c0728187012608ec2d283f323e5056e0f994a500f50466109829e80430c5c12081190396029403d811703e607c48e3832b03de056c686802103ca230447a815509ba0a64389879705a10a660f981ef1a1a23d408a84f310e507960f983170396029403d81f1238e0cac2dd86fb23ba1e5c14c916b230e1c540f2871302aa22f414d85a5068d079618b85bb03e607bc68682870656044415782b70c4e1fbc0f281f305ce3d9410990151bbe4ca460792fa83cb07cc0f8807b238e22ec08a851c804307cc0f7815b1a1a0cbc18b82410232072c052807b022e1c0427081f1238e0cac0108025095a136c0ab947103ca16ec37d91dd0f3e1e5c0d48111056e189c31d87ef0cf2230c45d8115092e218c45b81e127264f5a0f2c317014a07cc0f781e505a3532c19986f70572233c48541e583e607bc68688f509b60c5c195879f0352044408a82af05a221ca0adc317048204640e580a5022e07cc0f8807b238e0cac0f782ed02b6136c0ab834b118222c448586790dee0af431694cb0f3e466c0d48113052a07921a5c1cb06951476279886286970c5c2dd91dd00f6073e380920305fd056e17682410232045c0ad86fb039d056e0e5807b0e0207cc0f891c7118222c4485890102aa1bdc15e862d0cfe532c359879b0bfa207432c8569229e07840ad42ed8482046403d811705da1694264834b120219fc0ce434b862e16ec1a3d1f1084248d2176c07b0d6e185c03d429b8e02458214cc3170b76034c17f42418232072c18b80a500f6045c38081f303e2471c31788d5048208dc35b86b5244619c433f8299114e0a6c30b88d88537233426d83170b760cac379939b09e6219a14cc1f303de343446592811192236424d88668483072c18b81f10476169446b809908761afc379829b11b2086646588a6839f0c5c0f888d7285e4c5a08cc119060601ec18b88d5053e0b5c46c86f3034f188c35b85a511ad069603d81f3034904660f981f100f6471c08c88a5034b0b2c0ae411983e607c403d91c7116a046443182bb11820c5c0e585bb02b2518208cc07b09e6045e08b834711a1045e08c8117034e07cc0f8807b238e0c5c195889d09b2073c37e81a504761694267887d111a0b8c2dd8437244e2e14313862d10ba1b2444741a583e607c403d91c7022e227408c8317034a0c0c46085bb113208dc22182ff069652dc46141a5822e07cc0f8807b238e0c5c44685bb113a069408c8899046e0bfc1a594b7111d046610c811911a1086608c88a703e607bc68688c9092a0b2c8e2886682330464167887a834b110c44c411983e607c403d91c7022e0c0c16788a4822f0b3c08b8119099e21ea08cc11703e607c403d91c70232133c43e4119822e073c26c81a7062e0cac0f981ef034a3eec17281190b76090446a91b10f3e06a4089828b03cb3f1416a8872823307cc0f781a51f76069c17382e5062e045c0e784d90656079412381190eca1d8c0d482990d99079608b8317014a133c42241a5834e0c5c08b81cf047a07941a381a523621e7c0f98f65062e08040e784d9065606a4089828f201208642d28213202a377c29585e100d108660f88dda83cb0c5c11e823f09b20cac17281191141073e0ed81cf10fd046637e86f911a9045e16788af034e0c5c0f981f100f6471c45f821911120bb40aa883f062e0cac0f288d110aa47fc4828bb5014a4a943cf80d308821cdc39481a9030e02dc0898119022e00bc28e42ed813221520d2c1f303e201ec8e3862f0dfa06942a8843923ea02641fe82ec8c5f22d40aa887e8bc310e437e91f501320bb22a8c55102aa21122a8c1f303e201ec8e3884885db076c18b82ed11190d1e267887e85db16ec21b948e853f01ec0f9815c85370c5c052832b03e607bc7368e7d052a48a20d3c1a705362344444831710aa24148c3916d17690a6e18b81f10536212c43f88d5014a072c37c918708861d948b58729100a02ec2f092a885370c5c0f881db099e211444680a50b76461c221876522d61ca440280bb0bc2516a0d3c1f303e201ec8e3831710fa22fc45a81cf1092029446085bb230e110c3b282ff0e5246c40c280ba82bb188c13f407b80f60bb4486885b11ba0c5c2dd86fb0572075c0ac833a80f70bb40ae807b03ae074c16a884280f7057437882ed057207cc0f8833b00f619c4361867505f22304424815988760bfa03dc2ed05aa057437882ed05720cec3cb8213062e01ec0ac81a7053616ec18b80a505720cec3cf832b05fe095c0698441085e) (ReplayFast.packedGroup 6 0x6cc06848dd83662df246dc1b3299d23560d994048beb06cc2fa45e9836617a2469c1b3270d19760d9865c8be706cc2f9479983661e6206dc1b301b523460d992188abf06cc2af45e1836617822d6c1b30b5923360d991308dd306cc37441c583660712465ce1307f23642464c7c70cd1231e0d9805906f92316293935f0c09230e294834e9183128459e40118726149c00848bf8e861c3497c48bd818e4b2245dc03108a122e6018927b22e622de018804f00d922d601c834e9167248c48f8493124d22c61d19200915f031c07648ada5ca3422455c2890e4122a62ac8380914b2dbc27289fe913f0b7c601489d875601b439780e8903f00f440f489388fa452a43fc53528e9186e018861a82330b7c08c44e7912629b2272c495093e2d82271c04f107d0f5601d84508377084415a41b3837606cc27283e707b24d6c1ea41bb836606ea270c71d107d06ce27184e7269606cc1e641bb89c2139c22581ba89cb1384273844b037634e41f9823718450f5611b8c288383014443f41bb83760fc41f28d38837735341ec8d5e8367141c28784e309ce4da48b883cf113e005c00e835722fa0e0c0d981bb07e20ff460e8c43185230bc29683b3002230da0ddc89f187a0fcc6af83b307aa039423941b3913e06cc0dd846d032a07046398d6b187a34c423e818125f907060dd81b3032a070427084e507fa30745fd8c2f08fa051c5dd889d141d227e44f8d1b07fa305a44fc3f707f230f244ec4cf25f9224e5248a50911b4d0c4cf830513410e1613b838481e3109c078487f88fa04e406484a70fae1c243e48d3a90fb1774296869d0b12181c40887550ed2354a42dc26704e24d12422c26704d24d1218bc021062e211418e885a908b0c5c010831b063a2114449887d12192116010831d11b90c5e01083170636134c422431780420c5c21d831b09a6223218bc02106020c5c43f831b111a235404c88998de247e243fc899062e16ec010830124b616bca66887e91330c6c010488f8f3a2024444c6ef0b5e344243ec6fb00420c0418b843b013247e243dc6390cd121cea6e86cf270121c60d784f490c7116c2444859823a051a02cc05d00b1215e1f2908c90ab02ec35e921f0e45214e0ee91b7032521460568028909f027c04e851e9097116c8969258882316542a08559075e0d5c00a801706fa0dfc1e9841110761a0c37485830dfe17aa424c53d00860ebc1ab48478a6a2e0c987400180020034076473d8e7a0d8228ac5150ab6156403080289087453c0d69258908307440339179266115de190819a8aeb15dc27b8574907f00bc931455d8aba53421a2c34527fd0c2e1a2830a87370d141cd483d868a441a341c3450d0518f61a2863c90770d14475448f868a123a01ac3450069208e1a2922a8f8f0d1494c47c3868a47f23a7c345281d1cde1a2935c8d930d149f546bf868a502235cc345282919e61a2936a8ce70d1499b4635868a49da079c34501e503d61a280f48c5f0d143e345e1868a1ae22d6c34522fd05361a2814c8aa30d148b24521868a442a08ec3450239147e1a2910c80530d14014451d868a148228dc3452262167c1cd450d8a3e143428d851526dd11d60dc88d2830f14240c344018dde48b21a5c1d706750d1e2dd88da85ff108447b42ed80be3332173c67f0d5d056e28f815a82fb14dc0be42e38a5635fa170c1db11dd0b46042951880eb049403a42cf8b7e347215bc3ad0f850a7e0698c648537034c685429981a62f92132c0d31ab1095e0698ce68487034c646424181a6309a10dc0d31ab908660698d3683cb034c6aa41cf81a6358a0cec0d31a49061e288847482bb0d34a3f415b8c7e09920acc4dd24a104660f58400820b0ca4082407b815a50b2029c63527cd008608c807b062e008442b884b0b76057442a843703b6523c2d294bc8043014c0ac815d0232008403d8317120a10e437e91f90982024c480867f02ca4e048f1819d276105660eb8119062e16ec0ac91dc80a7235402981d903a2056a029c02100f6147c286851b0a2a014c0ae88d10982233433f8165033a4e048f194a911b1014e21d8317014a01ec049823701761c8c3c281e50b5a061c02984d909b6234414d88cc830f073c08c802100f607cc8a888cd22b244241fb84672021014e18b85bb22d61c548c38785107a02940e7811906560b94173871300a60a5410d88a70fde061c37c88d083cb0c5c2dd843b014a02ec391916b0e2a461c0e78119065607cc67f901703ca0b94379871311b20a5410c41e5887644620e7c1f103e601ec8e381cf01260c5c42480a50232230421d92a51169073e0f981f100f6471c4248119062e08ec2d288c10b7610eca6688b4834b40841fe8e7e82b7219c0ad88d08347075c391872722d61e7438a86bd0675061e18b80a5004201ec19581f303de47a4210922327f648a20aec021268e01ea0adc4f300f5046608c802100f64d1c18b815d0b76056c58281a3034a061c930885910ea241c17f9153059e508a0c3c1a302b6008403d934703e607c48e381e5267251843cd8777039e061c18b41e582b6008403d9347039e0b3c45741cf839e128442141cf862e16ec22182ff0cae454a0d2c1a302b6234443384a111b1068e03d81f30c320b5c13f4187917e2154438925d05be4e0a0aec02100f64d1c482807b03e605740ad81cf10e5)) (q (ReplayFast.packedGroup 6 0x2c345278b1d202e126c5374b1d86122c7296cc5bb0b7228ca0c3c26b030d4b560c281831c8d4aa65278a5ca45b48b487d52a7a4020fe47315299a31e4a0638285909d770fe475d526f93ce124c4f74b85836a2e128bfc6e30dae19927aec6df1eb9036606c917ea20734c42a84e8d83063b4a47ec70311f93536881926f07be3a32459c8b31a9a0fa41fd8f24a4f716641e641598dde16e40ac459d8c2e463a2ccc5990b3942ae75483e721551b9620c8417035e06f43724caf8a0a32ba93bc24908764ec2937d1031d1148b601f922ca4c7133c5364fd99fb20f9c737526196e227f4a4a8b2aa4a31bfc359524f835e107a920c6f311ad0bce179915da2ba099a916c0370076391a915c6d90d9e1992911c0cd11e6093290fc309161548660f880e125c2089401452038cf210728fec6d123a947c631f87c28a4314841574b2f8a2e2cba8becf9524021c2a7cacf9507be0f9c72e4f959cc20fe47ca4d0584b20be25c2c1ad032510b61ca8d04885710ac21641d383a62e1201ac0210069216e2f7885a830f145c0c346858d0a45f2482c5bf120947a618b80288abf07fc2af4b858b762e12383c1eb0e0d02fe01d80be8c6b4fc431a43d58a9e0f528f1c25d04f947868f083ed2481478683083d720d1471e970822727c1471615993f10a4146e658583071659466e8cd83eb07e241428dbca9b156a0c1c51751b19ef2480482647c3a7e21f0a8d2cb7513fe0b04596519d872a41228cdd06907ee4132578d4ab07e63a224ebc2c1057a275a4e8c9d115e12be657c89f905762c9a8bfc0dd038945f613082f8a2f3097c17b48cb87ce232a8bbc9ab093229ea8b6c24d130246e28b2c51f0915458e1818b1a9abf4f1c6af89e2a2c345846c883e11b3145861fd83e31c51454e045822a81b711c406d92bea2a3290c1848aec9f47004c1fc882696ff2dfc37447c78f8e4d827afcf691f563e8c7af87571f11023604683cea2630f6c70946b58db61ad219ac6f7066920ee36c883aa25b382c1c98e0291030ff474a468da5b243ea2afc0950abd0d061a0888089874c1c2618a6d098a2da2247c48f097108760da80910a4105b610e882682d705b40b5868c815302a496a43d987e60f641f58ea6a1930eeca0648e1803a0e022e1d0c90b860e3447051198bba2312809c6410acd049e0939012a21f1474698c6411a6143fe30b94d49f3f43fc7cf83951b8544361b78028a21704e477150ff874e0e346df4fa79cd20f747d350d59f5e398c1f48fa2948b43545224e9ba1fe3a6a884c54306ad43fe1f490fea20f41f470683a3213944162ab8646a02f22344d84afd95fa27f44e582bd13c517de2fb827e95fb45dc15d82c115f940564f59455168d27de4ff89a3099627da6afc49d13dd35666af8d58a027117c244500d937e50cc56d50098a6614dc8d28fb68d4f14ec35388da952b0af454a4b0f82ae2c3a334c6df0da619a2801c6850d120c2a41dc5a310753ffe07d80289ebb1b647ae4fc18912191a7ddd04d0ca642e26a1c3df1a853dae3e386649ec33a3c1f3905c9ebb168c31f4ec18c6e0832639c01d18e53a96752948d07465162752cea51d560e5c6c64e7d81c600a25a4ce7d16913a762c986850a392dfe5bf86410a3939f64f88495167d34366868b4e9a630db42b34af195e234c45a34ddb95da2cac93789e283ab075448c4dd58bf6036c22e812e9ad71a2428e4d63827e04ec6d74d5fa33a04ec6c04d5d9e923cac1d18dae9ab346746c44d558ca23a426a6d41d1e7922ce7238e5107c2392a321cdf720ce0e5c82a463f8c8618fc28e4249849222ca69dc683091e12f24e7c62d139d34e621b8d388b3b16743744d3988724e9237ac6f30dea2daa69bc3ab0726363a639c023025d1e663cc818f031631ca698c2bf13d5342e09f8d0a815f021c0574d1d9a3a195c32a909e952f2a5c15d89c29a4b349474e4bd380262f4c1d18cfc87134eec9c88e1907123882692c3e72115347682386512085346e2b385509a23449c75f4d0d95ee0afc4f84c37986e3a7a685c13b1b4533fea268dee8be707fc04a85f30552164428e4b3185822cc2678cfff07be400a673c1b7035e065a333c6d90d9e199a666c3e11f0d323612f802898e704bc0e24c658f8e16b22f4c6a90bd1310e7c683a31b7530f6027854f260530de3298ea2985f03540144c29985239a42928e66985314ac2988ecc984f15443574c23929a25cc15e895a91b3119c24448a7891e12ea08bc11711b2219c15f88a6983b02440144c178d0612da507ca0f25c12bce970828088b32bcc9e78458936726cc4e14b01966a0aec5804c0390be0ad42ab858297f71a8434f90e897cb14c429a8f4c97774a241264bb5964e0af457c4b838a3e12225bed50509492de631c93e4967b0e6c46442f185e20bcc11d44b589322e7223ac4b508e92c167d786a11f11292634184bc941f47848ba44c389a2130c5324a0d82d6059c014499f811a0f4a486d53509e1242e826890782763c9a090c32f02420712482c3c50d0e54ac20f49018926128450648f7880e472a47ac527221d23c63b4877c91df06240e248ed8116071235cc2cb0d7123ae1e883cf0b3a12ea474c8e9027e04e476c48e99b7204ec6ce41b38a6207da02cc1b300b115760d9855c882306cc208451b8366146a472c1b3249d16460d9859081a3) (q (ReplayFast.packedGroup 6 0xb5c11b8979046a08c408c80710dc209e4136892f0a7e16948c792df0b0a448c21082b9149e293437982d5111a3e542859201095e173c2dd881a92f31b840388119046208d411b85a5125e25e2584cb4b151a0c245d9499f96122d3c57181d314510c1e16e830709cd263e5948b73061229a24bcc421057252c423c826b279e293c526888d0de6142c2e785bb122a11142738abf060e2a7248ac5b90b762c3496c83091591142e406880f0f2a1e8428589152372139a48ac44507722c344b3835926c522d64c78f8c8dc3084c08c8235004208dc6578b2f0dc209b413c848512f2521c9008e012022245478b46e1846a08dc4bc820f289a267c7a88f83131e153c37088b4933f30649008fcb280a41fa4c7c6511f2125e67c6920120f52316222918080e30b5c038484b8a9e231228ad0951c0e3e242e5908281af45dc24f8491134d01c608c8caf165e145411a8021046e212c16a81190426145406b8235046e32bc010892f08f211bc0f180fb021e037c22d897924fa50540388059133e0f624bcc979260e497c21c8437131d25e69eb9387099e526a481c0ab083d21461b992528a2b035c22742f785ee06d428a484b890a0f6223acb8712f2109c9d240d7a81e112c08c8213046a08c411b8b2f195e1c1401083b906ce0b2c32380d704f23e8c94c40d786ce1034237847901ae119423a810f183902ae05588508f8f1644a4886e88233084c11a80210b6616d43e38118879b4ae430141198c46046491a890305aa084c10781190b6608d40108237109a224423780df109611741a2901306e60f341ec490384260ef408cc623023122463698890823308d46788903023133c6380920d08f211bc35993fb035a03ec33f867b08ca46eca718373089104661098235046211e413582370d1e0084227844b07724f1c20383450baa083c7ca93d327ce48043a38fd90e16200c2a78607204633c4858811920fd514e06c88dca89f130459c849513d1513672d92011d2d511e3698566909b1b4442654358e9e051a5cfc17f1dcd2c1e9b8948896072c0c5838633173d50bea429348a8470dcc809541d8abe0d12a0ac01307420e7c5f54399874e0e641d28e16a81f084c1de54098122147a930cabd16e216ec930540793de28a418489aea80b1944a3b53ff889630761b5840f080e30729fec0b51781148e2a78522a7f700842da93eb8aa21aca68dc0210b6a346a9f4c5b50042440c35986d10da617ec69883449a371acc36d8d1aa7cf05f429a852b217d4f964ba843b16e54f8e5968abf16e62bfc0e989fea7af3e249009078a2071b6c88153d39f2a306495b90fb0a561c2a9e7c2f905ee1b3c0d5914ea2c7458c5964989925a26228c6d18d28c14f2e36893caa78f0ef49e383b8a7971b6436f8b7ea78f0da422543c786560f1a9ddc099017146368c685cc916b05f445a53af8ca2399a3a8c75100a94e8630886a50aba0d129b7c0391cc54c9636c86df0dc62dfa4cfc595133d4b1e76d81811cb534163448d04975b0b045d6518ba3163a9670c83fd1b19214e0808ea510a542a69d0948b21520e5c85f44bf8d0612fa5dacbb516d941de1f683db20ed46ce027854f26dd30ae52182bd14d5234632a86571d9d231e46892c71855016602c81c5118e02ac014451597ee0bdc0db85149d4b027c04e811d236523b604388ec9857234499243898c7219b215fc2bf15c90dee1c483fd1d490de61bc837b0a1e30aa9d6d3ad1b2e0e7c6c653ad87420eac75548e1859e23829d4c6a10d3e41ca9cecb2d13fe0aec57f539382564e4a9cdd07921160f8484b45f78bee46729c9c0ad28694e464b982c1123526ce4d989b6933b267452089a1057e29729c3c9a314ce1284535421d837a08729b3d36707f20fdc74950fda1fa3a5c1fe907ca6d74e1c1fb936aa71703e40c4805900514e1e82883df20c14df650a8a23092628a293dd27b08dd3236a3e8c8d05f14dcea3e82f904be0bf401481b5036e01829b7d1af0ae14dae1f2904aa6d323540505367a0a20ff47445361821e11e29afc22728714d769ae80a0a58f089c28e519d84fe4b1c142517da2fa46746f845e181ee17829aec0850452168a9adc0a502094d568bb8a66a2db08b48b651e1a0d20ff47475017a0ba0f948344ebba3c24144a56904c93c3292c44684a1149d2236446901713e20c0c4f04a4f949e3aea82fd05f0ca2418a9a9c0991b3149ee22d848124f54d2e1f4905c8eff37dc09c8f0e85930b243bf90faa64f53949935343a40240f299dc3ab1c21146e2ac841e83e307c428d5339836206fc0a55145835e451299bc36f00c14cb62e48574a64f4efc1bc937d0ac20ad2992d2110a394c3e9708472a5534b8413e522d8c7e0ac25cec59b0b3e2332304cbb109362e72301c60909f6180a397c72f01d5459e8b393629fff043c7ff4d559aaa3a528c0d1cb077145f61d083871be5405634d8dfc9abf357c80a4af195e252ac82651558cf2105a80dc8dd04ce1424a1d4ff79cd205fc7744ebba5522c541838b4e903745f440d852b1d7512be83b8f251fee3a9c257901a9037206c1f38e78895f01dc25750aba24e08ea75dd18124591d668aa82ff85fe1d625c3c43b170d239e295854f11cd0f661ec8ebb21554c0e2c88b80a5ff00dca3b52fd967e134c52a52f98a6a43ba972c4eb1cc52c763848d4694df) (ReplayFast.packedGroup 6 0x6442294128f8f4d7c201475d862e1c043599375246a19fc8e48473089221448ba43c185aa0f02202c43b08522e321e0c3c1084201c43ae82a5046208d42a085b7080a48440d584f0880b0b5c165875d078201c42f582a5046208d411b83170f8e101498782828f8f1504a1d84210bd6169427881af0836262431ec97727491186213895c87830b541e044038032011459143c185ae1184152875d04264cd40388317046e08c42f5840506a615042db8593046a083c1e08c8d06de4dca1e0c3530a82169415c83c1080510161a98469080a1b448b28b3709151016277914f075a53e2201c3831506245c1d6812687830c5c526888d149e2454a1f8b070b9e1f1c586880d014e1ca43ca80bb080a100c1ac863d01320f0452b446180e215043ae85b7046208d42309345224645d41358472820b04149b881cb134104164e989cd13ca279c08289c893a7274c503810514212736a3094890f3616e43bb89cd248e2802082c0a7020929064948919061224424dbc9b71342496c4f84461846a118414182cb261d245e78e8e0702722902230c2d708c1225e5a193a114bd1f1e4b3892d112e25fa230c07108d215043ae85b72a4e03ec1a98b2f0bd60a9411a8237062e169415c80f116f6245c69240f1888a245c0788d3f271503c6078846109362e842638b9288c31f1c4d684cb143103c64d4849b08c24bf4a6680f10b762b024d4c7c709a626a248bca4d111a293c48a891709362c1c59f8a5524b62ab2541c283165e0b2c133475d854a1c0411a80710d6648d436c83b3075a083c68d46978d2e52242dc85bb13711a5e50889d313824d6c49242a5846e0a9411a892e8aef15048a685768987070c373841a854b1a5c21b82d700e22a0c11a8c130d2e08c423982830bf2038438285410b6e0a949708845242246543ae92710946130a541c2d700e21a5c2a08357003216cc11a8c130506113c11882370b4a224423993e10bf2084c15c820f05aa0b2c58f884522ea458ca11938727162a0c25190131245304e0388697170f15048a64a53874a0e9c705469785ae294a0acca5f0d2e0562529ca530e0a01c42a085b7046a2e1c14182a5195e084c597943b0bd608c4609930f065a1644323847309020eea609c593075a24d40db81bd03860bf42c892e11f812e1e5298213165e01c42a085b7287617ac118823508d2549c0228317020e09ac08680fb2246240c5bd847513c24f1c3ae42a5865e0a942c84a53862e01c42a085b30426294c37f8f6a95072a0c26784c125b2522452b4a53846a2134109831700e20b2c529842108ea0eec1b48b8718260a0a5c3c54108d24602529c2cb046a22444268213041e16cc18b80710a82294c1418b870776304e23985b3046208d42a093e101c24b841b891c906a632325c3c3ad0ace4f842394a5385aa08d4448884d0426083c18b80710a82169415c846904d604345c392e727d20dc47ff91cf276226ec2dd8b07289e517a520cf891c0e42646098fce82b3296c5298a5502b229029aacce70141035e06b935514c612544d153c7a12a194484c4935926a113a5bdc0ab0cf2106a4bbc97709362dec21d842917152dee4ca842712f925de4bb843b08522dea4bbc985084e25da9d2c7c7121e134c4d64b438992134c5a1472f82721cba9d0c4c714ad4a0694085b6a6eb1c049f5524d89a6268a21bd375086d458e8b1924c94eb24ec52e8a8d0a2629d2481c317075a240c225538b951a4b645838a5ca60f24e44b18309132d304e29a8cc092ab44dc06f4935875a304a370c6e1060d245e48b849b126a257c1818954922f245c48c830312214b9e4268567170d25ee18b8b2f25be455423a417da7ce05f47ce85271f31108e2198423086a25ea95cc181188926a626389a8a48702ac20e52418bba487e97381f6a3731aa49d050b188de42c42324a6f9e2e04e47004989911a29345278a6f093610bc4c449139226249448891f3123146ae380920d0cfe06c4469518184d62e1a806c1b1229d2ea61818a9e959f06349c549c389922ea24ddd00d159e26ec4e14acfa01a50cc5675177849a1b928b1c183030a39328a9c6f317a943de35286a911b542c6a188478a107004c9008cde8e5f1cbc0364f399e3a3be47808f390eae3d0221bd0f7087610dc4b7501981c2490a2e7c6f30b9d26ee24984a11375404e4df89ab2482287a57bc1df033246ac8a948c5918a0ef2575c033007a3672523caeb15ee0c0c5235011965e32bc29f84852876107a7d1c09d1a73027c01440f3813a027c07948598d4a1aa4309941c8bc307fc04a85e081e70774079885899e3479460ed137195511d669c8474970f0d142a885fa8f8f282c49489f10a26289a273c3bd0f8e0ee2257c91f013225e21ccc3a1072a4062038c235046e24bc0384119873204641cf83ab1c2904661cc90b5074238ba038c2d702322cbc6578235046201c410984af2822008411b84e704da09e48c78485008e448c52784a3111a0784a1a44e7823208d41188071042612bc2739410948702644d3c999061225924bcc4a3092e269a48fc4a3092e247a273c4e729621b8644684a3149d12be3708071023208c411a84af077a48e4183897904da4f3a4bcc071095e48e41de86e102320c1c118823509cf11e413593ce860f139c8b18307243d206e4ad83091261142e0e98a42895f)))) (q (q (ReplayFast.packedGroup 6 0x66c12581490b4a0c5c0ff8211041a32ac04a8a89003e016c2448421120611140b582670b220bf4375814f065e056467f8a19020a24420acc19b02920e04085815926e21a5c59b849b14f90e060a49407122e3562197c14912961164322923d1ab226ca10ec88700c2119c1a9918f0bd611b413e819b0292150418b8d0504b6087419783af04221ec415a86d109de25ec273432fa26e0cbc030918f2a4e50ec657819b0bde05242d28317042a07fc15485f3040e4a6437583810842111446388fb149e2934201888d122a48f424d8b071559231e222819b0292231c49686571c1604fc4d4438187762dec1c0492d8842111449648c78292293c5268403111a10ec16088c71ab12c2638e800d00d923ee67f89a8919708441de43459612188c584853f046e0e0c96f834504223e546a68c19240207d47ec87490e3a33cc4658d8c868b2c24591823704620d12385c54f16210d1629f92df231e32bc1c18215068a0a1c682892f1f2a3534900870b0cae293c47d8e00966f4b64a4489a109362952591c61f16112c4629594270ae523ee9e9813f11f52c260308b018b0219aa577c23700f5295e52b8b008f8f133c3e3485983de2162179c08b05e517062e0942287131c0c1c44ac78d124d7a560c1f3185d2a5e0de8dd491430c9c450483b95fa376a39ec33f0e791aae36f883a8d4f1aac35345f383e617ca420c4411081098e8aa841904c602aa22ec45d221d2a2610a8cab07752a1629c8a838af6147253ac3b10919295e1608aee94872a5c5594a418da64a5a518c1b5037a5022085ca19030a060c72140f9821603e40144a199e0e0604743403583be00d2500c21d0565274e09d813f1b5527360ff821480c30b3403049c393a210e44a54061850a043403040ef9ebe3ce401d92a10e921ccc07780c9018e40b24dbc4212471267e3689324931f2a242648ba692cf112c20fc3b1083d2566a1e86550cae439a4a7c1d927a924f69a18f709227133c2608a84854b026490440919f7642d203dd2df07b1018604882a5050a09fc06a831700c232bc5978d21046208dc03d8541008a17ac23485b728764a04083859312062dec23a816b04b2139e4f08d2482d7099c323947d191a0dbc5c1407b8122018411b8231054a0a14489827f021e2cbc6908705195e0c5c0b593bf042a15fc98192df055611bc8ba8d3b00f6112c1ec416b821e2cbc06a831704224734154893d1ffe16440b584e6927b0c5c1dc93ff0779244e04880610e0a08c41528b2f1a4232bc142827f01aa0c5c1339345021e11bc8ba8345195e08542bf93031d3a12049b9434584224734106406181220a94142827f01aa0c5c030804508d2041c11b8345112221342d291c90d661bac46b893d042a07fc65583bb090e1084489493d862e0ecc1d7924308ea50bc7b0491393764ec491e824891af2744267899c80c30244152831700c20d16a0f88d70689018604882a5050a043c11885b50b6609fc06a8317239211bc97093e1235a32340da81b706e2082c030463f8c7e1cda463d23d013228ba407c2b1055e12f6368944281230b34048828483770ee41de84450701024616693f51226169418b827f097a1bac36881bb042a08c411b81ff118e0964980880f09e20ef40d581af0bd602447ff480f884211144078a4f125b29d44c78ac701323a1c6c591f509a604fc4f8480f9a3a100c526888d122a48f42e7880f0f42505c8db48c783fe1bac16693f512262cbc2d2919d195643e49a283bb0662108422288c71a3a29d44c78ac7013247d444b48c7918e501ca1f894f158e245c05d8727112e1e7419d899d08b2134c4cf4917948619149c548c7912e231c6aa83e720bd231e4a58459247a4c4a322c94b013226720ddc4bd0da20b344898b2f195e0c5c2bf8b8125be165c322930103760ecc2788fff035606bc11b809083774c0413f88c709e206b40dd48c78afe0c5c1d89253021e11bc69d91748c8b1b3c18b919d242206ac278821107660ec49b0937289f308449df44bd859a09fc06a8913165e34846578317229e13bc0d581af088a12f410a8231046e13e408786450be60aa435c835101220ee493d88c48c8b467410692111622473225ecb2f195e0c5c2bf8b81260619cc1d992df118e164c25e901b0c8a45d42374913859a09fc14280d50b6a16cc380920d0d6606b436c87372391235e2bd82090429206e1b392768f8f134c4e1475da29a066a166c2cd046a08dc497450b860e2934220840392ce24b44ac830312790b3616b82cc87830f9c70242cd80e20f042a0835700324534152823505061d742db8b2f0b26100c16691950f8d100e16582a500e2150411a83c1229a0d5c00c82830eba17ac2db8593046250ec6578b2f122e479c00a82b9080648440db850b0842243420d837c8a17169440d850b1226263c4db88d71766131c5d549b7a87e072c4d7498f927626544a391f312c9244e2518913131e289c2638a188a174f8c926850b12bb131c5b2450b89a6142a40dc5a51035253e983894f128e074c4b2481b903625744db9407287e2c2446bc99f0dde273452e88d715652736a4484d30b7628f24dbc98f0946269e51389ad061227b24c7c4a30ada1bcc4db85cd26e24b6a4aeca410946269c49d481ba4c24f8c4c786ed10364934285830911ae2aaa285ca510a1628c248bc2cb0506) (ReplayFast.packedGroup 6 0x37b41ce90230a7a0ebc89783dd1d0910468078cd91bda0e74811853d075e44bc1ab8e85003610448f9439da2c23f0c0278f6f1e0a476c8198537073a47448f3500fa04e3dbc782803b23b640cc8b08fc30426403c6f6813707221c6638c88b6a3cf084c80751dba3ce40ec8ed83f72045476e8ed9027056e40ac8f383e52075476e8fd8e8523a640e48ed87410e12491c8f78f04a48f03948fd8e85243f08cc14151fba3ce47ce1fe903aa3df45847e18469206a0e4c44951e7a3b61d048f78ded046e3a148f3844907fe47cc81382b707ce40aa8f9d1611f861c241ca8d46a3cf3dbc1d683b3204e479c81c51efa3de08dc74251ef87f2408a8f5c3a119e5476e7b791db1d0a00dc0fa51dba3b640e47b791d3256e408a8edc58d1edd45866f6821120723dbc8ed91e7204e083c17691e5201e03bc8b0903aa3cf4bec3a087090b9646a424d92cca3b7083c74291b7846609fa45fc52b117e35fa8d4c52b072e46060288ddea2c30bb48c080b522c240ca8c0cf6f042240e497d87490e3a4f0481382ed23ca0e0c09f806ea2c3479447b83ad20560f848114c3d816a30f28aac1390742207a899d13301d544d611785a298ab315443c51318772101c1de484f8042213c5c2512da97e264611b8321125d15dea5f80ef0aed2406260890124962642889c92313d626fc92e8a1e883f107c20d46e5884211d41b386e4a21b4f7434b910c823b0474889486b8da221aa2bbcb9b0aed443e37b86588d1b14c43464f25a9c20fdc1f28f24a19f45c40468194a17f16e48674871a3b6195c32a8fb485570aaca2941098212011a231d0bf08c5210605285bb1081118e222836708c621c420e50f985822472867c0a703a2109c1609417218752243cf87290f2a4e6405d50bf888a0d9c36986df2771041608283bca0bf0ec489d501b8b12088a809c61f25794026757869d1d2d1e1e3c391ea9a9351241a34c1f9a924c8c60f4ffb8a6a487a7ecc53503ee3f063a388030c0a4acc2ed902c9f430fe46054b399672132452a4f9587da0f8486146b58da61ad2545d2c31515319629c8c65263133262ac83b11991210e22d8843229e1b649e84ddf80624a3205cc213046e02e253ec373091929c61d08f9481730b3405c80708b2f126453f40b981de14fc13c826d04ee187c233875d0c4602e21e0cf5514d902e60778421057216dc96f85972246549c16a86e101723e841e08e450272362a1e0c89702720f0244bc3e71e3502e644b8a710f3e1ca453e84a31bbe4704702893b07ce02e26efc3ab02723c7a53eca7d075636ec6d18cbd1bbd25b64b68931099625d2071c1b701c53eee194832515d93e864d184d313fd3e561c38e1e9c473e541c983ab1c4534ee5188d3b1b8d3e661a980469f2b433c1ca8e389ed747ec8f792169ec301147834f5f8a820eec8a64f5589a6131c5324f3993460c244f14f078a7a0d5a773c5bb291d3aae5cd80709d3b15040384e9b8faa386a6edcdc702723b9a61ec5c9187937569458dae9a7f0eac1ca90cc9a770e547d0498f94d6298c24d89a29227244c4c74d2182723ba268dc7b1027222ca102c54f0409191e6c383fd1bd517c624085610be2191a617c22904751ac636986db0d611b06360865898273e1c1ed8f8e975f1a045d5c7010d612e861d0839f1b8d2e4ea3c8f968f6345843d84b8d9d960ff48754b7b96ea2cb415e8afe8c1740243054b4383de017c0144685a2461a1259fc119258649f259bc0c723512c8e6de83ab1f312c465e58bf325622f02583ce9b26f12ab65568eab07ee3b32556c3fd07f242f2545d1e50429273e29389ce950f2a147d9852d1f692a1629585270a4a3eda44fc589113d29f674f83e721191a16342851c94630eac1c98dbe94333d547ac83e91ca9279687d933f25f1273e32885fe81b3071406c82f29367031c89a49a9a25a0eac1ca908685c32dac5cc8497175d075617081d492c30b844d481d112c1038e0de80e301552056205808d102926a617081d513d5262631589ce92f70fb46cc492d83a20f1a48bd1311c3123ee7a483fb1c9d208e411907a918f04348fb4823a17e407c7fd887d21791f1e70c83e51c251ec670c8e1307d2363234bc02308be459231ed3af1cd507560ec81d4897323ac25c45f3a6e226822c8d46f13c9139e0c0899c81df08d407744c38abe08321c0c6d1288d0d164118e7c865f1f1c5438a8b098e2a0205bc1d7250602da0a0c1430082050407f9368843b1944588416b935649ac4d74159a4aa2a442678bb0820b22a41db40f186d2480a077c10500e20b3410982b9046e08c416b82cb05aa09b4311846d0a820c5c2f5918f2876448c1a98467125e03c41dd80ef02b228c41b3848b2a6611d20accb2f195e1694323812702b213c40d7841b0c79056694c84c308e9049e526843b080503be8b180ee81e3119c18b85410bd632bc5978c17125e0d4c2d28421075a056432380f1024d05665188488824f1504a1d85eb2532070c49a4105868a0c5c443806108da09f42f781050b6621645428214820b08dc1a28231110e0184236827d0bde066c0a485410b4a0c5c2f5918f06a6164c10e8105042a0ebc3d8937304c6099c09381591ec2262467f93a482b3066c4a58459133a10ec8b14105846208dc1a2821d110e0184236827d0bde463c233859306a61504a1d8caf0bd6)) (q (ReplayFast.packedGroup 6 0x1da42ee8d52848f16ec1234829863a08ea360c6bb0d8119de29c914d042652ca327d14d050918a616b866a8ae715341c985728baf0ff42d8ce670b620fc476243d18a62227a044c08901560f422d8c2210b62393c15b8eb50bae11b4767853108d23b2c34d85db28e6204440c87c90e96115c00290fa8baf11f42348eca8b6300ec11082b71d6a14c42d286291d9e1fac3a087470e8a1c2440187ff0d3620a4301850109fe17642eb864f0b620adc75a8421186230d489585b91b2e0d86028839506c118a62338b8d019211f46cb8139038213042678455267a03a230dc03b0fd64b2458487488a330a1c106422187ca0882034d2c9001a01a2110c22107fa3af2110c22107ee42b2110c2211e763e9423490d708da436c713869b0c3508867d283f121a608840b9803b0c52436c94f8467075a435c71390c5019204e428c46298fd61d2439980eb0272389a110c2211f4914660e0847d01d2130499e84548443389c09c83f121a6258494f90db0a62010c6a08d45014201cc04187eb20021d043a487470e8a16243aa873310061ffc111822101d6134c41485b10c0619dc31486f30a3125862988383075a431409c91808fa31d1c40187490076176c3e88d22929f0c4c64648ef8042409a34bc03323d5190600c869683830e540e042e78e020b9a179c64114f9059e0b3917883ab258427481d4815f015c05740dd81ba0bca450c18d0a1a23ba0edc1db129d0b960df8a9684c70b9445041f383e6098a500d3f114012b3e0208ace9ca7026c8084c8d804232326efc53524811d76897875c8ea34fec35b468b8ea2351a0b7c16f0d1650e25abc43b08522d5a6d8c7030cda23f47604be585960d225b6c3290dda18b436642db85b619aa541c57f15050e4637986ef16e907260e481cb039a24621c7c38f20ae0e446fd438f871e0ea46f9437d891612242b0837c8dfb04e466c46f593f2246c22189fa81af060406b45558dea2db437e8b2a8823466490e85a287c7104479683e307ee3d321f1d03b1b623bac2aa84111e5a14dc01f8be521f61d0438480ef08223cb4224821107fe0f8c7798f370716351a5f2cdb11dd6104479688b11e950f8e2088f2d080e0f8c79f45559e8e1044796823707de394a208c411042610446d88555075e3cdc02883831e2a04fc775904717ca377a823d03b082215541d78f371b623bac02883b31e8e0e0c05a914691f3456c41e455598ea3d34208938507fa394a208cdb11e9615547a68411057223e2208c4111e2940ce0288397227a202a2aacf4b1dd6420c72984111e2a411c09f85c90aaa40cc7a350f78cae04fc41a50839e964b74208c20f08223baa823cf4b1e2a05243358657027e289281dc2371ca5350e02880311bbe43ec2e58741093653ea2d6c13f1bbd104677984111a8616b472988b11e5a0eb415b8b9b1e7e0f947a645ad9de6350c20885ad1e9a40cc1fd8f2ca0670adc1f48f3e9a87153c027803103f61d043848f370aaa0e5c2e5849b06c516b677984110a5616b264fc3a90a5600c402793ed1a8607ea208cf4707523bcc0278c9f0822394a64fcf471de6153c11b8f4d193e44526a1c7430876477a63ac2cd11f308d414245ad8b5a4bc479645ad806243ec3a4871d0b5a33cc1668f148b5b150463a838307560e541ab8f4b1e6e005400d855925864ddc98c86390b5a23e49814cf999f2134c2668a6699f3498c5b74bd38ff2200c4e74bab8bba1a7c819451ba7de146c2c142af82520aba36ec4cd26c917fe9a685fe8bf711b4a14450d8126143466f810d046617ec049850d08ee004c81d86dd065a1b8c11b8bab256e1d243d5930d04fe4fcc10992c517a62934527856d1a85334636b81b109e917ee81d850d0026024c66f823704664adc3a388030bf6113c332c383240117ee0098cdf08ee0fac6b08cd11ab633e434e887e8a1b06c436b85fb09ea143481d86dd037211a408684bb0dba1b5c07786af065d17ee37381c30dae06c48a7810d261a24d2286c6d70362453c2fd850d037e1b8c234848b05aa037a2fdc50d20761b5c37182130cc9143681d92bd012a07fc10a853d037e06c40a591d30dae13d481d86dd0dce070c0dc86e308d2122c25d80df0a1a15ec1d7841d22e2420c2fd90470a39420e81d86dd0dae09bc08686b3065d411e36e86e7046e44d281dd03b08d606c436b914f037e1b8c24582792672404e80980dea077024c1c1846d210540e69d490470d36411281ac6ef0df60c325cec53f21ed03ce18b80f28aab36c48d48f3683e32e740f8840d0aa940ce29986068b170a242c542ab838a0bf415586e8a05709f4811c46d04fd29165229022a04f28348d65023a0d24d2c747500f84de0ac27e1cc7311d93dbe37d8325057a18b495188788ccf0c2c3334f058126085c11d4e85a796121a6f6c2dd0499018e0068063256933662988cc087bb0bb48f242e9830603aa12ac2e904a90e767b791611f86476c819839d207237b41d4804f07ba3a14208c0b527d90f767b791db20660e7481c91611f86153c6f6823725f640ec3a1870d22290e761ce8411204d0e768b08fc31bda013c7b78031073a476c819839107ba408c66c806b0e2e1c244498469206933666f691db206602d4742823707e240ea208c41107ba408a208c39d0a7a0ebc8a643dda3b60fac819439da3b640cc80784112056) (q (ReplayFast.packedGroup 6 0xcb41fb8f2086834b34982849b25ad0cb61968f1f1db6368c97d87490f5608dc72280ef06820e5c1f98f1c872f3c7c76d8da325f61d04384844907fe4cac78c82b7112d0d0619e8f16865b0cb478b823707f23912196c0ef173639141f38f1b0cee17aa0e1c61f28ad06fe010863b05f64bd49e182090c3a183c6b541b98d821a8a0d8c2211f6505e6144868a828f335c02a4145844242f206bc2e30e8e200c32980958d36180a035c65307c5004e0a2882702f2035c009846d188a349c0a28c93178201ac5fe92b9012a013c44e406b802601ac94f40d782f2004c0358543225e070c5db8179002606c423681b9032a1b8c0df84670916070c36b81b1229e01ac0df8bbd028e035a0e1c179012a09b4009806b08da05140df86d703621b8c233914f0916051c06f8649064631ac09c81c311590c8e01883ab28ed05e60bc839707aa2fcc19685671af60c8c2c48587198609346a74323828a35dc97d87430e1a1d2438e80950a9e0cb488a850d187e0fa46a78323049a330a191c095068205146bb8031009e148c11f823d1ac24bec3a0876d26521c2400983231a9e0adc699833f23524f0499587070226074439c450d812a013c0a28d770a1a30c41f143d5872e0d040bc814507aa2fac01885671ae243ec3a38803028a1a6c1fe887f1866335428692e308e50f560bc83d50be62edc2b383fd17dd17ce1cb80950b23153c1d585f287ab02542a783970b220f542f9c65111750f562868095177a19441ea4591872e14345e28341075619445de90fb0fa22f9c9718b10872f0514035801319262f042c88b9b192e17cc1d483971916320c15b83e5190d17ce2868c45028a324c04a87fb193516465fe81790ace3b022b8c3ab0ff5159e03594df00250d060a2852b199d070e06380c919a505e60bc86d7201905e600980450086051403581bf036206e40a3917f032a05e40cbd38724e64c844d541798026010c0a2917f0dc606fc0d88045028e01ac06f848b08b606e40ca8197086e113c0bc4197828a30fc6198651122505b629a861a828b084c0b68013028a4b8c2338280828b06fc0d8816d028a01ac36b86e3229e122c809416d802614f48a6806b82da084c009806b03862f041a08c8b0a1a06c40dc8c930cde325c1198567032e0b420b6c1c300d614341c18013012a209c1d788e91782320c0278bcf00da1c5c384876d1126015464792e302d9138e52b85911411070e2718341002615c45f181c30dce0ebc37e457180d60d042b885f3046e356a2f9c0130362138c035850d037e051c2f986e3075e123404a85812762013c1c1843b228d15c6271806b0a1a0e0c04a8cd9027e04e462644e3868219bc035850d070602545e281f50e861c34271854f0a5615c43b88be30b922fba3b8c66f07060254271854f00d614345e281f50e861c3429585710e921c7402787710b9220fc6374771812a013c035850d06820e0c41f8c6289c70e0c337806b0a1a138c04a466f846e01ae077834100d630943b88095187219bc619854f222a1ff43a592fb17f919be0358771070602541098c0b027e33645fe406b8ee202540278383005a03bc49a8213178e02d4035871f0cde1ff43a18bcb1ae2475c6494bcb812a013c2a793ed222a325a5e3c771068224d410980ef012a0e0c6ad8d571916149497f8cc10ca204e46b0827918c524d63b8834101de025402785f30706004c0df86e703861b8c41383af0b0210742469339049211d475e8d5b19ca14c42d6477186822f8c5db80ef07ea2fba37ec41d08ea17ce1a08cd08acf02542a78525222a1ff43a581f707b6321a1a0c6d70362453c1a0447788fa1dc21a0c477063a0d0223bc01306a20d0404a81ff0dce1b8c1d683b30ace06e418b844b11f20c6c197434181de004c1d683b3070602540ff821500260cb437381c30dae06c41a084770a1a08ec126914f126911de04a847709c735c45f586fd18d511de5e280950a9e07ec22887410e921c2438e84770936452c5ec84e318b111de5e280950a9e1144328852b19822ef45f9826d197a2f2a1a0c0951782013c1a08c45179e04e441f8d2725d10d066498c970a4a02542a7801304d611b463c8c9b2232194464d8bf31a8634ca128c1c9287e17ca0b6c09518f20a2463e40139d960d04118801302da01c411b8fa082db3a84656801302da33f4649803f21f61d043b4825107f211da128ccbf0572025466a8ceb05120b7c280825082db3a8415c8cad00262f1c23b816d04fd2f1e04a80390ef31de41cf8c60904f273404a434180260d0460f816d9c4e05b21a0cea100260254779847719be209c01f850d1866301c61c8c3f0476153c2ee821706822f1a779c013183f0cb404994b9049a307a750cecb1d423bcc0b68477042609fa779c3f900253bae32a86029d97004c7658537007e43ec3a487ab1dd63a841fd801302da30fc9688bb69dd7004c7659201046a0e845f74ecb9d422ff411a8ec187fa325a75ed3fd19153a860498e278a1a209a397c02f0e5d1dc63b892ca9a83234c3364d239e6a060475b44f589ea0cba20cc0ab083132364cf916496132c2479081851ca12276017813911391fee0278c310ca21fea618c3ab107d1fee3fd88f4971b0ff47574b098306060475048019002180a54bcea902fe41e24b0c1cd1ad90bde2ee914282cf059c17b489f8eaa) (ReplayFast.packedGroup 6 0x176ca8787c90d3620444e78c7718691eee3ec883700ee2a3c3ef874b043606740fc92fb0f760adc64483e519311eee03b8a8f0fbe1d2c97d87bb190920de03b87d90f762f6c10d819d03f20adc5ef83e517e11f663ec819d0436474c0fc8d7318da0f946a282b71a5a1f9e5f6856f89ba136409c83950ade2c323ecc19d0436474c0fc80770fce20dc3ec8d73192a543c3e9874b23091f6610d819d23a61f9c41b80772a1e1f2c3ec8a8f89ba1364547483780ee176c0fc8bed17e21944a8787c910221b523f3c21b0fce1c242348836961b137c26e94f6906f067410d91d303f213745f48d691ace4b3469482b707ca34f23f3c21b033a474c3a0824117d2359c97d8c90848311a410dc21b04824bc40fc87cc8fc30fdc638421b9212305403b81f91a320f94683869b09b6136410d84d502e64c3423c421b80ee07e468c82410fce1d2c10d424184822f5a3e6c3f7193109060fc83f717e1086e8c28c80843300cc01e8bbe833b07e410d819d07ee0a6a0cec1f9043601dc484824104320a7c34d819d0a7a099441b8298833b44bc0ce829904ca1a6c41b419d8706137c26e84d9075e0a640ce81392a190866484824103f2086c03b869b09b6136423481e52a1e0f943e682190fc2021426a817323ed20de32884dd09b20eac25287db0fb21fe44098836921324240fc8acf87fa086a547c65107561292538c53d0ab6160a52bd2690da2210a519c1df26fe1b3c8a744bd891212f4243490987fa24224f2d1d71901261626f84dd228124260fc890917e11eee26e84d907261eea484c1f907f234644848d2f00ee137c26e84d9072a01441af87b50fb612942538651027235cc63b8c70921307e41fc8d19056e22c61f38d4a902f116c5a941fd83fa32023fbd2fb19011f461d683b11a251eee3288b7d19451e9e03e8d068e1f0f9c5ef453382720ba2259c5331212205c3d384ff0fed0d864cf9268866314d43e841f9846a08c4077823700ee0cc41b0854106ae00ac2598c052a3e07e461044b389660f9c64444b380ee136c26c83e719ee1fa434f81850e921f9426a4361846212cc6408c15006e0d82259c2350e1e1eec0c283df18410cc611a80ef046e01dc19884b30892101c11a870f0f76061460a951f18360e1c900470f8e1e1eee67a83f918211c3e26d84d90d3e13543f3874b0e1e2ffc1fc8c808e1f163c95b8c14896709041fc829a866308dc03b80d309b613642a08357229a00ac1988cfb22c61a7c26a82430fd21d2c3f343318a820d5c00b8331089e54742f543619976341c0fcc7bb0fd1073e381887a80ef26146be94fd193a01dc6628985046235f203bc3e71aa22fd452b89851afa073c03b85390a8231246bc90a9146634d203bc07703ce0f9c6a88bf506c2347c2598d3513ca1ee43a581f889672fd452b89851afa073c94a8407003a44ec4588d7886c30f9c6a88bf5005a295c4c28d7d039e137c26e84d929be2e1c15b801700360f8c69a8331265e0cfc028870f1ade12cc47c854702720d841ca856e8e1f53fc064870e94af26140778d7c8f771eec03e4a3398ba328a4c2cc9d130a0fdc68f49e589be1374028838b06bd26165fa80310a622614620920f039e474c6bc84df0e124cac69a82b707ca35424c2cbf509be13744c28d3500a2475c3a08709072a0d7a4c2c1cf056e0fa46a849798d42060c26a493581de089c11d48eda13a4e3480248e59b0636f41fd8dc88c3318644268a8e81b3016c10380d891bb1a6c43f48db9ef239641fa8f7e91ab3dcc1fd8f7e876b49145c941dd83ae531a08fcfe300d903fe07f839f14e103fe07f83950726385a07fd33b214903ce07f83b5023e46540ee831b01e6064a258c6f709622582469cd49133523364bc898e83f707ec4f248ad8756399a44ec971132a125c4c242eb82aa0baa2cbc597135d225e7338b9f1f19004e0098d408557004c15541f1802607c2424c0131f8520ce0098b9c904f004c476481580263a123fdc01318c9050600981408f33004c40a40d9802603623c7c01326d11e360098ace8ee3004c8dc4059802601622ccc0130b31036e00980da8e73004c5bf46a780261a9a38bc0130f3117a600985e88abb004c2ae470780262392068c01301a11bf600988dc8dd3004c46d46e7802623522fac0130be91b8e00988d28cbb004c32e46d780262332360c0130dd1071600981c48d4703bc11d464387564eda1c7c38f0c8519be81e8f7125e237ba329c1d1240d18be0eb85b9014e430c43c461d9f1e480483e45b79d3a16da291c52b0a45183e0ef91bd244a34e40cd45f383c218ba2c3c31b125d159e16b8313037d0de620383788a1b029c0528a3317522c32001c2df0a621a842c4830f0f1a1e443aa87470446000c87d450780761e3a1cbc397072a0e1c7004397a0ea0e84701432d8a0e3c7c10885071e3e0e5c78b850d23a63c741968f211db614c47768da30062013c9c2884907063c6487d88330e821c242148d468a1b391419683fd1e41141e76d83971e2e0cb47908da30a1a3c742838e4523ae0fa43a085671e361c2415b90331e31141e2868f1d1db6368c018832d1e420e5c78b81fb0e82159c384912f0a0e0f9478d82b722be319c78c45678e861c343a4871d0e821c2476d8da300620cb47908531072e3c5c1d683411e31143619683f11e410f5632883e2872f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b020cec6730a764c640ce851c86cb0d945f8836506e60bca1bcc2f306ca03bc5f883738fb215bc63842f386ca0654179436583f2065403b83f706bf343c5eb846b0ade315a179c0bf046e35a2132c0770a8644bc05f41f980ee0654236846718d215bc5f44195832a07e413282f318ae15bc5eb42f383f21f2c3b580bf00ee150c17991d3225e0e0c12042f383f2099414f856f053109963e5876b032a01dc23687e3072a2f5a0fcc19509be136c26e94ff0b261154229800d09fe0d943da87db04ca0e4c0fc80bf18ae0a7c8e98c6c84cb02fc03b84dd09b212940fc8c57053e312c8e98c6d0cae1fda0fcc07708da09cc665419589be136c26e838703f211542298005032907e626f84dd0f961c443b587a906ba0d7c27b923a832b003427d8ce906bd0536388859281a7210c3688194817f02fc1fc81f8817f0bcc03b814d01a60e0c23681f909b2119c25780bf029209941b980df226e0de44e88cec86f30eac1c98bdb056e1c3a1b9c0d3029a01dc23680bf029207e417984af08ce0dcc1bc913706fa0eac5df84e717a10df663684e719d90dce069814d00ee11b405f814903f20bcc257846709b613748ea81fd26f61b44245837d172a2e5c67640bf83f2034c0a682f306e602fc132c2990756099205fc07708ce11b41bc83c50da2453c0d680bf09110f1603b8487017f0adc13b83e7017d0de61c1837d17da0e541f38d2d06f235121bec38307560e4c5ed83790e1d0dce03b814d08da07e426e84d906e60f1426a4373829a01dc2a180d307060d5c00d801508ce11b40fc83730db2267c1be84b9078b09dc0cd437d897612dc0da83c506f912e626d84d909ae2a021b9c4af029a01dc2a180d307060d5c00d801708ce136c26c91970916121c0da8373174e128c50b4373897612e41b9868289af02644c544af8c3e01da179c077029a034c1c182f31e0e006c257865f0cb618342cc830a895f034c1c1814d03f20bcc783801b002e01dc2a1846709ae11b426e8acf056e084c2c18079102a05241e980df146646ac2578ba309a629fa26bc5950bd6167441940bf89b602fa179c2f300ee053423681f909b6119c1f380bf98be33dc64480bf1a790bce0fc83fd046a22c20a6c0d303f2135c68982f3029a17a411a8d188bd317a418b86608bd3084465485591a0626142f487b88cc301dc29d83830b06198432f865b0b322cf20a6c077070600840a687bc8bd31d2c4f2414d8a7616543dd92df0cbe053435286e289af034c1d58bd6832b1b3c26b40d383f2034c418819489ab29ec04c8982832b13540fc84db09ba13640ca8b5916b625ac04c8a6303fb0594988419589aa034c62b85e903f201dc26f84db09ba06540c08a6114ca220c1f383fd1a0e34641e2853f25be1aa433f8738832b034c2f481f909be13640fe81950d962d520cac0d30bd213540fc84df09b6077c0ca816516a61b2e20382f387ce341a0fec0d309aa07e403b84df09b607f49a381df032a06dc0b28b531ca61ef20fec0d31a0613549bd81f900ee137c26d84d916c62d544718a7902ca0bcc29f853b03f90bce179883c81a717a426a807709be136c26e84d90a861dc436587d101a62d8c5aa8b5b11c629e40b2883d0cf206541b9924e81a74dec03b83ad01a51f463b8937b09be136c26e81df032a05943e883ad088a475494d8b768fa301dc26d84dd16b2119c8f691d48d971dc49bd807709b6137415b86cb03be06548b78165088a23645ac46cb8ee20adc9bd807701a723640cd830103f2034c36584dd09b20ff45cc8983299a2cea3b8c07703f21dc41d683b308ce1f445df8bdb17d2541c12047d18fa215bc41bd50b1a511f46016807709b6137462d8c6d18d2336c3e884fb189643dc3fbc26d189d1dc603b854306ae119c00d877103022efc6348185065a1f441388c4a8fa3137c26d80cf18fe316c15b83e718bd1dc603b854309be136c26e84d914c2299c5318a6514ae0dcc15b8c168bd313542f4829a83cb079414c45e985320a7c03b81e5aa16119c0f244d580ee17a40fc807708da1f443de80770a7e135423683e71a0e101c96f93f70ee11f460fc84d5106e01dc2368bd70fee1f4241bc07708da1d043d788371a0e1ef420380770a7e4a5496f934908d6473a418c0ef0f7b0ff468c44d580ee13543d9c46d1a05135603b84d50bd311b414d44d580ee20c426a853b0fc61ee43a587bd1a321ecc68392df0d4a1ab435480210dc644a4242942f081217a23f1cb0d17ad1ef641889e489ab20c426a81fd83fa346226ac8311a26328c3da87e30f66135468347b38f661ef441b44d580ee14fc26d84d925be1a3c3568cf5030a135239cc44f08924d1c204873914c507f66898ca30f721d2c29281fc906f01f41f48cbb04623462418c46d00ed09066518b0d17d907e603b81f917f209042368c14848307e45fc807709b620c4616824104e62ffc6048d75258920c60fc8bf90fb311ac03b45938bce033c98d41f983f2305426e84d907ee30ec3ec87db0b26129c038813b18191f660fc8c1507ee30ec3a3951f0a6e35fa3ddc59510662e022c9c1f9182a09061d08bb884370e7c46141f980ee119c61680c929fe1f4c39a8831177106762c986d680ef24243dd807717f207e461d821b033a0f9461082b7183615bc5dc4077921207e43dd8c3b0436067403b8241185a) (ReplayFast.packedGroup 6 0x1cb4270c76d0ed2359492b432986520c941938ae489bf26244ea86331425136e7268f2707f63d1226bcf7f1eee0fa472c42e79bfe3e0414282e709b641c48e98e9509ae474c26f888120e5136e17384db20b64bec3a087092065136e15b906304660f9c74a44d9a5921d2400684e089af0f9c83142e782ca0ecc1d6907120b604e48d48f8082cb059472182e707f23c22173c2e702ca136472142e782ca390c17384d71e22137c26d409b8136184459744df8a824b7c26ec2350ced135e17394df002e36840b28e431db24bec3a0870909ae136e1f38f0c89af368426f8f0f056e4cbc6338f0a85cf3b6426f8f0f1b42136c78483b31e2214ac1c184df1e1e0ecc1d68f111a863c2a0b2c23702ca3c241fb8f1282cb0594786823707ca3c4a0b2c4df1e1e474c78882b7010a3c2c0b283cf07fe368426e932a82cb137c78782b71e16474c7888165253e2e6c1f18f130d3619ac1c9865116ea0b9c26b416589be3c3c15b8f0b23a63c441c18da100a205941ff880b09bb1ee43a584dc82cb021426f8f0f05a205946d082b71e16474c78888eb08ce0f8c32885cb1db1137e1f98e43046e0fc478944dda5f63b6226dc38324023b6226cc3fd1e25135e22784371e1d135633191250ae500e601c8033007e360a15fc9c705820afa25ccae916290abe10382ae896f290c9898a92882b400c8cc41b98dde105440e81b90cb220b43639450882b1bbc403882b082912be293861a88ef153423b44a98ca200ec3f584510e8e13fc40192ea893325c42518924891b45bc47544538d3a200494943df88de17d4858439f87be0e841cf8e3687bf42f41d58e18878f2e8459143c59a6e3ad41ca8d9686ef0ddc6c9838d1b1d0dde1d383951d6500a62b083770c8200a21e1c41d037a12321ccc46d0d5d0e1e71e8ee907d23b821bec91f124e12644c343798732378a06cc0d907420e547914373827233ba1b2c03128d1011e04f804686bf38cc34d8e3081b336941c38da680af015c06c412183c2048219ec69903650cde70081831b490c7e79583fd1c8d0bce83690591bfa0704789429fa4fa2bf214dd45f24de1254460401f803e2db214cc01f1edd099600f892c84c7007c1e34257803e098a129c01f2271090e00f92268483007c8954239803e48a210cc01f0e7506a600f81a883f3007c38941f1803e1b320f2c01f0fe5067600f87f0832b007c3f7418d863e158a0c4cac1238903d62258d10817f15645bc80fc80ef000441f401f81ea007c01e81890742137426c8139094e1f6c3d4834f0a5e01dc05f8237193106265e18077831a062400f80f500ee137426c8537033a0a645f6819517a204ec02c86491afe54942544195832a067600f80f5074204e41214195831a084c5f6418d803e063409c80f5007a086c5e187ad0e9614a46bf418d803e03d401e84dd09b20e7c9ac821a831306545ed8195003e03d41d081390486321207ac01f032a02fc03b80f51a06150c897838317b6119c41b40f581ea2f5c07a829b003e02fc03b802f031a344c2ac8c81033a08dc0f883171a3232ec99f874103121ebc33087a6833b01dc02c829a831b03d464083ab25f6062600f813909ba13643a487dd094d03d600f80bf00ee150c0a682650706079200fc195017e01dc00f80f5053e315c62d8543029b0eb489740f5803e03d405f8083010a01dc235846d04e609ec6878d071976332c3ab8cf481eb01dc0a6846d00ee11ac687827304f2332c66e80f5017e010406785e70b261f4c3b9825305124c2c5a18ca8829b03d405f819100421e3207ac1950f6601da00fc077003e11ac07a80ef0fc103d65df83a1032a316c14f84df09ba053407a8b50829b2efc1d0801f09be136c40b819518b60a7c07ac40707be317a00fc01f18d208645df80f5074231b411c813f0426313a07ac01f177e0864634839f047203d409f8c4e81eb01dc19e87a50f92164c1368c4a80b314ec0c4401f81ea01dc02c813f003e09e412b401f80ee053429d805901ea04fc1d08241032a137426c92c50f4a1ea43d787c90fb61294324801f1a5206262ac8d2a803f065405f84df09b6137422a8453001e14041e1818919c2338c2ac83b1003e33220c4c27900ed053602c80f5027e07e403b827919d903d60fc819517da0a645ed83b1032a02fc03b831717da0a645ed8559003e33249bb8bdf07c22fc41798b2f0339007e00e801e80b307e419b83830742016414c407d862e03d202ccbe917da02fc03b8059010a020c5ef8bc900fa09cc3df814d179901660ca8bdb0ab20c5c03b853b017e010400f8cc92586417c28f8d17081e146a00fc31723ee017400f80410312063402c43378482090e26e84d926b24b1211cc4dd09b208e42534241848607e40ca84dd09b232546428c91076215645e18033074208e4252864926321f3211cc4db09ba1f5c3ed87c90f52114c27d834e83f30e7c03b81f917d22f0c96287a50f92164c1398bcc83f30e7c2948033069e1e943e4920100ee32442c9827318f506561ac819503f208e419b80ff04821c243d2835f17d20cf46b3435f8fb20cdc10c823903f20d6407f82410e121e941a785290fce31b219bc1f900ee06541af409b81361ab417980210ce5026e04d8caf03390bce41986a50dad08e603b82f30bda02fc1bc836504720084339819d0a1e155c65783370d4a)) (q (ReplayFast.packedGroup 6 0x22b41e04039807230646de802d1cb9143601c802b0ad23c1c8888c191b79137e077844e88bf512c364845f248513761fe8e9e895f41141f29040894f06bca7344919eba2802150cea31d3e149c74385fd186e396c13f824b1b1604fc1d58169006222ec9478cc10e921d1c3a182c90a96013438e87810e1a01bc16394ed03ae0a843ba91dc840b1da43b68289263e003410244838cae4f22205c13b25910f3e09c83ab095d0cce1d588f485e704fc32a8289058e1df43c187690e3a001c679421984321d8c12242ef93a61dfa173c1db23fe2962131c02d0a4a0ea461e41fd8a6241420c9c16511d204e49008df0820b112c082418b846a4d9a096c18b031e0712091c1d7014e21548fa40afa2de077c209917103250236917812305de03bc131808d015e11ac79240af85ce09e423181fd015e44dc173914f0da2465c096808d02460bbc077936a825b0434179408d815e13c409182ef03fa034c23183830f32023420581c5025a120c173810d04f609e4179893c84c713c409180d308c60394131808d0816071424182e684c7048c27882ef022203bc1b7846320be482c274847b0706447c131813924021f1a131c4a725561f7a0b0c03f15d5044601e803b272902be180831702460dbc057810d0c1d02be05782b90602048c1b7846309e2108418b82ef06da07f406980ef0c4a185413682790a3a4a44128816101264c2c1998017045e448c2018a4f149a05c437987070222245428682628667024c180878f014204445fb8403149e293448a850d0de6098e41781dd156a18cc52f4161860224d411d888d019a346a057c30102460dbc231831706da03bc0b0812d27b244dc9df846b229e1b3c369860f04c6071405787070475098e18080d308c603bc046833282c30c04091831706de098c8ea86d1079e06d40b08163091603e495443cf860248947d1819884c70c0418b812306da0dbc0778263229e1b3c36986250c2a043c7ff851d26ba30ba131c30102460c5c1b680d308c603bc17385ed0906453c36786d30c4a09f49f092e104c648dc199c62504fa1474a5185a285e7116417984e285df0eb427842638f8a02341e794a7247e0712091c4bd245e11ac233929d24a607f4069846301de0bbc18082770246098c22c894b09c60bcc867937b1e4a024c09d8a0305eb27c426389e885e7252c4ce86451406343492d84b685df11ac233929d036a0c5c92993db01a6118c07783b905de0ae4541923725510bbe109826285d742ac4a842e789e212f41d6847084c74d9c8b8936a83fb48340d691bb062e48d438080ef0c46309c8df8a752789006e8c486e280330ecc0fe857904c611240fe8cb90e060ecc29e83570426453443d801b167a145c00c922f08e606ac41e846484c7187c0fe422b942a124451141fd8766113c1d9853d06ae006c10980170be645348e9844903fa098c10b8213076614f42c1855b0ab2155c03c8357002e45348e98569045608b417782fb04fa119c17a84870dd21bac17384b708b22f544a542e782160f4a131c3b30892084c29e85830ab2155c6288357003245341318851090e119c93f426384260ecc29e85830ab6112426e91d304760c4c180882906ae006c00b85f3229a07f42ac855718a201e40158019084215a413186bb0d860b9c2fe85d9050249fc125873702220bac30d84df11d207d429a874710061a4430342eb84a20ce432d879d233e1972173c42106ae006c00b85f304c61b0c35d831306020944173833306720ac43ce824b1012196c2e8865c85cf10841ab801b002e17cc18984e90032453430d82eb0e6e0ac4088827109be0f8c09d82e685d749fc23382eb09be356432283fd05e5137e12889a1123218cc4f642eb8cc2268426989f084c70c4c1808357003600648a682eb0bfa09c491683290666186c13185cd0b76137c330c1150cc2295226fc4df13e21bbc12046619ab2045404c895e8b9b4e8c4f643338cb6094425b83330f3620742e686f70cb20f4c36393511605173657184d314790bae128828124fe092c39b811104c6196c32e91dd0f2e1e743c288090b9a0bac2d78a3e85d70bac32fc4d3155119765708a3b0f0e2a9232dc2511a922274052851b299647e43cf8729013229a432989ac8a371bdc3788bb284c7094430d851b113a296c589809902aa098a28dc32b04a216ec32d896512be50dc28d465b8c6629745288841134118ce04c925b04c6055458b461b956a165e2698a2e8a3718ac12043d3919a165c4c741fd8b06143c0fe931107a606dc28d44dd876614f404d84dd0cba184611a864e89bb0ecc26e460d8076486c03645f587ea16c22f3c4350866265a2cec42316ae25a4213889c893312644ca44e780fe4d5225cc3e51b810f0625c84c9078112e67aa8b68894b060c6d742bf91fe12920f9c2bf097101869fa8233062e07cc9c283af0086474c2b4858100c2167427388c7021a11a400e80850106020424782510bd21adc2f3908b07ca425a2f4c98124222a0a2f3c9e1149a293c446890d122a126c87c8b388b3b4e142c081f3075e474c23a890d0b3325dc2c9c90f140e10a4492456f8876109c49941f3846614f48e99385075e084c021828504fe07cc2b0c085118d13ee4a5845908822bf227bc69b212d03b67a290691c623fa4818802f051204dc06380ec89cf084c96e40ed81da) (ReplayFast.packedGroup 6 0x26c37889a313c627f44fb81cd0f0a49a431589f4813711ac04d4419874e0e5482a409b8dd6020c10987a50cfa0094011801701da0edc04d874c81db13a423684ef02ca1b4c09c92430b2641540e090648107084c3d2867d0c3e03b420c80850f66020c06f846d01de059409c8425202d020e04280830dd6009430f853b0bda119c9ed848701de1aaa3d9c419010a084c37583b701363aea2f6c53b00f2119c40a441981da1bac00b821308320edc04d84370f651066109867d0f4a14ec236835702ca03bc09c842523c103b610986eb004a008c00b861f0f4a14ec9218419059e502c33c8211010a03bc1c183b70bda17bc33e846d102a236c0b290f124ee136407646eb8a7615643758025059e185428e44b18c5a12c23a6cebb010a52ba375c61f0ab2007445484f90eb614ec2c1867b06b21e941098569014e1bac3a647b3a09a41a41fd8e8f0dd7021475d40a789c610fc4a584590b72029c9b188250f82274440285d10dd613ba3d7c4ef09e21b44a154771863608ea378c2130ee10ce637883390f3a20246a491170b7226e23d4ca271a922712396c43b12350d2e052834b03ba1cb43cb441f8b7e107a3b8c54b0ee11e9e8be8395074e006482a47a58426524a3d1c75b0eb11c6601887188f3318b43c2d10f261235b23c1c62b0961187630e878307da48047c4478394de38047c18cd91f951dfe4948993094226623baca050eea28820bccdcf1c2205e46f0477da67e1d2438e8cd9242a3f5a3bac5b90ee904460888edc88af252c22c864508ae12da3bcc94b133a116439bc737096d1dd637985d08cfb1dc40778dfd0cfa00641fb8df08ee31dc400c8df10eb60fdc6fe4771813619f66fb84e587e237f20fec53703f90576712815d122d12d62109208859b15f4956422b94a61dc205cc8a50456139425a407181de0b54166807108da2e6c33e80b905ae2d3413b843722c6065a199c65106651dce6e18ee31f623eb42b88f568cfb02e422745b793c61e1c4ed40b99d3a08d40778eab00e21d7405c82cd08ce53a45c884ef09e248d436886d3035606b40d785b725be48dc245841b0b3a1b84692467b8a7a0ebca6243218ee6185c1668617062e199c19092508ccf19f433d86668ee7185c8ac47719c0e0eac84a476b82ca367434b8ed28eb703bc04d4757a6ce04fc8c54503872a140c44944e1851213843e744d98a6204e426c933e8d571aac7ae91048e9b03bca57473b88ee482233bc4770ced1ce6184847e8e6f072c04c83468e5b45ac78282448e272cac1848a6a826704cc05e42558b1a4adc9508f288197032c12a41438286078a21fc94b08b210bc271443d887a10fc2208a1e887b249421e89228e1f055433a82528e0f14c4a4042f985f2296a37bcd0b19fd1ba629c88f88dcb156498c46d796e20b0459445b18b623b32366cd8d12f6455a27cc21309f11b2e311951a87af4e6c83b908f07ae41f2364c10d0636104a090d191228a048216cc7150eb6091208ec317013a027c08e410182020b621e0c5bb0ec620248c383c128b5093e189825917ca50841578041141a093c31a46c38a1e238235dcbbb01991abe42b909c8d3319447fd44f789ee4262348c22d05091a161848b8e8cef110c44d462f884e18ba320c12b266d004e31b80128a3710d45ab40f18a0a03c205bc689016d0d9637d851a807f00fc1b24027804e1902339c903089d0b960d682e48cc31b9421b465d89d2240232dc0210d0918ce1c18b3e85c3500417040f18a2203c22f3c5e727c9181e3038233046e4272303ce9f046a3b322f9c88908022014049916b223a08ea2ecc54d17b917362dd87a28b57025c2d588348ab7111491c454b82720592294d0570ca2416a293c5350a6243a2286c5290ef112ee7ed8055214511fe05281d70df6532c6a487970ad245ac436821488ef16ec391872922d6203412385d103fe228a22bc32b087616ec1a381d703a227644f889ef13ce19d437685af0c56090a1a3c5bb0876029420080bb0e5220341a385d10de62d3a1e0c217262d0e6611d86a326310be654682c113590b6e3768884857f16bc377923c80f701ec3ac40bf9616276c15d8ae6816f089c17c402b805600fc01b8ea880730b5c999402ba6de3e5a004c3af017d0016878803908da0afc0028e6b0062366a002c2bf21e200ac05b8039001200c416d8e650bb610848888031000a22b423b8e5f080e0eb47308b8707ca39a216dc39921e1002687883ff005602dc15f8d97007200141cc8d950782363c69b800908fe0b6a1e0c407075a36445c383e51b310e662348038857f43c41ff802b016e00e4002802d006e372c6e382bf07060eb46df80090f6a1c4416d84691b890b6e2ed847d08ad0afe8788039005a00dc5c39340816f006401c402b873200e4878802b08d20f0416d8031006e36546c984eb1e0e00dc0188d9b0bb614d400286490cd6365c15c83a5057e11ec23e8d8f23ca3614979874d0ff2200c4b78b27139e029437880b685b70f041cc84bb005a398c9728039074e0b6c0158f0685b70b6c4b7806513f10f061e0850d005a398c07783f11cd114361e084bb9b860fcc6c143c1806200dc6c980ef07e24ef21cccb9121e2111401c8469170e10842868703250a48ac1cc914f035612ec2938031277a00dc1e083c5080e0f946c845278a4e4d046c14527805a))) (q (q (ReplayFast.packedGroup 6 0x1a241139266814f187c3d28569014e03b406c812308b2267431187371295048e05380ed0c3e1d6c29d85830aae006c3d2802300b2084410993bf0562300c1e9824b035a483413982fb0dc20cb437b8117072e474c2338b0923824b1c1ca85312592032484241178b6e27fa06cc0a701da187c3ad853b0b06155c00d87a50046016410882130cfa03641588c03035a483413982fb0de20594446802f207e41147b8839509b103b600d861f004601640ef810d125e4b3c20991d3244a4a7495f40d981da084c3d280230cfa187c02c84210bfa15a4236917d01b204f408b8b71165624742dd8abc822f084c011867d027a187c02c846d22fa01e400d8021084214ec2fe85690936045c592846b1029045e3c287990d8e247457d40ed84261e94011861f00b217f42b486f101b200648be40d993c627f44e594630f31029e30f853b0b06155c03c801b00421e940118059042617f42b48d5f281a037ca2e881508d6119c9678b1f014e1bc48be816713f9029ea068afd13a20e5c24f849d0c46501a00dc61f0046016429d87a5014e03640f480790b061a9c38280df06c20c4c00d40d9814e1e94109861f042203649df80ed022e274431184cd1a19045e05387a50426036401183b30cfa09ec0b2813913d61304238845b13d103b601182130c3e084406c93bf076603bc3d2811708b203b208bc023014e1e940ea82130c3e084406c93bf076603bc18084210ad2352425b80ed84664d9a06cc0a70602008c210861f0f4a15a414d93b103aa35244dd40a784f60c6c11982350426187c10880a7277e0c0401184210f4a15a406c83b3088a09440c5895108b2252c2718645077e0c7409182ce81b308cc11a8317042614ec30f80a704e21e94011805900f21a9c40a836108ce1d5c4fb8f9301b233bc1bc40a78046006413882110426203c18e83130636187c3d2856908ae08cc109818a80eb45cc21640238c460c5c011402783521d94123402382d601d413880230422084c13d82331f32148430f8075004e1e9418980a701da15a422b40a780ea009c0b5827b0f4a187c1098211277e045c13880230ad208cc19a81b5036e0a7c2e98359014d009e07681b900ea09ec0b58023039a06d41a2802724b20c4c0b843458426187c10893bf068a119c2f883b6868b187c0da84890cf611c20e6c5690bfa1e9430f80ed042608440dc93bf0cfa01d413d8165027207340b58271004608cc19acf990a3e443414f836f090239f214fc8d9076d073642e886710ea12c443041b9842619f40b580ef037204e40b2846d233506e6076861f0f4a06e44d784d3145106e603a821301da09c418082110f4a17f42b481cd0de60a7c32c88210f420cd44f885af03710a7e31382b1131107364d68a110f0627b20b5c0750c3e09ec29d85830ab2084c0f4821104e201e491680ed06021e94128816b15fa116427d894b096e49f4177847f08ce27bc40a849713cd05ae30f853b0b0615643d282130bfa15a4378867d083227f44f181678f32272a076c31b00e9020e18b834480eb03b40b382110106008c30f87a5042614ec0b581cd00ea30040868ce680eb48e40108383076e0dac3c682ef1f46064c03a89c2839b059c91c80ed0f4a07341ad8a2312461d6c21d829e86b705ac01080ed0786187c3d2835b099a28a21e1c61f0a760f2c1db807927de267c1e143cb8ab20d9c2c1435b89260ce62668a14839b03b40b581672472187c3d28a1f2762187c3d28a25093a545c4fd416b82ce48e407680830126187c3d285690eb605ac21281cd076e0d6419c8a1f099a289a19cc339140a248c8b3877486730ce42668928867310ac505829f8b5e42dc71892f11f5d073630f87a50a7615a42c1855924fa27ec4f989f90856246a0b5c1672472084c0b58cb7021a0bba0b5c0ed02ce48e404180210046084c1db878d08ea0bba0b3c16701da020c01080230c3e1e94109853b0eb6084430a816b150614742ac927d15fa47c41278041060e18720b5c7a5010603b40b582510c3e059c108875b012615a403c81cd1a0a0a7c4468403149e293416082cf868e186a14fc383004647dc30e41cd84a211644a58347096d05ae117808282cf020c117861f01da05ac04183b70a76160c93e87a5042646c449e850b268a27dc378804104e6059a0b5c2130c3e14ec2ac858301de466c076c0ed0046187c233867b0042020c0218b8301261e942b49239276209240ea8347137503b6041804300460282041c7a308da119c3ad82130476066c35d809b148a084c01280828137458c1f88b088107187c3d28213133a13e410887af02d500966ac82ef07ea358a011c023004a020c30a8a828107026c37587a500460edc233846d0106187c109853b059e03b414f862303990a7e1778b311711073636e8a23098e285a076c50f004a0f2c60b409b8f4a020c30f82130ad248d491c82110f5e1de2011c0830f4a1bac0128023002e187c109853b0ad208449f7924301da48d491c809b039a49f423684f109de1ebc0e386cf014e10fc271845906b60bbca3e8a15111a0ce44f341cd8c3e03b410880830f4a084c3d78afc81db187c3d280df0137020c3d286eb004a187c92985ed053d020e04182130f4a19f437580250046005c04d83b708ce03b204dc083247248d410986eb0f4a19f420c861f0a7617f42b485830aae) (ReplayFast.packedGroup 6 0x2564137902f25660a2440888190ed21d2c00387e881230014872823307fa3b12004c5251f5d001613a827b04de01842b48091028e19ec3248469001200140b481791ef23d5c7b48fab027e04f20bcc5351f8243ea0b4cdf71ba2379c6e1858b1c59051e0a38df71ba2379c70e8dc31b260a2401b8055181e1fa20a3c147222205a47bc8f571ed23e7c17941698a6a43ec3a4871d02d23f242168fe082d314d487d87470f02200c3a4871d02d204fc2169315204905a629a92b32015051e32a8fc91bee106482a8f7922221fa429a874119821c249cb40918ad241ac7198feb073a444414480910c9219ec86581470859024609f809109c104f61448655115623c416340cf8b12227a048c0cf08d2438a007c00f1ff208bc3ac8021801e08c47fc400f801e42dc010823520f1008e10288112565008600790b700e23e5c01090b900461a3c09e90b501220f342c6413d8046008409e868f21723e5c70a83cd02d104f67cb8021217214d400790b700e24134324821103ee1d1c3c887410eda008c34780ef046e1b9475484bb030a0af41884023801e42dc01182371d51008e7cb8021217214d400790b700e2163c3a087470eaa200c01191a70a0204f4048869f0c0104f67cb80212172163c3a087550046469c2c2800f170242da011cf97004242e400790b700e2413407780230c920244015ccaf2631008e16e858f0e8e1e04401830100e22cbc8ce8287058a0c143014021801e42dc7cb80231d520084015801b216a16343a08755234e16148c7402b9f2e006c85a858d0e8e1e443478185061d0086011802b1f2e003c85b8071209a006c85a858d0e8e1e443a0876d0a7e0c0401082df203a17bc1398f27152e0f6403d84850d1e1aa4352855d0622157c09e82bd0975008e0078237216d003e70a800f1f2e00c40bc8531004642e4139901d0ede11ac8594023801e008c754810d1f2e00c40bc85890fd21d043aa822300e647da011cf97006205e42988cc6801f05e42c48f970a623c9c01d8023209a241c87d87410eaa088c00792c880473c9c01190b51f2e162470a92fb0e921c740bc87410eaa088c0058c3080470ae40bc85891f2e14c42b4802321721fac3a087470e8a1d543c887ff25a6087c754823320f21a749498507061a16ec0bd891c83170a1c93f417982e23aa40c9817925ba062c0c9817921723e5c0d98747100609bc83c869d209a3bac85c4179831609ac79381932172062c0b882dd02f242cc9708269279905e67cb87eb0e8e200c754926502f1064e0c5819304da41320c9c18b04e63c9c0b88ea902f2060c0c582731e4e006c85a8f9705c61d2439982b9121603aa0c5c1711d52407416f8179846641e20b8c5a501261d6209ed0a3216a170c9e4412b89de129c2784123a3c203b61f983f11d25036e27784f10da24fe206cc3e91f51029e26984c9175a2872046d36701de4d9c5788d4d0b2a11241ff8407011a2e04227870108120c5c3fd86e30d02006c2888211046a54742fb93bf2161023604683f91cb23a2c7488d890f6e4ada046cd4d15e237c48278449011a1ee43a592fb1ee502361ff84072656412203ac52b16ce22ea032c43b129501664b3844e8037084c30f821100ca4efc03a8023014e0ecc077838300361e9402c93db011a11ac13e92e101b219f40fe8165027233047e38fc50306455206cc3b3007e0e0c0108a83240203644ce8337027e04f2046c2130a76187c0328023014e006c0108059102a121c24486d10db21b7c0da81ad037a04ac046844b120a107c1e480cd1ffe0aac13e406580ea008c05383b301de0e0c00d87a50c3e01642108211042617f42b480db04a203b414d93b10492188c03281230cfa07f448e8cc10d8e3f143c294068247048c01892f1027b1df438c8fdc824745a49008e011c22373ca0382bd0d15019603a8023014e0ecc1c1861f00b208442b48065027604fc8b4920102f209cc6d2406580ea008c05383b301de0e0c30f80590422084c2b4867d03fa4d5c03290fb24021d047e38b1d209103b6053802301b60ecc077801b0f4a187c10882130ad203b4139880f0c46048c117930d279e115c9b54123888a0baa076c023014e0ecc238844501de006c109827d01c245d417584ad0046029c1d98075007e13a407783830036187c02c8211045e48040fa885b0e821d24143876d0e3a1f9407681231f963f744bc8eee824733cc02a8e1081db029c1c180752402008c1d98211042619f47e381930e31036e01180a70766006c07681df021a339c20980da81db029c077801b0f4a008c30f8421042615a414d93b10df609244dd8bd51e0a05aa03ac13d00ea03b401180a7076603bc1098123261a447a0b5c6fb014a1cea0b3c8d51cb1048e472813f26cd01d6311813d014e15ec0768023076603bc1c1801b00421e9430f80590a7609cc091861500ea147405b888c824703b430f8023014e0ecc02c8211042611ac091413d821a03b2091c67d1ee63d3c7ba8f7b0066140a076c213004603b405383b301de3dcc1fb8f7e81db008c05383b301de0e0c00d861f00b20844109807501da36f476e8f5303061cba076c8e901da36746e4852f0306207a076c16111d203b43d6834f0a5e047c774871b0e620ba2076c16111d21cd438f8cf30ed63a3407540759f063e147c78dbb006614bc03a834e81b3)) (q (ReplayFast.packedGroup 6 0x1adc34d8b7281cb0394234832c81cb00bc2d28dbb01ca04e42338f910d6e1a6c1518e5b03364b1c0c089b107560524109805085470a8c17142b39b760e9c1d58f8923a601420c0c5a50d36060435b819b14d90a8e9c2802f805e03a61fe8e5a805f0af415983ad1f0a01442928dbb005e11b423488b509aa3e2a017c0511b760cb4017813905463e442338f8b019211f433181c10f721ed439a871101d2131422a42a380a214946dd832d005e43dc7b885fd0ca21a6c2b8811b08e63d447b280e10bf20a8c117884508ca180c23d94fb10210b8e7c880511b760cb41428571059f083c7a842bd87660ace1f88f88855b04ac2cc42ab83de3e22028c2ad00a2410c03882aa855b01448218e9f055a0b142b0832d057a427c1598e0b02720b442bb8563056e26a4038909d0d3627fc23980af14461b7422d82ce815f111405742cf884213a427687a916910af674f82ad058a158419682b31c1604e416885770ac60adc84392cf08ce122484d81c108fa0ce2159ce9f00a2410c1568561065a41ec7c68e0b282204e445c820f1fa10ab6028904300e21aba028c2ad00a20fdc83d42ada13a08dc028907b07f23a7a028c2b3213a014415682b9050a150c89784dc80a30144077909c80a3382c16283ad210e01441c182ad065a506c7c642ad859e0ab415982bd20f50b3e11b82b91c163e34018909d0a6243ec3a3880307ee41ec236909f1a3a0252162d095058a42740f783eb20f50b161f89094858304e419642b3856601c41f38215211a17ac0778b8710b20a1215ec3f707f24274159c2371d3d0ac60778b86855b3a7c155c3fd21390a7e5fd84f6831727345f0416d875604e48d940c78132018a004c52b001103066c980c10742480473140c18556393406081391b25030673182ab1c9a0a3c7648ea9018219243288ec50cf6364c1bb816c8183030476382ab1c9a0a3c7648e630fd61d1c401809481830aac726828f1d92398c3f583311d861d243998d09018e3a042fc80c10e8e1e040388e8f0caa062c163428f9cc60aac726828f053d0aae754846d1d92016c754802301de3b1c2968e6303ee1d1c401947308d23b0a147c28f1d510a7e6c98139259214ac00d8ec4851f03242338ec284330cac10c4223886e225411182c113f6225411182c10e59088e4b9889513fa10ec36b41a781260f020c6c223034e2bf4147818d18550a3e1118afd099e13cc5da422396f60a3c57e829f04450a3e61181a705560a3c6158309057211fca3242ab952a2af214fc1a7051e1344615428f81e62bf2111c8951769069e5558b2915fa03cc57e8c2314a2088c5858313034e496c5bd42239f762bf46118aed165618b437985bb044629440aa82890cea2cb415c9498851302940f282530ece0a3c38a41a796560c5c59486f318460ae44298a51034e2aaa111c1cb03ae294210fc6431c3a0e4c7174205830244cc3f541ef884207bc91a81cc83fb10f437a41ef81de17ac2108541039a07bc022943b172231d423384f109de06b40d786d10836122c2ce41ef8a8203bc1ab41e980e253943728214839b03bc21b41b985da472a0dac071046a09f20c9c19301de08d40da83f91ecd06d60388b8704f9064e11b8e56832314d4383418f82aa06a20bdce6307fa3eba0bcc5b50c4105a616b888682bf0aec54c414782363eda09ed37d24f21822096c019011903ee73483f91f3503e647e863b00364a1a055c005004603bc35b40918a4a1d4c346405b8046001400780ef00b611b404840a780964a92048cbfb0d36426202dd09708da2fea011c005001e001e00380231ec20852011c00708da01c4234802304262fec02d8feb1fce3f942ed89cf10321d2c7ab92fb1ba1016e2368071000e11a40118bfb08da084c0038469004601c415c805b1f623eb47d58dc30666176c5e9405b8a4e1adc02d804f0062460c3a3874310061c3404883ab0646148c4c689750de616ec1a58b2c8123439ca9090de80b738cc7178e2d0bb61a62011c0712132425c7e790930a5a1a6c2ed821321324f1c84a822b0bfe23d2003c20f08da001c011810d14e2041c2348cf10a2a3d7c35b8bfb149e2dd45a78a912512029c1c740078c92016a002c005000e003a02dca7112b1001e236820f000e08444ac4007800e083c011c46d0045001e0038383020e083c234826f0122016c06d895481230e0c538846d008a11a407d8b430121016e003805b0d8902467118fd91f3d016e00e85050419008e108866a800f083c003846908da008c335858119e1008e003846919e2001c2348c1d008a07bc234800700be15941a880ab27ea008c048886f00b6244a055c683114d024632e8a1b1761016e8e583510aca017c0f780450322063c0af80f901561b0c09687170a3a0ab415385fa804713bc27886d1035a09bc1598caa800f4fd4234846d042219ac1dd8007247248d453584d316e9001e1dd90c901be121c24486d10db2016c2614005801e11b40038feb00463d5c7e4826f1f7e177400288471fcd008e00280071fce11b47f586511eae01c47f484691fca176c1198e7323ae1d1c40186d4800f11b40028007046a09d4137802321d23ec4835839d051211a419e90e2804709d44ac826f150a008c09e85db0bba024209ec9592575008e7bc80231ed10246234902c800f11b40028fad21ce14d4048807120ce) (q (ReplayFast.packedGroup 6 0x3dd40088f7a81530f947bb400b87f237c40058dfd046e362405483e71be902a615885410b2a17ac68094b2801736e42118dfb0a62106c6fb83f91be210546e983fd1b12010c212846d0a8644240b2814d08ce0e0c6bf8df31bf222fc3a0833f0a9a11f42e387550e122d7c1b1914b06ba178c2ef800b01524e22212c4231bf614c42d28dff202a1944a504423883637dc1fc80191be11056117841488370fe46f881ef09c90fe61fc83f7046e37f21fcc3f91b1110561fe8d8888170f9c86344098b7e168a16cc5790c6e19b20a8c0a502aa054416c43ef863a0e261c4861700e21ada1c4c6170dfe0e2435941618df605821f5cc4307990e0618983808213027c08443b780e208ea127c2cb049d0b4e91a80208327064c7b640f5804203d20dfc2d3037d0e6e09b92c886d748e416842e78b5e27b2167c0d313d20b3c38084c713e10b3e8ea89a101a613244f4402786560a44149802683b747fc0ed83b705cd0736211839b0025052e0f082cf029501ee23681b48043008403d8071039a19ac29c80ef089e0fac57741cd8042073411b83eb01de113c11a8231195e01ec038839912b201c42d28215023207fc1f780128043137c01041d391a23552010c07b00e216cc2da80210dfe0daa010c23701de10dc1f5802103a61b9493e92a683a703bc21b83eb00f601c42d28959042a04640ff81d307df25cc2aa923d15790fae2a0807b00e203bc308407b80e214fc0778437089e187c03d89910d5a08dc1f7914d07d50fbe077844f086e03041fc802080f703bc227853f046e01ec11a861f0a7e08dc077844f086e01c48a6858707d7458c0a4819687b3078ca5181c4879b00bc7c143cb803608521c0c981158e073a035c06b02c90da61b4838087930f2436683f51c310f2636683ef22ad0f0e97d921301210ede0eb893682c316ec1a54111851e073c35a85a2807f058401f81108737146c2138968872f108421b94d708e90e4e2248423001d0c5e3bd81e485570c5c155438f862e44321c4c3170ccd093e18b824e86ff0c5c2484379862e10521b5c31711910d8618b85e880530c5c014435b862e3e8a1abc3170c1d022618b8088869f0c5c5414345862e323219ec31714190ce618b8814866f0c5c22e4335862e18fa198c317091d0c8e18b924286430c5c881430b862e267a182c3171ffd0bee18b84be85e70c5c90142eb862e2e0a174c31714910b8e18b830a85c30c5c1cd42cf862e1d3a15ec31727b90ace18b86b8853b0c5c33c428f862e15420e7c3170a39063e1c68da681e304e46c140ed8b9217d2071c327031d035e14e81ce8013035c004846d01c609dc8f040e384e206d2004c34d01ae0a3c00491e107ce17ac82e400988ce084c038834d051e11b48b1817b07fa43948708f45001249b206bc54308ce11b406b94e9062e07bc076827704da10dc23a835301c603c48ca88f903360cba06bc0d704ee08d407640d783de035a155c36708bd035e236819b01ae03b4109809b032e06861dd881b08e9035e0f780ed09de1b4423384f1035a122c36981af0342166420d80cd04ee07bc11d40c9807a143201dc3170a1e145c1bf844f240500de15e80510566380401b8e0d00e215040778def1b764534295832d050a102c23380c91c1100de01b83fd1b1500de15e80d70556380401b89a9056e381411b83e51c1900de6dd82bd00a200ec70782e10ca20cb401b8def041e1c2c6e6403b8556380411b8e0d057a01446dd852b01ae11b494f832d075a119c6bf8e03007638243a0847d1bde1c248a582ce85c336ec15e84a900a10b3e1078dcc857b035c15980191c010ace15583f91b150aae11b83f71c19035e70380d71c020aac1f68e0c85570fbc15540d79c0e035c0f78e0c81af0fc470340958ca201d201bcdbb00a24bb47008237006e38343a38803012900ee028832d00764cfc3a1870d0e921f7429880d707ee383c7008543057a381c159912e857b014415c84210dee08ac2758657095502562368e0f0caa0252159c3b3075a014470186570ae500de0d981f51c1a00dc155c2371b150a8e34086ca853b006c1c44013853a2dac00984c116c90a761518b730e0213bc14e8b29055629a45b882a316e613cca0c89610f3e1ca421089710132482455d42a385460aae9a38b730026257214ed28514d2004c2648b6480270c5c15582b316e619fc380829d21fe48bc30b923500e206ac335844900261ba214ec2ab27ea27ec069829d16b90ace9fa82ab01a62d741519285053a27ea155cb6b05662dcc15591d906420b82159c4cd16d50aae2678a688547134c534429d89362dc20e9c5b501de08d411b807110b2193c9fa8071283202320cfc29d01de01c42d285bb247a1d7c4ad891b033e3b9c0e99489129a4e440df895712a60c144ba429d81de01c437d86ef0de62cb430c8b2a83033a4c2e48e90822f044c31881950bca0a72074c117134503961438caa805f00bc7c782ab1b7600bc7c780711ee204fc2a0801901de01448a6912f075605243ae92c7134500be6dd802f074e0e541598f891f0a396c15b83e91f0d00be01780e50a8644bc07440e5830200647c8869b01ca00bc2d286b71f16176c02888b5139e2dd4409866b0e1a23d41674181830201447c48f91005e169435b869b09d62dbc5c894e9042646947b841819f123e4401785a50b92) (ReplayFast.packedGroup 6 0x23c1d98229069e4f8404582fb271e08a419c822504fe0974639917704fe0a14077834d021a1adc1ec805500b605ac091414f81aa01148f486bf025303741c0915c80c3006c03040b98ade24e42148a7280ab2434a7485988033006c02a80b900322e4205ccf61042601848788285062601541f78219029e00843348f6102921924108828710be4efc0de8129258600647cf841d196e0bbc1bb835f01710dde0fa87470f020b1c3d342198426015410c83ef022908667b081490432063c34781518502092c0a8828484333d84140824b050a0524009805500160fbc98e8313022a03a409d82350b5e36ba0a8d31d062603a202ac2111ec219ec1098149050a0a04125823321e24c74189831d02a203a447481f50e821db40c7800b031a04ec1438d9f00aa369a0c7c13f0a95054600c8151074e0e547b08213050a08cc878840503ea1d24399867b0292415479789d30431054633d82131ec20a141198377263a05242b4800b0032063c09d81e5013205420c7c18f1b55101633d840486ef00641bb440580323e7a10cc1e5003232c40604027802616bc08a401f804e007a0d3c1a7072a3a2c1f4905880fb01f40a4403b8c921604109801b0afa084414384f910be233c07c8219037a04a4010825d05c600ec22690f50c663e7c1a68527004607dc17787470f020b1c20c800a8433160410884f910be0174545415794ba2acc5a58b4112ca055c05285bb04310c9e2028326884f04cc08a4411880e25421efd0ef196643421bec44f0eb10dd6844908107d23a621b7d39f14490c9e213897e824b0494094835b17090b3e4f18497059e279a18cc95b022a29442d79352862b16e488b42d385a610ec23041e983d238c2151c133089d0a4e20882e08523168c2a281ce851b09d480741e5851624a40f284d312210a2e09980bc83cb0794896892883cb079418d810d0826131c4904289909e077c1ab929d24720dbc1ba844883cb133449141d18df6223ca6541ada332006c2a941558cea055419381ad05260a340d48788835b19d419381e5035a1e2c1459230835b072c38741338c4604ca0cec3fd274d06561e2815386fa0f4a0a7caf308e504ce91a94b50e020c740778449026654743a8884d1122053a0a8c2f913421cac4cd414fa29e0f7c0d68a7c826716d40778071063a193a008c0111efd025e0998b4f012e13345a34133812e02f601094bc812f1b2452e84d3169e19fc18e86ca804f11642dd894b014a0cac013809702d602f4391872922d6203412385d1032a0a443268af4817b252c0e880a508b2194c0c680ef033217ca013c1d10b760294195802715ea02f432685d1101a1ca409981a8817b07440ce82530e5204ca013c5bb014a0cac0138288812f44b44ce825108b2252c052814f02aa07cc18c8217230e1d9439486450175007e4ce825108b216ec4a580a506560ae439c89ef139221a443282a30c5a007c0a982430e4e1d8c2d380bb017a025c0a842a388b216ec4a5832b13de27243168288833312dc4a5831d02d6116418d925b133905ae68689d72889058e22c84b70b76252c052832b031a13ec151934703be05ac1228163042e07440eb83151a1a27bc4e482e70ce21bb4316824282d716ec052876522d61ca4402865326622224514416382c613ec1898459096e252c15c8199012605ac2008d0c82d7024c0b542a3933a094427d831308b212dc2dd894b014a191492d80bb0e461ca48b5880d048a085c22e823b0b4a516c1518d0c88bb252c25b80a508b213ec128864501761c8c8b5824703fe267492d8313057205ac1e58237175e3432221cf43046617d21bcc159064b468c17ec3fd03a50b4e599842912c50196032845883d303bc010923503d2008411a94e9172213c491c84ef03561b3c11b823105fa1b8459042c5a5c211ba0f4c071004208d41a6823705a617ac01182ef02920a1400d8b91247210f48b181e9043e268a152c2470e2a4f7a14cc6a10d3e38ea12bc2c50d3e1a8487741f9805a013c8d78332834f002c1ca9052823b0de4a3e4115822a038ca4989fe822b2afc596897500260ae443c879f0e52038c4ff80f314da179c15240e381c604c408e8b6f234a21dc9ce40e381c60b5c4ba8013165a21e43cd877703a22dd408a8aff02264e0c93a8abf12ea004c43c87970df60c942dd80a524ba0a640fc821704ae19c40a794391635045616580e3823a2dbc4ba8013165a21e43cf879d0e52038c08a8abf136e069c904411594da25d40098b2d10f21e7c39480990bce482455f40e392ea004c59688790f2e45ac3cf81d106360c4c5368b1b157e029412380e303fe044c08a8aff277e2d820ecc2cb277d0476596811d13fe076415c939d027e04740098975088613a405c897500264efc0ff85cd157d077630f8284823b077408e84e919f1077627494c919f1076655f80130df225d422181d90b76029459681dd07fa5222213c405084e265a22bcdc70b92372222ac04f186110fe34e8050887b13c452084ee885715dca8c4425a3420a72147c28f0b46073a1d4c1df24910b9e17389f0814702940519388812317241d4809088470f347ce869d1f35106e0aa8b0e86fb02641be4415800201b214dc29b049204f444c89ba87f3360c1f48dc086c70eac6e4435d877203fc00942bd83b648140ea42b186160af2008cf7d1f02))))) (q (q (q (ReplayFast.packedGroup 6 0x97400d92f50ad2016409980f902a203bc015415182420944099805502a2293c0de8093039506f60998a4d0806015411d821722a5054630581f70e8e1e041438055006e0714049804129e60f5ca208421027e0b0c0a881e480b3006c9c7802100364bd410881e3040a010402c86b703b50166010878f29e606f41eb8059089e112c2bf829c840b008497a823b049a2c1c0ed886b0d620ad40de802100b23afa0edc88d1496278424f8581060d071611d824d160d01f609d82730276015403e812104a204cc3358215054e0a1c03492f503b6024c0208237026e02140e581c5006e504409f893c83b74bd40908251026619ac10a81ff03b616940778181006e504468e82a1034202d44b941db840e151411d833502d308a4182407d80aa00840ed8169026215143358215054e081c104828700d24bd412e833500fa08a411d8093010a07140e586b1051d07160be81f70e8e1e0468e82c7288105a60f180210a8a08541538207027601a419a83050dce30ba09dc069050a006c0b483cb195603fc1dc8149050a188c1029201022a04ec79c416980d20a1400d862300d20a141e582a9054e096c12c8055038a23f40a4820502d22234900813a840b00dc19680512822328449e41c58292092c0f1820507720ef4225840f06ce10340e29333257e1c1421886c0840b0524227843702320bbc07441f383c61b9a0e5ca4d149e100c09380c280d309bc138806882a30d948fc413ba2f6002c09d8da4826f0aa41594069846601a2061c0a501761bcc23b408d87f64eb2035c3a3155901a6134806b0cca01a2035c06901de01a41c1803f0c1643ec3a487330e3a030c8bd88b700da0234108806a811b0004777406ba2f6182c01f90fb0e921c741c1806d0e8e200c399808d000201aa062c3c922ad030e01f860b21f61d243998149001636346d2813b19620792051c31d02a1023601f90bd09b23ca2034c23500d2480411a80691d4a0c7c00981f30eb216bc213844e80d3081403488b323161d641c58449080e0fdc79a4069840a00fc30590fb0e8e1e043a487330e821d54046918b12a20bfc3ac838b026e0e6c3488449111601a407580c50186101c0e580990472348c0518e7a840b0c7c75281f3007e182c87d87470f021d2439987410eaa1d64210808d026e1a44445839b00d203ac06280c30396026411c80a31cf107ce860905103e63ab2035c3e300d601d20f9c1370409008e2278437004506de0b584d31339068600983911dce48f44ad4125824a47f415a4181860e05a65278403149a21044464101847609344a840d382c6023205ec065003f11640b581f312961bbc33a847f003d019e7ee8fcb1f7a3f7c43e8fb880c3002c05a818080b710840d0405580aa016c0998ab50b2e015402d8133156a1b242638aae80b7016c266805505162ad202dcab100ab019c02a80bd05aa0184a4c805a80c301540338169017a018406984d31471034e07980bd80aa02f40338101137d015605e813327ea271402a899b0d92131c4de4055817a4fd4099817300a902f606980bd026625240db806715c6128c55f90bf1592118c24d8ad0817b019c06980bd00b5034e033810101a625140db816909462ae426990bf14722b1424d831b15960d9c086884f10c6131c56940d3898e086426982890556034c364849b14690aae0db84a3146e2adc2ad90bf15850a260338a3d0d922b5210cc067128e086414484c912550a2636484c71285086624d821883571beca65879d10121e7c3ca872903ae10bc2898a0326c620e42d5831482d3040456d405b80b62b72080c28b00b5019e03383ef0201057e16b870305b20b341c081ab245d019e033815f02d2251210cc94101a6250a0b4c4d3250a24aa0afc06709a6057c51c82d70555057e0db806709a610ec0eb85af07de4a148da8055007221dc2b48a2b05764632033c16907de06dc0af894915ba04540eb91dd236a11043cf89c50e52019c9dd9285147d057e180838915ba0c041c491b5138a4a140b48301071204544a48067036e110451f80990606315410c856702bd06de0db828b15c106de2698a3b06364fd44e084d314760ab49428adf021a0a240db42ad95b21a3c08041b789362b32080c4cd099e28fc02d81b7022a04042c089c5055a18e42608ad724d24e04439836d0d0e0b820dbc4cd099e28fc24f80f31389016e02d81b6855b1254568421984322a9c145805b15460ab451680f3136a2a9449f8a9b09462a7485f8a9f08c6126c55042ad8516197a10cc21915460b5c2678a2d05570c6c0e1421982662aa42699285145906de2668ae2835f04cc0109232802f005c00e822511dd0186030805b05aa525a030c62300b7133425093f5138901564e284d31335006610994930a7a00642c0805504660c0410983af076615a418d805b00c20bbc060814f83ca0264091c2511342234c4d64061842614f400c83b3075e01542c082330422016c1c18061033207643d79276811700940f2408793de26bc514878713bd01860058165031e079405a946b0c1a396202dc34d000a016c48682ac80b7011493b82ab08e9015600c85810426006407783b30a7a018400d82110af608ec02a81b7035e021c1c0828504fe035402280ef22ba093417487c30da221ac08684f480ab14f400c83af00c215ec077823b0426006c142827f029e) (ReplayFast.packedGroup 6 0x54047839c81ab40dc9d98f48819b3fbc22a83e281370f8c22a8e76811f00541e78e40811332ac1dc818c80e70eb41ee406987820152015c3331c7d00a61998ef0802f464c86c4015805600a41178043002a0b2c16a820f04da09ac034801700e6027423984e701c217e48f488450c8245d2039c02b06a200641689519010211cc9708a0f28fa48dc36d8336802f01a4015912f0a1201cc2bb842b2616005c133407380d200ac038801904da06440fb87470f2209ac02a807302e611cc97082dd0752113c21b829f022a0c3c1154073805601a4117912f0a1201c400c826d032207dc3a0875504d60b441289519261601cc133884505ba02240478013022a17cc4b6408f811e37741f28dd8811f0eac11090048113406c8c98f3d21ba38a41e790d880fb40d42dd85f306960c3202bc365067500a60348015076e085c038802b04da0b2c16a82d7041e09ac02a8057296a11cc2c392e1141e0894113808900fa3e641a882b100524f8203ec44900f9022600c93930b8248641aa91c680fb026c0cb843d121a07341ac829f1ed629da03bc2c1006d015e038802b04da09ac02a8069049a1684047826104be52d42c3825100ae3e641a891e90112449c094837105e61904222801c80af161c128826d04d611cc03894b5057201540158019019a449c22d8057032a004c08a85bb00ee10842d785f32912256a03bc12b086e0a7a02bc07125de015c009811504ae0a7c2e48b09131d015e02b916307a5015e21984350931007609e82490be64ec200ac05500d200ac00c821503fe00742d28021026607bc2a080ef29be2e1c00a8caf18ea1d74a498db1041a119c128825919e206044d481a0803b00ac00c821500d2007402b827300ee01f411785e105a2006410a8629001600c40fa87410eaa0154a4980d505ba546497b8073041a14142a3914d070603ac7f9821d1fe903ae80d919320c1035612882d1012603aa03ec02b0032085403b8cab00ae09cc06a801d00d208ec06e807d047608940058469035e40e4182820b07020d4408a86bb034d01de015801900ae09cc3148045003a085402a806904b2081c15482a7031201dc04985e1010a1b9c0e380eb835e072c2574077803218a411d81b700ee209a04bc09702ad01dea49810d03c5015e00e80690056002c0c78165050a00c40fa87490e3a1ccc02b804322120e0c03b405782ca002c01881f50e921ccc08580ea803b00ac00c821500aa01a408e813b024200742f0805727ea03d60998459129609442f9816a80af024c02a93f501e900760158069023a04ec1398121003a011400c821504760bc41128ac10416015c1c0810d003a05440f0835102c5007600c8215233a144428b820d003a48842f091f6824300ac00c8069023a04ec1398045042a01541258259040e0aa4153818902fa04cc09081b70126178412881cb006e347409f8086836f04840998019042a015411d824d0452209c19a81df08d20d446788181006e014468e85cb06e905f60228019042a081c0c4817d0bc20544373417d808a006410a8207031208ec413810d02a34fd40f1413b8056006410a813b03fe01540a4894b08b216ec38a916b100a0a14311888902d504ee01582850a86052400c821500aa096410382a9054e0cd409d813306ae09440a88093008644240e58383006e0144650832c82a30a14233814900aa08ec878824d045207d431a874906a61c740c08cf1006e10b41ba413b8056006410a82a7050a150c19a82a9040e096c0a4813b00860d6c0f9813682770a1411d859b0b3e1b043118704823b00ac06fc019266501f68ce915d0a22311a034c23504d209c4137823306260c7418d807d029200ac00c866b0496002c0b2813900d101f6119826904de052418d831d062600ac00c8271049601f46b180d387fa356203ec66b00d30c94043401f89f6007a02cc037240241fc2c88fca808f3ca477793291b4900ae015826b04da11e2015c02b021a01a4142801b04aa1d2438e83cb0056011c03e80d304b6081c02c835b006a0082069c03f195603fc1dc818d001648048bd9215209101f603481dc80b301a40158047050a0f2c1548625054e0acc19a809d185d00ae09d827300d24e3c02c8569027600ac139805504a201f406f80d3012608bc11b860b03ee1d043aa82c505ba0474099894b068e1162069c0df00fa016409d802b00d20544130817d044e0d3c069417d82660e64657823a82a304cc1398069233a1444628839901de09340db910081bf01f409d802b04e60154010860b03ee1d043aa80df012608bc16282dd01ea047600592f11fe2464c986904a81eb270c4a589d108b2029437c867681bf078c010807d00b2084409d802b00d208ec08e8261044e08941a780df060a4e4c07a411d84e60354034919d22ba0934628884907064f6c90083b10cc2003a03ec13b005609cc06a866900fa1c0c0af86fc80fb04ec015827300b2084403e8151023a231a0a8c0210c1607dc3a388030e921c7403483890c9246740ed85d5006e19bc3028fd50d2e41fa03ec02b004201642bc806907120b3411d80dd22da0e040ed8b0680b3085409d802b04e605f40fb87490e3a32ac0ff80550cd603fc1dc835d031a16ec0058031054a1d848b587770f2e0164098934f242a21e42948b2a80b306341289461107500ae03e813b00d2)) (q (ReplayFast.packedGroup 6 0x8bc1f085610105012e0018275002e00dc0d9874104f2002400a8de11c36033c6eb822f0057021400bc3f70426005c2108031267e1d0c38687410ed21db43aa800304f209d4298800905960b5403882b9002a00ac0498041021a094498681450142083c1178bf72236019c194805526520eac47392f3196a33642e285c7014a02ec39287230eee45ac08b938300b2354c122402b80e2002400b803f002a0694001827500624cfc3a0876d04f214c415c81e7041e2ab487e86b7171a033c34e85dd0786377c2d4856b00561fb41018cb524ba237a01fc383072610441bd40178426000c13c8015002e00240078031267e1d0c38687410ed21d5413a8071041e08bc0468822802f084c00182750012003c018933f0e861c3413c807107ea0d0c804809080070fdc0048017007e011c6d28277006e00546f083e50306384c00192231bad011e00a921e807f0fdc1098047001214c400a8139007e22f480f403f85aa011c09c81e5001200fc99f87490e3a14c461883cf00960134027806305aa072402380170126002401f933f0e861c343a087690eaa083c7ef8ca504ee3f2c0ba8239011b005488a8c9f09fa13fc7e58fbd045e354c7dc404780120234196801504263ca46298efd002e00fc99f87470f221d043b4876d0eaa0b5410780471dde0a5414b8203045e3bd4001858905be354c11f823d0d4207240bb868d206a1794129408d8466005e1fb83fd001200fc99f80170e8e1e4474b83b725aa1a841f2830f1bda3a9a00bc2770012084c1078017011a480200bc03f267e1d1c4018015002e385c74d8de0802f00fc99f87430e1a005404a801706e6407a00bc03f267e1d1c4018016812b3ca41f183331ddd02160048071231500ae1fe8e6e8053136c1f683f51c8d005e1d5803109b202541f14009803201c410780290012005c01b802b04f208bc086819105a207dc3a08755010a026e00a8deb1c5245246ee408585a200dc1f28083802a38ac6f280cf1bb100ae01b8019002a0a0c04180851c6e14c40154085802a14ac0428deb094a3752042c52b005700541f28da9011e379200bc0150052002400c8071006200ac0428279045e04340fd82d10e821d54110900511da005a042c01900520054004802b00a2083c03882830106021481b83731e91021600c8531002a0f9479d808f2051020e2a18043002a0b44042912f09ce4b3c2338083285a1232015c02b25f61d0c386874710061d043aa80090052083c0388015013609e4117810d01d60b441d58095073a401c8a490dc813701c4107802900124bec3a4871d0056026c00a82830a861d0c38687330e821c243aa852b00620b5416b83410a663cd406a814d019a3d1206acf031e7a45241178efa819b108400c912f06d6016a04dc32d08aa3f4a015c009005609e400a810d05a24bec3a387910086024c01482cb05aa01c415c86b70136546497b846917ee0cc45268403111a049c02a85af02c2291c18881130836099204dc009005609e408682d10052083c01883ab07ca0332015d2fb0e861c343a4871d0e821c242958031001200a400a82830a8600ac94f822f0706119c1a084d907e2026c0a68eff1e620f4477b409b802a3c0477c83d11e81023e0c1928a805700540148283065a0024018929f07061362004c029003201c400a8009006e00ac6f48e370a6206cc3a38803011e09e417b8e38811f00240158029003201c471b91c31b2e00546f489b31b5900ae0388029001200542c687470f2200ac6cc8deb011e09e401b818507ce0a64714830f05ba0b7c1268ddc811f00540048071005637ac6cc80290a5600dc59b8dae80570ff40148009002a361c2c68747100614ac01b86a107ca23746c88d9b04f200dc6c091c10a0e37b41db4009841e01c4018800903ea1d043a487090e3a00ac00c8fed009e3b341f390d907e6439415b90cd072a224c41f90eb08d23d22015c031003200a400481f50e8e200c3a4873300a20ff400a8e8311ba3b3c13c85331c9d0026107807125f61d0c386800904f200ac0708071041e00a497d87430e1a09e4075874710061d043e4801905aa0b5c00a86b707e6023c1d5809b075a045408687131e72025424d839d258243b204dc3ab25f61d1c401852b00e202541ef408f9fd20ccc874402b801209e4014820f00e20ff435b92fb0e861c343a4871d0e821c242958031011e0fc406083ab0682035415b809a801301c410792fb0e921c74015810b0e861c343a087090a5600c401480151612066c00483ab068201c415c83b700aa085c911840b075a004c498925d14a100ae1fe800925f61d243998029041e00ac73685331c7d00ae01892fb0e821c243a1870d0e921c742958341009e30c472482b70055002600a802905060b5c15c86230011042e73a84551ca103ae7e983332141038676883331ce9035675c83331ce1033684894051f99026e35083e5022a0eb4758408f9cda0ccc751402b87ca392a014c23300e2006413b827521e207ec3a388030052023c2eb8019011e0ff4015408f802a38ec71b87d51bd500ae00a8d9b0faa361a014c277003201c413a90f103f61d0c38687490e3a1ccc00a802b01aa09d413b820f00e203341e78028805700642eb8277003201c413a90f103f61d0c38687490e3a0ff413b8275041e026c13a8277011e083c08d802a811f) (q (ReplayFast.packedGroup 6 0x8e081814a801f00040018015001308d413f4001804a006c02480250012003c9008049006200040128009004611ac02540258006005413f8233004a00c4024860b21f61d243d58023004e00ac1d88449080e4b442de40278006012400480250062182c87d87470f0200541088026804b000c00480490062182c87d87490f5600943a1870d0e3a005413f8301004608541cf91a307ba232c210804d25a204fc877806f059215d42288549299901360248003042a005400491a300460e7c1ee88cb084200c430590fb0e921eac01287430e1a1c7413f8301217a15d4228813f0a9201bca6682c88047008c00d8023001201249da80310006182c87d87490e3a1eac0128211027e047a012d05125a241ca011c00900924ed4018920b004643ec3a4871d004a480487b90a68097482c87d87410ed2000c10a8015204242ec0728720809300240008031000600541a6801908da085413f81fb00921d243a1871d0e1a468c025804d009e0f741d6800507e600642d88575027e10ec037404f80960024001800108da00648d1803103f61d1c401906f00ea41ca026c04b0012000c000846d0032468c01881fb0e861c343a4871d002a09fc1808191004600942ba84510a9204fc03782c908765332025c0030032002410a801507060f7469f4049800211b4023c003002a46da014c015046640aa013d05120423f7402390c0804b10b486640238062000c0fa87430e1a1d2438e87410e120024837852b20de0d0482c400d8546009a004c00900624cfc0008003002a003413f83cb004a024c02085e100520284a79822f00362fdc11080550046232c1dc856505da06e420688c5057a00fc30f81cb26d900fe3098179051d008e01383dd0266008c2278ca71f2900a6001801504fe0f2c1088028804b000c00a800d04fe0f2c0048031267e1d1c3c085310476006c01492232202088432b813f0b5a114416380490a8e1462006c23307fa000413d8003063a00fc1808027160201540048031267e1d0c386804b0422232c0e9800d084215d42d78024809700fc000827b001200c499f87470f02000c900804a807f08cc18d800104f60c040048031267e1d1c3c08003005215a4108803f0842041c096804d027e053a026c3a1009700547578e6f1d1239fc023c655027e4c5201fc171074e0302014c3830006005410a83dd01fd00260048003002a40ac00c82330bad00363a387810e921c7474881d3085a04fc75a80e5058d002600180010012005481180030032003402a8031267e1d0c386830104f60c74119802905fa15d2014c019000619ac21085af05fa0096001899908fe2d3a006c003069a0054006800520450036001801900624cfc3a1870d002a0fd4996846d04fe08cc0e940098006006400a902b0706000c10a801504660f741fe83c4800300c4001801504fa0a0418083cb03ea1d24399871d029200240c781e5004a0004007806d001a00a407380990422181a014c0150006002414083cb000208447a4400f80360e7a000c025000600240c78031002a0a041e581f50e921c74399827d0ad246a41cf806d0466003c0008f351166101c0dc4025800600240c78031002a07d43a487330032009481b88af1e91009600181490012063c0f28031002a0a041e581f50e921c7413e852b235208cc00780731d6e3cd40638c30801f000c0a48009031e079401881f50e921c7439983ab00da00047a280b51ca100260018149002a09f4004818f001e0094001818f0062005414081f50e921c743998029082a006c08c4029806207d43a4871d0e6610541d38019002a0dcc81740258842005e0f2830100060c6c18e82e700aa11fc4d684d3144d003e0048003006207d43a4871d0e660eac0c7803108290026004800f002e009400a8003046609f2012c003002a0a041e5821111f63ca200bc00302ca00c400a828103ea1d2438e80190a8610b4799814d0bad003e001801504fa08cc001801500120eac21081650a62052401881f50e861c3413e800f031e53b40f285af06360c7404c89b0801f000c0b28149006200540fa87430e1a09f41808d590cae53b42d681e5014e0b22004c003002a09f4007834d07da0022007c015000609f400780170032110a00bc003002a0a041e582111e51003e001801504fa003c1198028801f000c00a827d04660eac00181650a620524018801503ea1d0c38687490e3a09f4180802500de0c6c18e805505ce003c1fa809908fe26b2007c569018203b4a7640098466136a001c0710006003c95b87471006005c004827504f200dc71d80151bd60a6443f4009802e002413b8037000601c46d780151bd6003c29b84a52515002600b80710012011c8c5402ba5a2111a00bc213001e4adc3a3880300060024038801704ea09e490080150746441c81b8bab21dd005e109800f002e480413b800f0a6e000c0048071002a0e8c6ae9107011e40da00bc213001e480400a82830466003c004807100d5003e03880090006386401880152042084c107920b217a3f7487d804f0e821d243a187550eda1da438e870d2652080c14b8295193e003c119822f20fa3ff48a490af0ac230c4795400f801e42f49058e190062345400a90211d5a00fc47392f3196a16ec37985cf016602c4121880d0bca032c0d440038056012c0018275002e00dc0d9874104f2) (ReplayFast.packedGroup 6 0x3e0f281d7059e27ba006c003169a44b4049805505ae0c6c07982b9001a075402d803e801b024c02a82d7063603cc15c923908260794210803f03ae0bd2002c001079a3e3c1fd8e5a8007003c16a805505ae0ae40018233045e0014004c009009600046ed83a50026172469084568013113c0998001084201dc6ed80091b9236d40068589078e011c94f8dca800b000404982d704a20ae40278133009200fc1e683ed1f1d000e000800f05aa015416582d7041e0ae4001823b042e001403b8015009610dc09980270046360a00ac23b0002376c0048dc907f200349778a30801300041d58139001a3ba2002c00100aa079402680170266026400a8e5a8007003c16a82d7060209a413b8003000a002402540058002376c0028a3106c60eac1e382b707f100160008005001a3722002c0011bb6003400240038006079404c8009134626b44d7856d0245008e0008031027238f200ac0010656079400b9407134e225c7fb85c70b7649748c389f113921d8c34a862d03e1003e00782d500aa0b2c16b820f04a200540f18023045e4bdc985804f00c60ef40258043072e04bc3c74063a6160b2c22580630c460a0c43586b123921b041b480670a8a44c40c3828e80cf4c2c02182d10ce5018e12882d7009e01dc4f0816f065d013e0f2804f00b310e421d8a1e809f024c15c94bd007d008e00a800f05aa0b5c15c86a3042e008c026805b0095008e000800f0d46085c00a82d50572013401180f11c79008e000800f05720b5400a86a3042e0134225820f268200046ed83ff070604e47748ed307d23b8489882b724463b7c1368d4700460f8c38487f511e9013602a9113099e005e0f289a124ba26b200ac001001e0b5402a82d7041e0ae40998017012608bc97b8015077a00bc02195190092012c093894f0db6540c16980b906120c9a025c0012216370a024c25103ca00fc21d89a6802b000404981330706015416b82510572108401f8077002a37246e38db51b661624292854f008e372c1368db705be1cfc6e2846707ee36f2023c6510d3a114c4cc8161169d005603b813305ae000421082b91bb604e47748ed31daa1624292854f008e09b476b82df0e7e3b9423380151db9011e00081391dd2376c01183e3149e23d434e82dd0ffa2ecc4cc879300f900fe0f280a501761c9c3ce805713e217cc4f64017800204cc87886a3042e005c1de802f004e38f46c18c291cce39a472a80c10b9205b2013c001004e00c46e483f51b8500c60008ddb02723ba476982631dc5009e0f289a7013249744d0401780021a8c10b8133088a449c00b8d831cb639a401889a703ca497417340178002005c0138031800204e41c3402b8002009e1fc8dc8801f0b5402a820f045a08cc013800e804b07944d78a25145227bc0d58a08801f000413b82d704d2000c02d8773150e0c741c18029089600941ff802b001e376c6e48d9d1b9636dc6da8db31b7e162487985dd03da153c100873c8057000422583ad080e4aba012c31d04ee0094014c1e5013226c426689aa804f09a413b82330006009c23c40038002000c6c14027800208cc116827704d20b5410782b9004e00243b9402780020e0c1d68445002e00946ed800f1b9636dc6d985dd1095003e0008a871bb604e4002800f1dae0f8c76f81eb0b12177419f85d8804b00040118dc70ca2372a011c0011bb604e41ea401783ca02644d089ad0c5e269200ac00107ee3ba2007c0011ec63b5408d8f5a801300040048d8307ea3722004c00100060fd47d980058002064c0a38ee88007000471e8e6b1cae046c7334001800208dc00240018012005c001800f0796232c011856500be006c002809300020054119822f041a0154176827d006e093c47b81bb168a178414982bd007e072a011c017001e006c00483b8802f000c00783cb002a0f74001800f0796001400a801704fa010401185e129e5008e0028017045e000401b800f0036002407f920b03ee1d043aa815d001a026a00bc2330009003e02380048013000c0148005800a003c00a80030011003e0028019001d001600280ef0006085400a83dd0006001400b80210266000400a8caf046a08c413e827f006e043c29f943b0cb603fc1ae8023060e10840e680f70645005e00a8235204606d2002c003042a000400a8025000a005c0dc84070f61005e0028001018900160018215002e11b400a827f004a0d342b2805f041a0f74039800501b619ac9fa805a802f000c10a8015004a159402f820d00e6036c0128003042a00541ee80730292005c01c805a802f000400b81e8804b00040128c1901fe0ee4015800d01890096001802508da19ac0c881f70e821da400a827f06360c4c18e80550602000400593f5017a191c143872108d236541fe8e34804b43c401280270842005c015c0030002002c71b84831c41005e0018015029209f40698016804f00940018055002a09f418e831b06020524000800b0776022c009811503a20c62012c003002a09f418d8149050200041c183c5004a119c30f844f097a054a012c21f071a0e9470f400fa316000600180150002003c004c75b0011003e000823700060854000801501de0f74000801501de003c03d853f004204cc07f835d00461084a1d92df082e0732011c02102664b7c0018231042a07fc0108015046a09f4011819f00a9)))) (q (q (ReplayFast.packedGroup 6 0x1c0648016800b03bc001933301de0012000c0011a750136000842280970004922402f800200ba024c00110e1011e00083c6808b0004474404380024eaa01fc0011f2500b60008f72805700047be402980023dc2013c0011efd005e0008f50802300047c0400980023e42003c001079900160158005045e161a002c003005608bc00b821527ea00441c18007077202248e68565001200140138621283e05a40e740278002000c10a83b9077a0e0c0448011008e09cc0134009800208540038383011208bc1a48008800f08bc10a803f07762a242b28007035e0004022802f0052011c49a94210a86056c0e74007800208bc474802d0266016c003403f808606bc0008043084200bc02a803f08da011e000887125ea293a01fc25108b2252c0b580a50dde11dc01f80ba8087000447494b3005900fe0c2899c805b00040178055111a2f9407a88d68057005c001821527ea00441c186a300560ef41dc80890aca00b42f0809f013a04dc13e402d8002093c2108093000608540ff805504a200b4474930d006600dc0998621283e0a3c212844a806f293c52680c3080500ce09f8036805b09440f280a501761c8c8b58715048e1af417c89ed13ba0c0c8fc402b800200443518017000608540ff805527ea010c015912d0bc20274474827d03ca04dc22c8065057e05aa015c00100221a8c0178017000608549fa802b07762a242b2824f005a06bc014c0010052293a016c001049e0b4401788e9050a478c4468543022100ae000802f00aa1084015846d035e09fc438802d149e096407a402b8002094404988e903ca0294a5980bb111a501c4d38be501ea509423b401780064fd4008802b045e161c000800300224fd4015822f1cb2085c7b88055002e059c00088db035e00cc236837880670004222912709ad005e00088e902ca05fc00b402b80023dfc10a81ff00aa1a8c049802b225a178404f809d11d209f40f2813705ce2a240d184b4805700047bf802b0d460b4400080a8806300041e68ccd1f1d00b60008215005e0d3413f8871005a2a2412c8a4f24be02aa016c0672a324bdc35894032842293a015c3f71ee500a6236887080230c74001888700210096000819d01f500460008011000609c410a8233004a0ef41dc802785da23dc9574025800208cc18d801104f6000c0a488e903ca09c41808025004e06640148059000d00a6000913f11d21084014829a804f000447480291cb10096008846700aa08cc18d827b000605241388215060213a4011819901b600040018215029213a401188e903fe10842228025004e062c1df86570361009e0f280a5140e0b6c5054023800223a40f2800b1cb205947bd80b503823de40398f74803b02940aa401186360004001887102b200040018871046608b4189801d27ea0004137805510e208540ff8301278a043c008837f077e036c210844517c22e2c59a847f12f900460008215195606641dc8469002100760a48015800223a4140824b010d003e000844f086e2c12006c437000d002612692ae800f00040bd4003800609e413a826b0572002409882d7001e003400a939f1abe04340cb8309003a00042b0844f086e001c1da401d8002015411d821724ba1dfc0d79223255d005602a82d70262005411781d504f209d413594b5004d0056086827505ae04c4135810f278a000411d8055244600540d792ae802b07544f0801d17ee02dc185838e801b000c13a8279001e002409882d704d604cc00a800d045e04349e786e0801f00041f58022801b001408681330476488c006800f075600aa007c0e3001e1c4a00ac1330006002402a82d7041e09e413a826b05720e0c00a822f021a50fc01180278002043404982b90ac247dc5fb8127149a293c2018401036205843288b17073a0b7c7b14023800201441e68037116a3e4401984b2802b001408680010476488c0068015005628647d383db04c6398200ac00100aa04cc006943f0476085c86a8445001e00ac09a809700ae1e5c3ce916b002a485c3424015951a01a449d400f800218f432880d91f6d003600081b0801309d415c800f00120b5c16a81e503fa357c02a816100260dbc24e8a1e8013003c13c8275057204cc0048093021a0b5c16a802300920152004c133001e09e413a82b90476085c02a82d705aa00240068023021a0052011c00107d622d44fe40159e72269c2b69406801f09e413a826b001e008c117810d0082050c02a82d7041e0b54165856123ee4bdc00a878f00fe02049e280d110d61ac40d783211a620b941484023801e09d415c823b042e0b54086804c801f09d4099800f02820b5c02a8015800204341288093057215840248c13007d003e099827904ea09ac15c823b042e083c02a82d5001200040078dc9006e1a746e5400f800200341c1800f1cd23d640fc8fb6801f00040068383150e000491180050b5e286434e91b3005a39aa006c0011f6610fc7da400983ca289c92e89f08007000c0068b4d045e015416b831b05720024001800d169a03cc02a82d7041e003c0ea805b0096112c896809d013e0c6c079801d27260d9c175835b0772119c80c400f800600344db80010636012c057800f02724484774400f800212e46e4400d800603cc02a82d7057207945a68093001a005418d800f225a00fa007c00f03a9005621d84350025) (ReplayFast.packedGroup 5 0x3409993f5000a187c0c6834904b6001c103800f06b6042401a4007800a06340998007024a0c1a00ac0050002003402a93f5000608cc11a8313002a4d9c137827b0602004c2dd832b002e063401080490422203a010c01312e60074595401784f6004c09981150dde03e400b9287017e15a43138675174a090200ac2350466000c9b3801506020014000801300aa4fd400180451236278c00ec22308fd0056119831b062608d41808005001a04cc000811500aa4fd400180f926ce094400986ef0b7602fc022891b134600744e5400f860e342c0744001801e00640018005004a0014001800d001e00649fa83130636000413780308003037c00c81330002085402d8031008a47941c2824b0092021a007c00d27ea000c0028015008e00fc021803700360a140108079001e1b9496180fd015a0174203802711422bdc3b84027a5ee2542010c01500060034023801b01f2014c00fc15f23390056006813300aa4fd40018005060208cc116823506260c6c023803f008600dc00a801f08224c9a00ac0d7035a014c07e82e3080e1022007cc51003613e40b1919c801b00340028015004252ec0078114804b08540008cf108d2119c1424015804a01549fa8003000a0054013801920560854000805b19e2017c12c825b00660d6c4974033800a00bc0c084692965009e002804a802b00949fa8003000a0c4c18d831d00820064018827104de012400a40258006037c002803b27ea00941c48115000600e400d8021009a009c01984cd15f100ce0018025000a4fd402a803b00660e240df81c3060d00ce014803300ad00ee00180050076018a012d3f5004201540018005060208cc027806300ae0114012805880c7016c00c804a80b70854655800080b30084335846d06f9015e009891b03fa11fc4f1403b807608543358001008e119c678404f8c764fd40018005009e00e400d8211051a0114051404f807619ac1388030808308cc01080408097113c0214041800a0df201bc00b074200b2018c21507ba0002006c005089e08cc11a80050019009600c837c800701c41098002800b018c02780050b02009402b801b00b603bc00c827f008209741a781d925ea015402c810d006247dc98692f7020a01fc20f403184a2024c099930d0062012c01b4063809e0014012801b01de006402092f502010106031822f00b201040278005004a006c00c827f021a0b141b092f70679018e0278005004a006c07780190afe15ec13f823b01ba45b44a8405b84220012013c3f7004d00960028233003203bc0124059800a006c002801908f1015ea49804f8426001200bc27504f619aa003c32d00a2)) (q (ReplayFast.packedGroup 3 0x45400182810c520124125800e800f01540028001002616ec006813306564fd40018015000e002c004810d0052001408a83071e721c4c24d810f002209cc235862517ee23cc05b834507a6132c5ac40118052004c377827f25ea004412591510d26192c18b93828013001c08680050002002c0c68007002a015400681330006002400d8273055e005c1838bf70609005e0288657004100260c6811504fe4bd4125830700121954007cb2b16321e1c535400b8c3e000c00680f900a6005400f4007802a000400182850036001c0168165005600f410d87ad0e6a1c7c02284150015001e0018015050a006c13e824b0002) (q (ReplayFast.packedGroup 2 0x434389400b805e00140998115050a150c022875d1e710026002800300aa001c06f80190002004c1808233046a0024236804912e62cac010806108fd00261198301000a000c02a800d000e037c00c8001002613a49fa800904e2119c02282151236278c00e802280130c6c18980070032001400681330002) (ReplayFast.packedGroup 0 0x2800d0266000408a93f50006001c00c80df001200bc005846d0092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32664 : (runProg 6 (evenMask 217) (s32664,get4 s32664 0) p32664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h46 h68 h82 h84 h86 h88 h90 h106 h108 h110
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,Z7465,(R u1 Z3 1)⟩,⟨Z934,Z5030,Z934,Z934⟩,⟨Z1978,Z6038,Z1978,Z1978⟩,⟨(R Z2987 u26 26),(R Z6829 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4148 u96 96),Z7697,(R u65 Z225 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5183,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2229,(R Z6195 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3154 127),Z6964,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4698 u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1500,Z5630,Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6534,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),Z7100,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4889 u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1817,(R Z5829 u120 120),Z1817,Z1817⟩,⟨(R u84 Z2693 84),(R Z6713 u68 68),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3585,(R Z7237 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,Z7595,(R u65 Z26 65)⟩,⟨(R Z1046 u22 22),Z5052,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2030,Z6071,Z2030,Z2030⟩,⟨(R u90 Z3009 90),(R Z6854 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4358 u87 87) u120 120),Z7732,(R (R Z295 u72 72) u102 102)⟩,⟨Z1367,(R Z5448 u87 87),Z1367,Z1367⟩,⟨(R u44 Z2261 44),Z6246,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u46 Z3197 46),Z6990,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4746 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u86 Z1546 86),(R Z5706 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2540 113),Z6570,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,Z7126,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z730 15),(R Z4910 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1833 44),(R Z5861 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2745 113),(R Z6736 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7262 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3963 u120 120),Z7635,(R u65 Z66 65)⟩,⟨Z1145,(R Z5116 u96 96),Z1145,Z1145⟩,⟨Z2049,Z6099,Z2049,Z2049⟩,⟨(R u127 Z3061 127),Z6888,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4502 u120 120),Z7768,Z406⟩,⟨Z1413,(R Z5482 u87 87),Z1413,Z1413⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6344,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u63 Z3237 63),Z7015,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z594,(R (R Z4807 u72 72) u87 87),Z594,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5745 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),Z6617,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z7152,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4963 u87 87) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1873 38),(R (R Z5962 u68 68) u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2849 127),(R (R Z6756 u68 68) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,Z7329,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4070,Z7665,(R Z139 u68 68)⟩,⟨(R u90 Z1268 90),Z5149,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 Z2115 106),Z6140,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3112,(R Z6909 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z452 65),(R Z4552 u96 96),Z7821,(R u65 Z452 65)⟩,⟨Z1455,(R (R Z5507 u87 87) u120 120),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6459,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7045 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4855 u72 72) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z5778,Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z6650,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,(R Z7199 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z791 79),Z5001,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1930 38),(R Z6000 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2927 49),(R Z6808 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3745,Z7363,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3829,Z7567,(R u1 Z7 1)⟩,⟨(R u84 Z952 84),Z5034,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2006,Z6051,Z2006,Z2006⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6833 u68 68),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z4174,Z7703,(R u65 Z233 65)⟩,⟨Z1343,Z5188,Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R Z6203 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),Z6972,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4720,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1516,Z5652,Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7108,Z3318,Z3318⟩⟩,⟨⟨Z702,(R Z4893 u72 72),Z702,Z702⟩,⟨Z1821,Z5833,Z1821,Z1821⟩,⟨(R u49 Z2707 49),(R Z6719 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R Z7241 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7609,(R u65 Z34 65)⟩,⟨(R u86 Z1059 86),Z5056,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u38 Z2034 38),Z6076,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3019 63),(R Z6861 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4430,Z7740,(R u15 Z320 15)⟩,⟨Z1382,(R Z5453 u87 87),Z1382,Z1382⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6255,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨Z3214,Z6994,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z555 79),(R Z4750 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5714 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6579,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,Z7134,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z741 15),Z4916,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1837,Z5865,Z1837,Z1837⟩,⟨(R u38 Z2756 38),(R Z6740 u68 68),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3637,(R Z7271 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u72 72),Z7643,Z88⟩,⟨Z1155,Z5128,Z1155,Z1155⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z6118,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4530 u96 96),Z7779,(R u1 Z415 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5487 u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6410,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u63 Z3242 63),Z7021,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4812 u72 72) u87 87),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5749 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6622,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,Z7170,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z759 15),(R Z4980 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,(R Z5971 u68 68),Z1913,Z1913⟩,⟨Z2871,(R (R Z6762 u68 68) u82 82),Z2871,Z2871⟩,⟨Z3697,Z7336,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4079 u96 96),Z7671,(R Z162 u20 20)⟩,⟨(R u90 Z1315 90),(R Z5154 u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u106 Z2171 106),Z6147,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3120 u108 108),(R Z6915 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z481 u42 42),Z4626,Z7832,(R Z481 u42 42)⟩,⟨Z1466,Z5596,Z1466,Z1466⟩,⟨Z2454,Z6470,Z2454,Z2454⟩,⟨(R u127 Z3263 127),(R Z7051 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4860 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,Z5782,Z1797,Z1797⟩,⟨Z2647,Z6667,Z2647,Z2647⟩,⟨Z3553,(R Z7220 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5007 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1934 38),(R Z6007 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),(R Z6815 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3756,Z7381,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3842,Z7578,(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5044 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2015,Z6059,Z2015,Z2015⟩,⟨(R u106 Z2997 106),(R Z6839 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z244,Z4184,Z7711,Z244⟩,⟨Z1350,Z5192,Z1350,Z1350⟩,⟨(R u44 Z2247 44),(R Z6211 u82 82),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u46 Z3183 46),Z6979,(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩,⟨⟨Z512,(R Z4733 u72 72),Z512,Z512⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5659 u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),Z6558,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z7115,Z3324,Z3324⟩⟩,⟨⟨Z714,(R Z4899 u72 72),Z714,Z714⟩,⟨Z1825,Z5853,Z1825,Z1825⟩,⟨(R u113 Z2727 113),(R Z6723 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3602,(R Z7247 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7616,(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5092 u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u38 Z2041 38),Z6089,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3031 63),(R Z6867 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z354,(R Z4458 u120 120),Z7747,Z354⟩,⟨Z1389,(R (R Z5460 u87 87) u96 96),Z1389,Z1389⟩,⟨Z2338,Z6282,Z2338,Z2338⟩,⟨Z3225,Z7001,Z3225,Z3225⟩⟩,⟨⟨Z565,(R Z4758 u72 72),Z565,Z565⟩,⟨Z1619,(R Z5728 u96 96),Z1619,Z1619⟩,⟨(R u49 Z2548 49),Z6596,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,Z7139,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),Z4920,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1850,Z5871,Z1850,Z1850⟩,⟨(R Z2775 u22 22),(R Z6747 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3644,(R Z7277 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4018 u72 72),Z7650,(R u1 Z92 1)⟩,⟨(R Z1257 u26 26),(R Z5138 u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R u44 Z3085 44),Z6899,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4538 u96 96),Z7796,(R u65 Z434 65)⟩,⟨(R u84 Z1428 84),(R Z5498 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2364 46),Z6422,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3249 127),Z7036,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4838 u72 72) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 Z1752 106),Z5762,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2609 49),Z6627,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,(R Z7177 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z763 15),Z4987,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),(R Z5983 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2884 u24 24),(R Z6772 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3704,Z7350,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4106,Z7686,(R Z167 u20 20)⟩,⟨(R u90 Z1321 90),Z5167,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6163,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3124,Z6923,Z3124,Z3124⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4638 u120 120),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1479,(R Z5604 u96 96),Z1479,Z1479⟩,⟨(R (R Z2502 u108 108) u110 110),Z6490,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u63 Z3268 63),Z7066,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,(R (R Z4865 u72 72) u120 120),Z669,Z669⟩,⟨Z1801,(R Z5786 u120 120),Z1801,Z1801⟩,⟨(R Z2670 u20 20),Z6702,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3560,(R Z7227 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5011 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u46 (R u38 Z1938 38) 46),(R Z6023 u68 68),(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨(R u113 Z2952 113),(R Z6819 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3773,Z7424,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,Z7588,(R u65 Z21 65)⟩,⟨Z1037,(R Z5048 u120 120),Z1037,Z1037⟩,⟨Z2025,Z6066,Z2025,Z2025⟩,⟨(R u90 Z3004 90),(R Z6846 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4326 u87 87) u96 96),Z7717,(R u38 Z262 38)⟩,⟨Z1357,(R Z5442 u87 87),Z1357,Z1357⟩,⟨(R u44 Z2251 44),(R Z6227 u82 82),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3190,Z6983,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4740 u72 72) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u86 Z1535 86),Z5670,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2535 113),Z6563,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z7119,Z3352,Z3352⟩⟩,⟨⟨(R Z721 u110 110),(R Z4903 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u44 Z1829 44),(R Z5857 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2738 113),(R Z6729 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R Z7254 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,Z7631,(R u1 Z42 1)⟩,⟨(R u86 Z1122 86),(R Z5098 u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u38 Z2045 38),Z6094,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3050 127),(R Z6882 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4482,Z7753,(R Z376 u24 24)⟩,⟨Z1394,(R Z5469 u87 87),Z1394,Z1394⟩,⟨(R Z2343 u110 110),Z6310,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3229 u110 110),Z7008,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4765 u72 72) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1630 u24 24),(R Z5738 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2568 113),Z6604,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,Z7145,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),(R Z4958 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5955 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u63 Z2814 63),(R (R Z6752 u68 68) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,Z7297,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4042 u72 72),Z7658,(R u65 Z127 65)⟩,⟨(R u90 Z1262 90),(R Z5144 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2108 u42 42),Z6134,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3093,(R Z6905 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),(R Z4546 u96 96),Z7815,(R u65 Z446 65)⟩,⟨(R u90 Z1436 90),(R (R Z5503 u87 87) u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6446,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7041 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4848 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6643,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3522,(R Z7186 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z767 15),(R Z4991 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u46 (R u38 Z1926 38) 46),(R Z5994 u68 68),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u49 Z2917 49),(R Z6785 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3726,Z7354,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4130 u87 87),Z7690,(R u1 Z201 1)⟩,⟨(R u90 Z1330 90),Z5178,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6182 u82 82),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3140 63),Z6936,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4688,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1495,Z5613,Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z6506,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7075,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z682,(R Z4879 u72 72),Z682,Z682⟩,⟨Z1812,Z5824,Z1812,Z1812⟩,⟨(R u84 Z2682 84),Z6707,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3578,(R Z7231 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5017,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6031,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u113 Z2958 113),(R Z6823 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3797,Z7446,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7467,(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z5031,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2001,Z6042,Z2001,Z2001⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6830 u68 68),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z226 65),Z4150,Z7698,(R u65 Z226 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5184 u120 120),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2230,(R Z6198 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z6968,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4708,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1503,(R Z5640 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2524 49),Z6535,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),Z7105,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4890 u72 72),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1818,Z5830,Z1818,Z1818⟩,⟨(R Z2694 u120 120),(R (R Z6714 u68 68) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3586,(R Z7238 u82 82),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,Z7596,(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),Z5053,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z2031 38),Z6072,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6855 u68 68),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4366 u87 87),Z7734,(R u15 Z302 15)⟩,⟨Z1369,(R Z5450 u87 87),Z1369,Z1369⟩,⟨(R u44 Z2262 44),Z6250,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3199,Z6991,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z545 79),(R Z4747 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨Z2541,Z6572,Z2541,Z2541⟩,⟨Z3392,Z7128,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z731 15),Z4911,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,Z5862,Z1834,Z1834⟩,⟨Z2750,(R Z6737 u68 68),Z2750,Z2750⟩,⟨Z3620,(R Z7265 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3974 u72 72),Z7640,(R u65 Z68 65)⟩,⟨(R Z1151 u24 24),Z5117,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2050,Z6100,Z2050,Z2050⟩,⟨(R u127 Z3062 127),Z6889,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4506,Z7769,(R u1 Z408 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5483 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u46 Z2351 46),Z6346,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u63 Z3238 63),Z7016,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z603,(R (R Z4808 u72 72) u87 87),Z603,Z603⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5746 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z6618,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7155,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z754 79),(R Z4964 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R (R Z5963 u68 68) u82 82),Z1897,Z1897⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6757 u68 68) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3684,Z7331,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z146,Z4074,Z7666,Z146⟩,⟨(R u90 Z1271 90),Z5151,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u106 Z2116 106),Z6142,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3115,(R Z6910 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z455,Z4574,Z7822,Z455⟩,⟨Z1456,(R Z5508 u87 87),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6463,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7046 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z5779,Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z6651,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R Z7201 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5002 u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u38 Z1931 38),(R Z6002 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2929 49),(R Z6809 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3746,Z7368,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,Z7571,(R u1 Z8 1)⟩,⟨(R u84 Z953 84),Z5035,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2007,Z6054,Z2007,Z2007⟩,⟨Z2992,(R Z6836 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z237 65),Z4176,Z7705,(R u65 Z237 65)⟩,⟨Z1344,Z5189,Z1344,Z1344⟩,⟨(R Z2238 u108 108),(R Z6206 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),Z6973,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4722 u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5653 u96 96),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2528 113),Z6543,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z7109,Z3319,Z3319⟩⟩,⟨⟨Z703,(R Z4894 u72 72),Z703,Z703⟩,⟨Z1822,(R Z5835 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2713 49),(R Z6720 u68 68),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3596,(R Z7242 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7611,Z35⟩,⟨(R Z1075 u87 87),(R Z5089 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2038,Z6078,Z2038,Z2038⟩,⟨(R u63 Z3024 63),(R Z6862 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4438,Z7741,(R u79 Z341 79)⟩,⟨Z1383,(R (R Z5454 u87 87) u96 96),Z1383,Z1383⟩,⟨(R u44 (R Z2268 u42 42) 44),Z6262,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨Z3216,Z6998,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4753 u72 72) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5715 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z6590,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,Z7135,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z742 79),Z4917,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 Z1838 44),(R Z5866 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2764,(R Z6741 u68 68),Z2764,Z2764⟩,⟨Z3639,(R Z7272 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4006 u72 72) u96 96),Z7644,(R u1 Z89 1)⟩,⟨Z1235,Z5134,Z1235,Z1235⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z6119,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u44 Z3074 44),Z6893,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4532 u96 96),Z7781,(R u1 Z423 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5495 u87 87),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u46 Z2358 46),Z6411,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3244 63),Z7024,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4827 u72 72) u96 96),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5750 u96 96) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6623,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,Z7171,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z760 15),Z4981,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R Z5978 u68 68),Z1917,Z1917⟩,⟨(R Z2881 u24 24),(R (R Z6763 u68 68) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3699,Z7343,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4080 u96 96),Z7672,(R Z164 u20 20)⟩,⟨(R u90 Z1317 90),Z5155,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u106 Z2172 106),Z6158,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3121 u108 108),(R Z6916 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4630,Z7840,(R (R Z482 u26 26) u42 42)⟩,⟨Z1470,Z5597,Z1470,Z1470⟩,⟨(R u46 (R u44 Z2465 44) 46),Z6482,(R u46 (R u44 Z2465 44) 46),(R u46 (R u44 Z2465 44) 46)⟩,⟨Z3264,(R Z7052 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4862 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1798,(R Z5783 u120 120),Z1798,Z1798⟩,⟨Z2652,Z6668,Z2652,Z2652⟩,⟨Z3555,(R Z7224 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5008 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z6018 u68 68),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R u113 Z2943 113),(R Z6816 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3763,Z7382,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,Z7579,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5045,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2016,Z6062,Z2016,Z2016⟩,⟨(R u90 Z2998 90),(R Z6840 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z247,Z4186,Z7712,Z247⟩,⟨Z1351,(R (R Z5432 u87 87) u96 96),Z1351,Z1351⟩,⟨(R u44 Z2248 44),(R Z6222 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3184,Z6980,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4736 u72 72) u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5660 u96 96) u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2532 113),Z6559,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z7116,Z3325,Z3325⟩⟩,⟨⟨Z718,(R Z4900 u72 72),Z718,Z718⟩,⟨(R u44 Z1826 44),(R Z5854 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2731 113),(R Z6724 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3604,(R Z7248 u82 82),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7617,(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5094 u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u38 Z2042 38),Z6090,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3037 63),(R Z6868 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z364,Z4462,Z7748,Z364⟩,⟨Z1390,(R (R Z5462 u87 87) u96 96),Z1390,Z1390⟩,⟨Z2339,Z6286,Z2339,Z2339⟩,⟨(R Z3226 u110 110),Z7002,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z573,(R Z4760 u72 72),Z573,Z573⟩,⟨(R Z1627 u24 24),(R (R Z5729 u96 96) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),Z6598,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,Z7142,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R Z4953 u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1856,(R Z5872 u120 120),Z1856,Z1856⟩,⟨(R u86 Z2788 86),(R (R Z6748 u68 68) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3645,(R Z7290 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4026 u72 72),Z7652,(R u1 Z102 1)⟩,⟨(R Z1259 u26 26),(R Z5140 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2104 u42 42),Z6129,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,Z6900,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R Z4540 u96 96),Z7800,(R u65 Z437 65)⟩,⟨(R u84 Z1429 84),(R Z5499 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6426,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u127 Z3250 127),(R Z7037 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4839 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u106 Z1753 106),Z5763,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2610 49),Z6628,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,(R Z7179 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z764 15),(R Z4988 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),(R Z5986 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2885 u24 24),(R Z6781 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3706,Z7351,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z194,(R Z4110 u120 120),Z7687,Z194⟩,⟨(R u90 Z1324 90),(R Z5169 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6164,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3127 63),Z6925,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z486,Z4678,Z486,Z486⟩,⟨Z1490,(R (R Z5605 u96 96) u120 120),Z1490,Z1490⟩,⟨(R (R Z2503 u108 108) u110 110),Z6494,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3269 63),Z7067,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R Z4866 u72 72),Z671,Z671⟩,⟨Z1808,(R Z5787 u120 120),Z1808,Z1808⟩,⟨(R Z2671 u20 20),Z6703,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3561,(R Z7228 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5013,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z6026 u68 68),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R u113 Z2953 113),(R Z6820 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3774,Z7431,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7589,(R u65 Z22 65)⟩,⟨Z1038,Z5049,Z1038,Z1038⟩,⟨Z2027,Z6067,Z2027,Z2027⟩,⟨(R u106 Z3005 106),(R Z6847 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4328 u87 87) u96 96),Z7720,(R Z268 u22 22)⟩,⟨Z1361,(R (R Z5443 u87 87) u96 96),Z1361,Z1361⟩,⟨(R u44 Z2252 44),(R Z6230 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u46 Z3194 46),Z6984,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4741 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5671,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2536 113),Z6564,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3355,Z7120,Z3355,Z3355⟩⟩,⟨⟨(R Z722 u110 110),(R Z4906 u87 87),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1830,Z5858,Z1830,Z1830⟩,⟨(R u113 Z2739 113),(R Z6730 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7255 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3895 u72 72),Z7632,(R u1 Z43 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5099 u87 87) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u38 Z2046 38),Z6095,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3051 127),(R Z6883 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4490,Z7757,(R Z377 u24 24)⟩,⟨Z1400,(R (R Z5470 u87 87) u120 120),Z1400,Z1400⟩,⟨(R Z2344 u110 110),Z6311,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3232 63),Z7009,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4766 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1631 u24 24),(R Z5739 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2569 113),Z6606,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,Z7149,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z750 79),(R Z4960 u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5956 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u63 Z2815 63),(R (R Z6753 u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,Z7321,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4046 u72 72),Z7659,(R u65 Z128 65)⟩,⟨(R u90 Z1264 90),(R (R Z5145 u96 96) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 Z2110 106),Z6135,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3099,(R Z6906 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),(R Z4548 u96 96),Z7816,(R u65 Z447 65)⟩,⟨(R u84 Z1440 84),(R Z5504 u87 87),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6454,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7042 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4849 u72 72) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1770,Z5775,Z1770,Z1770⟩,⟨(R u113 Z2624 113),Z6646,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R Z7189 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z768 15),Z4992,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1927 38),(R Z5995 u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2920 49),(R Z6790 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,Z7355,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4138,Z7694,(R u1 Z211 1)⟩,⟨(R u90 Z1333 90),Z5179,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2189,(R Z6183 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6937,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4692,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1496,(R Z5614 u120 120),Z1496,Z1496⟩,⟨(R u49 Z2511 49),Z6507,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7080,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z683,(R (R Z4880 u72 72) u120 120),Z683,Z683⟩,⟨Z1813,(R Z5825 u120 120),Z1813,Z1813⟩,⟨(R u84 Z2683 84),Z6710,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3579,(R Z7232 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5018 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z1943 38),Z6032,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2961,(R Z6826 u68 68),Z2961,Z2961⟩,⟨Z3799,Z7450,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z7486,(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z5032,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2002,Z6043,Z2002,Z2002⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6831 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4168,Z7699,(R u65 Z227 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5185,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2235,(R Z6199 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3163 127),Z6970,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4710 u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1504,Z5648,Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7106,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z4891 u72 72) u120 120),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1819,Z5831,Z1819,Z1819⟩,⟨Z2700,(R Z6715 u68 68),Z2700,Z2700⟩,⟨Z3589,(R Z7239 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,Z7598,(R u65 Z29 65)⟩,⟨(R u86 Z1057 86),(R Z5054 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z2032 38),Z6074,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6856 u68 68),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4422,Z7738,(R u15 Z308 15)⟩,⟨Z1371,(R (R Z5451 u87 87) u120 120),Z1371,Z1371⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6253,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3208,Z6992,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4748 u72 72) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5711 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6575,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,Z7129,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z732 15),Z4913,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1835 44),(R Z5863 u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2753,(R Z6738 u68 68),Z2753,Z2753⟩,⟨Z3632,(R Z7269 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3978 u72 72),Z7641,(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),Z5125,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2061,(R Z6102 u82 82),Z2061,Z2061⟩,⟨(R u127 Z3063 127),Z6890,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4514 u96 96),Z7773,(R u1 Z411 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5484 u87 87),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u46 Z2352 46),Z6347,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3239 63),Z7019,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4809 u72 72) u87 87),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5747 u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u82 82),Z6619,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3491,Z7156,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z757 79),(R Z4965 u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z5966 u68 68),Z1911,Z1911⟩,⟨Z2860,(R (R Z6758 u68 68) u82 82),Z2860,Z2860⟩,⟨Z3686,Z7332,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z152,(R Z4077 u96 96),Z7667,Z152⟩,⟨Z1277,Z5152,Z1277,Z1277⟩,⟨Z2135,Z6143,Z2135,Z2135⟩,⟨(R Z3118 u108 108),(R Z6911 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z459,(R Z4578 u120 120),Z7830,Z459⟩,⟨Z1464,(R Z5587 u96 96),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6466,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7047 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4857 u72 72) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,(R Z5780 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2636 113),Z6662,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R Z7216 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z811,(R Z5004 u96 96),Z811,Z811⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z6003 u68 68),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u49 Z2930 49),(R Z6810 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3747,Z7377,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,Z7575,(R u1 Z9 1)⟩,⟨(R Z969 u87 87),Z5042,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2009,Z6055,Z2009,Z2009⟩,⟨(R u106 Z2994 106),(R Z6837 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4178 u120 120),Z7709,(R u65 Z238 65)⟩,⟨Z1345,(R Z5190 u120 120),Z1345,Z1345⟩,⟨(R Z2240 u108 108),(R Z6207 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,Z6974,Z3175,Z3175⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4726 u120 120),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5655 u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),Z6546,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7110,Z3320,Z3320⟩⟩,⟨⟨Z708,(R (R Z4895 u72 72) u120 120),Z708,Z708⟩,⟨(R u44 Z1823 44),(R Z5836 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2718 49),(R Z6721 u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3598,(R Z7245 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,Z7612,(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5090 u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2039,Z6079,Z2039,Z2039⟩,⟨(R u63 Z3025 63),(R Z6863 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4446,Z7745,(R u79 Z344 79)⟩,⟨Z1387,(R (R Z5458 u87 87) u96 96),Z1387,Z1387⟩,⟨Z2295,Z6266,Z2295,Z2295⟩,⟨Z3221,Z6999,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z557 79),(R Z4756 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5716 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6591,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,Z7136,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),(R Z4918 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1845,Z5868,Z1845,Z1845⟩,⟨(R u38 Z2765 38),(R Z6745 u68 68),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3641,(R Z7275 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4008 u72 72) u96 96),Z7645,(R u1 Z90 1)⟩,⟨Z1248,(R Z5135 u120 120),Z1248,Z1248⟩,⟨(R (R Z2081 u72 72) u120 120),Z6122,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3080,Z6894,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z424 1),(R Z4534 u96 96),Z7794,(R u1 Z424 1)⟩,⟨(R u90 Z1423 90),(R (R Z5496 u87 87) u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6414,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u63 Z3247 63),Z7034,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4828 u72 72),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1712,(R (R Z5751 u96 96) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6624,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7172,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z761 15),Z4983,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R Z5979 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2882 u24 24),(R Z6768 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3701,Z7345,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4098,Z7676,(R Z165 u20 20)⟩,⟨(R u90 Z1318 90),Z5156,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u106 Z2182 106),Z6159,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3122 u108 108),Z6921,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4634,Z7842,(R (R Z483 u26 26) u42 42)⟩,⟨Z1471,(R Z5598 u96 96),Z1471,Z1471⟩,⟨(R u46 (R u44 Z2467 44) 46),Z6483,(R u46 (R u44 Z2467 44) 46),(R u46 (R u44 Z2467 44) 46)⟩,⟨(R u63 Z3265 63),Z7057,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4863 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,Z5784,Z1799,Z1799⟩,⟨Z2664,Z6670,Z2664,Z2664⟩,⟨Z3557,(R Z7225 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5009 u96 96) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1936 38),(R Z6019 u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2946 113),(R Z6817 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3765,Z7395,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,Z7585,(R u65 Z19 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z5046,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2019,Z6063,Z2019,Z2019⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6841 u68 68),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u38 Z256 38),Z4188,Z7715,(R u38 Z256 38)⟩,⟨Z1355,(R Z5433 u87 87),Z1355,Z1355⟩,⟨(R u44 Z2249 44),(R Z6223 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3186,Z6981,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z519 15),(R Z4738 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1532 90),(R Z5661 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2533 113),Z6561,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,Z7117,Z3328,Z3328⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4901 u72 72) u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u44 Z1827 44),Z5855,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2732 113),(R Z6725 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,(R Z7249 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,Z7622,(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5096 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u38 Z2043 38),Z6091,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3045 127),(R Z6872 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z366,(R Z4470 u96 96),Z7751,Z366⟩,⟨Z1392,(R (R Z5463 u87 87) u96 96),Z1392,Z1392⟩,⟨Z2340,Z6288,Z2340,Z2340⟩,⟨(R Z3227 u110 110),Z7006,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4762 u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1628 u24 24),(R Z5730 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),Z6599,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,Z7143,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R Z4954 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1865 u108 108),Z5915,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u86 Z2797 86),(R (R Z6749 u68 68) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3647,(R Z7291 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4034 u72 72),Z7653,(R u1 Z104 1)⟩,⟨(R Z1260 u26 26),(R Z5142 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2105 u42 42),Z6130,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u44 Z3087 44),(R Z6901 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4542 u96 96) u120 120),Z7801,(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5501 u87 87),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u46 (R Z2371 u42 42) 46),Z6438,(R u46 (R Z2371 u42 42) 46),(R u46 (R Z2371 u42 42) 46)⟩,⟨(R u127 Z3251 127),(R Z7038 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4843 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1758 106),Z5764,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2621 113),Z6631,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R Z7180 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z765 15),Z4989,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R Z5990 u68 68),Z1923,Z1923⟩,⟨Z2912,(R Z6782 u68 68),Z2912,Z2912⟩,⟨Z3724,Z7352,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4114,Z7688,(R u1 Z199 1)⟩,⟨(R u90 Z1326 90),Z5170,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6166,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3128 63),Z6930,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4682 u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1491,(R Z5606 u96 96),Z1491,Z1491⟩,⟨(R Z2505 u108 108),Z6495,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3270 63),Z7072,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z677,(R Z4867 u72 72),Z677,Z677⟩,⟨Z1809,Z5788,Z1809,Z1809⟩,⟨(R Z2672 u20 20),Z6704,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3572,(R Z7229 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5015,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1940 38),(R Z6027 u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2955 113),(R Z6821 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3793,Z7433,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7590,(R u65 Z24 65)⟩,⟨(R Z1044 u22 22),Z5050,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2028,Z6068,Z2028,Z2028⟩,⟨(R u90 Z3006 90),(R Z6849 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4350 u87 87),Z7730,(R u86 Z281 86)⟩,⟨Z1364,(R Z5444 u87 87),Z1364,Z1364⟩,⟨(R u44 Z2259 44),(R Z6231 u82 82),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3195,Z6985,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z539 79),(R Z4743 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5686,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2537 113),Z6566,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,Z7121,Z3357,Z3357⟩⟩,⟨⟨(R Z723 u110 110),Z4908,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1831,Z5859,Z1831,Z1831⟩,⟨(R u113 Z2743 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z7256 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3931 u96 96),Z7633,(R u1 Z44 1)⟩,⟨Z1141,(R Z5100 u87 87),Z1141,Z1141⟩,⟨Z2047,Z6096,Z2047,Z2047⟩,⟨(R u127 Z3056 127),(R Z6884 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4494,Z7766,(R Z378 u24 24)⟩,⟨Z1401,(R Z5471 u87 87),Z1401,Z1401⟩,⟨(R Z2345 u110 110),Z6318,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3234 63),Z7013,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4767 u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5741 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6607,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,Z7150,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),(R Z4961 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5958 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u63 Z2826 63),(R (R Z6754 u68 68) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,Z7322,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,Z7660,(R u65 Z129 65)⟩,⟨(R u90 Z1265 90),(R Z5146 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2112 106),Z6138,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3106,(R Z6907 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z449 65),(R Z4550 u96 96),Z7817,(R u65 Z449 65)⟩,⟨Z1447,(R Z5505 u87 87),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6455,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7043 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4851 u72 72) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,(R Z5776 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z6647,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R Z7191 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z785 79),(R Z4999 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1928 38),(R Z5998 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2921 49),(R Z6791 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3730,Z7360,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4142,Z7695,(R u1 Z213 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5180 u120 120),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2191 44),(R Z6186 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3152 127),Z6960,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z496,Z4694,Z496,Z496⟩,⟨Z1497,Z5615,Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6522,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z7097,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z685,(R Z4881 u72 72),Z685,Z685⟩,⟨Z1814,Z5826,Z1814,Z1814⟩,⟨(R u84 Z2688 84),Z6711,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3581,(R Z7235 u82 82),Z3581,Z3581⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5019,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u46 (R u38 Z1944 38) 46),(R Z6034 u82 82),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨Z2965,(R Z6827 u68 68),Z2965,Z2965⟩,⟨Z3800,Z7451,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,Z7488,(R u1 Z6 1)⟩,⟨(R u84 Z951 84),(R Z5033 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2004,Z6050,Z2004,Z2004⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6832 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z232 65),Z4172,Z7702,(R u65 Z232 65)⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z6202 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z6971,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4714,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1510,(R Z5650 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,Z7107,Z3317,Z3317⟩⟩,⟨⟨Z692,(R Z4892 u72 72),Z692,Z692⟩,⟨(R u44 Z1820 44),(R Z5832 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2706 49),(R Z6718 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R Z7240 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,Z7604,(R u65 Z31 65)⟩,⟨(R u86 Z1058 86),(R Z5055 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z2033 38),Z6075,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3018,(R Z6860 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4426 u96 96),Z7739,(R u15 Z309 15)⟩,⟨Z1381,(R Z5452 u87 87),Z1381,Z1381⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6254,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3210,Z6993,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z551 79),(R Z4749 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5713 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6578,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,Z7130,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z734 15),Z4915,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 Z1836 44),Z5864,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2755,(R Z6739 u68 68),Z2755,Z2755⟩,⟨Z3633,(R Z7270 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z3998 u72 72),Z7642,(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1154 u24 24),Z5126,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6106,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3068,Z6891,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4522 u96 96),Z7774,(R u1 Z414 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5486 u87 87),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6406,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u63 Z3241 63),Z7020,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z4811 u72 72) u87 87),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5748 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6620,Z2594,Z2594⟩,⟨Z3493,Z7157,Z3493,Z3493⟩⟩,⟨⟨Z758,Z4979,Z758,Z758⟩,⟨Z1912,(R Z5970 u68 68),Z1912,Z1912⟩,⟨Z2870,(R (R Z6761 u68 68) u82 82),Z2870,Z2870⟩,⟨Z3688,Z7333,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z159,(R Z4078 u96 96),Z7670,Z159⟩,⟨Z1287,Z5153,Z1287,Z1287⟩,⟨(R u106 Z2170 106),Z6146,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3119,(R Z6914 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R Z480 u26 26),Z4581,Z7831,(R Z480 u26 26)⟩,⟨Z1465,Z5588,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6467,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7050 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4858 u72 72) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,Z5781,Z1796,Z1796⟩,⟨Z2645,Z6663,Z2645,Z2645⟩,⟨Z3543,(R Z7217 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5006 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z6006 u68 68),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u49 Z2932 49),(R Z6811 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3749,Z7380,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,Z7577,(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5043,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2010,Z6058,Z2010,Z2010⟩,⟨(R u90 Z2995 90),(R Z6838 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4182,Z7710,(R u65 Z239 65)⟩,⟨Z1349,(R Z5191 u120 120),Z1349,Z1349⟩,⟨Z2241,(R Z6210 u82 82),Z2241,Z2241⟩,⟨Z3177,Z6975,Z3177,Z3177⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4732,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5658 u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),Z6547,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,Z7111,Z3323,Z3323⟩⟩,⟨⟨Z709,(R (R Z4898 u72 72) u120 120),Z709,Z709⟩,⟨Z1824,Z5837,Z1824,Z1824⟩,⟨(R u49 Z2719 49),(R Z6722 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3601,(R Z7246 u82 82),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7615,(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5091 u87 87) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2040,Z6080,Z2040,Z2040⟩,⟨(R u63 Z3030 63),(R Z6866 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4454,Z7746,(R (R Z349 u72 72) u87 87)⟩,⟨Z1388,(R (R Z5459 u87 87) u96 96),Z1388,Z1388⟩,⟨(R u46 Z2300 46),Z6270,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R Z3224 u110 110),Z7000,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z562,(R (R Z4757 u72 72) u96 96),Z562,Z562⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5727 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6595,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,Z7138,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z744 79),Z4919,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1847,(R Z5869 u120 120),Z1847,Z1847⟩,⟨(R u38 Z2767 38),(R Z6746 u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3642,(R Z7276 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4010 u72 72),Z7649,(R u1 Z91 1)⟩,⟨(R Z1256 u26 26),Z5136,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6123,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u44 Z3083 44),Z6898,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4536 u96 96),Z7795,(R u1 Z426 1)⟩,⟨(R u90 Z1424 90),(R Z5497 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6418,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u127 Z3248 127),Z7035,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R Z4836 u72 72),Z618,Z618⟩,⟨(R Z1736 u42 42),(R Z5752 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2598 49),Z6626,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R Z7176 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z762 15),Z4985,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R Z5982 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2883 u24 24),(R Z6769 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3703,Z7346,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4100,Z7685,(R Z166 u20 20)⟩,⟨(R u90 Z1320 90),Z5166,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6162,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R Z3123 u108 108),Z6922,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4636,Z7852,(R (R Z484 u26 26) u42 42)⟩,⟨Z1478,(R Z5600 u96 96),Z1478,Z1478⟩,⟨(R (R Z2501 u108 108) u110 110),Z6487,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u63 Z3266 63),Z7058,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4864 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1800,Z5785,Z1800,Z1800⟩,⟨Z2668,Z6671,Z2668,Z2668⟩,⟨Z3559,(R Z7226 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5010 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1937 38),(R Z6022 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2947 113),(R Z6818 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3767,Z7397,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,Z7586,(R u65 Z20 65)⟩,⟨Z1023,Z5047,Z1023,Z1023⟩,⟨Z2024,Z6064,Z2024,Z2024⟩,⟨(R u106 Z3003 106),(R Z6845 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z258,(R Z4322 u87 87),Z7716,Z258⟩,⟨Z1356,(R Z5441 u87 87),Z1356,Z1356⟩,⟨(R u44 Z2250 44),(R Z6226 u82 82),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u46 Z3187 46),Z6982,(R u46 Z3187 46),(R u46 Z3187 46)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4739 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1534 86),(R Z5662 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2534 113),Z6562,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z7118,Z3351,Z3351⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4902 u72 72) u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1828,Z5856,Z1828,Z1828⟩,⟨(R u113 Z2733 113),(R Z6728 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,(R Z7250 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z7630,(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5097 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u38 Z2044 38),Z6092,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3049 127),(R Z6881 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4474,Z7752,(R Z374 u24 24)⟩,⟨Z1393,(R Z5468 u87 87),Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z6290,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3228 u110 110),Z7007,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z579,(R Z4764 u72 72),Z579,Z579⟩,⟨Z1629,(R Z5731 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2551 49),Z6603,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z7144,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4955 u87 87) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5954 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6751 u68 68) u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3649,(R Z7292 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4038 u72 72) u120 120),Z7657,(R u65 Z126 65)⟩,⟨Z1261,(R Z5143 u96 96),Z1261,Z1261⟩,⟨(R Z2107 u42 42),Z6131,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u44 Z3091 44),(R Z6904 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4544 u96 96) u120 120),Z7805,(R u65 Z441 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5502 u87 87),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2401,Z6444,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z7040 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4846 u72 72) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1761 u102 102),(R Z5765 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2622 113),Z6642,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3521,(R Z7181 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z766 15),Z4990,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1925 38),(R Z5991 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2914 49),(R Z6783 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3725,Z7353,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4120,Z7689,(R u1 Z200 1)⟩,⟨(R u90 Z1327 90),Z5171,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6170 u82 82),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3137 63),Z6931,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4686,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1494,(R Z5607 u96 96),Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z6503,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z7073,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u46 Z681 46),(R Z4877 u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1811,Z5823,Z1811,Z1811⟩,⟨(R Z2673 u20 20),Z6706,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3575,(R Z7230 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5016,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u46 (R u38 Z1941 38) 46),Z6030,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u113 Z2956 113),(R Z6822 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3794,Z7445,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z7594,(R u65 Z25 65)⟩,⟨(R Z1045 u22 22),(R Z5051 u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2029,Z6070,Z2029,Z2029⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6853 u68 68),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4354 u87 87),Z7731,(R u86 Z290 86)⟩,⟨Z1366,(R Z5446 u87 87),Z1366,Z1366⟩,⟨(R u44 Z2260 44),Z6242,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u46 Z3196 46),Z6989,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4745 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1545 90),Z5704,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2538 113),Z6567,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,Z7125,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),Z4909,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1832 44),(R Z5860 u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2744 113),(R Z6732 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7258 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3959,Z7634,(R u1 Z45 1)⟩,⟨Z1142,(R Z5101 u87 87),Z1142,Z1142⟩,⟨Z2048,Z6098,Z2048,Z2048⟩,⟨(R u127 Z3057 127),Z6885,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4498,Z7767,(R Z379 u24 24)⟩,⟨Z1404,(R Z5472 u87 87),Z1404,Z1404⟩,⟨Z2347,Z6338,Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z7014,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4801 u72 72) u87 87),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5742 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z6608,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,Z7151,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z752 79),(R Z4962 u87 87),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,(R Z5959 u68 68),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R Z6755 u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,Z7325,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,Z7664,(R u65 Z130 65)⟩,⟨(R u90 Z1267 90),(R Z5147 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 Z2113 106),Z6139,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3108,(R Z6908 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),(R Z4551 u96 96),Z7820,(R u65 Z450 65)⟩,⟨Z1452,(R (R Z5506 u87 87) u120 120),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6458,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7044 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4853 u72 72) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z5777,Z1787,Z1787⟩,⟨(R u113 Z2633 113),Z6648,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7195 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z788 79),Z5000,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5999 u68 68),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u49 Z2926 49),(R Z6807 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3732,Z7361,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4146 u96 96),Z7696,(R u65 Z221 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5181,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2215,(R Z6194 u82 82),Z2215,Z2215⟩,⟨(R u127 Z3153 127),Z6961,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4696,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1499,Z5616,Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z6527,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z7098,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R Z4882 u72 72),Z688,Z688⟩,⟨Z1815,Z5828,Z1815,Z1815⟩,⟨(R u84 Z2689 84),Z6712,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3582,(R Z7236 u82 82),Z3582,Z3582⟩⟩,⟨⟨Z917,Z5020,Z917,Z917⟩,⟨Z1977,(R Z6035 u82 82),Z1977,Z1977⟩,⟨(R Z2986 u42 42),(R Z6828 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3813,Z7452,Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32664 ok32664)
