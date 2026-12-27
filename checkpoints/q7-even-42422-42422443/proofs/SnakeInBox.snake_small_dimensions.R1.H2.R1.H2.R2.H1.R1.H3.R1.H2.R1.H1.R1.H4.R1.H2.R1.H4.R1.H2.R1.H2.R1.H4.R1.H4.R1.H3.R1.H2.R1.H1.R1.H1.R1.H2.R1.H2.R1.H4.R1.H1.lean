import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s34220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 936856484028481548) (lf 57349)) (node (lf 2214830105) (lf 7895909104260166680592) (lf 2214830105) (lf 2214830105)) (node (lf 44535388921869) (lf 1134992876326420508) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 9150548933142830039098) (lf 16040960235) (lf 16040960235))) (node (node (lf 92368171745412) (lf 3277139) (lf 8560226092389193351210) (lf 92368171745412)) (node (lf 12550791339) (lf 1116971880478736400) (lf 12550791339) (lf 12550791339)) (node (lf 133605092909203) (lf 954855485617012776) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011597586640) (lf 1135043453861691468) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114909770817673) (lf 107212047810576) (lf 1062957276816310332) (lf 114909770817673)) (node (lf 31339772796967) (lf 1116988373152940056) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1116988373153153070) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 891794096455729172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959660571) (lf 954870335869190202) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 1135024762163740696) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 963886874261880884) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 747672308155727880) (lf 2056431) (lf 2056431)))) (node (node (node (lf 873778601320824964) (lf 3326257) (lf 107762072027156) (lf 873778601320824964)) (node (lf 1368103) (lf 8855193839290336739344) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 1008923974744850460) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408012) (lf 136347495530568) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 108864805060656) (lf 7453250302387237781643)) (node (lf 129754989936780) (lf 9298113855443775946768) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510330785989) (lf 8855392010868080934952) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329415221) (lf 9150566961834990714964) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013723795) (lf 13086851096) (lf 1098989372907094090) (lf 12013723795)) (node (lf 1107986125593821334) (lf 954863182198259736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 9298113871936450363438) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 107764085678130) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 15033983052) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 7822176177757792567324) (lf 1728707) (lf 1728707)) (node (lf 1908965) (lf 9297996782744185028662) (lf 1908965) (lf 1908965)) (node (lf 2105569) (lf 6936777487219280986120) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 990899680093896724) (lf 2617319431)) (node (lf 1035927981531660455) (lf 837748699420852240) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535523123217) (lf 7895990182247599030312) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194343) (lf 1080981565829988424) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3441009) (lf 1099008059235991600) (lf 1171471)) (node (lf 62125695639569) (lf 819740897712504856) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 837765192095268910) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 1117015867520909402) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980732527781374738436) (lf 963877533110681628) (lf 8117504250012521594950) (lf 83418980732527781374738436)) (node (lf 136351858475176) (lf 5100863512) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890928797) (lf 954863182198259764) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067245805) (lf 122610312052828) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719763613) (lf 123159933640794) (lf 121508719763613) (lf 121508719763613)) (node (lf 1035945575865442498) (lf 8855220867485170778140) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 9298086854736732602422) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 1044942874817134600) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 8707664934791293583398) (lf 13745036271621)) (node (lf 12416524455) (lf 837748700360425488) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898670224) (lf 819747496258879528) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225344864161882050265136) (lf 123159530078284) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 26939175854089) (lf 3391869) (lf 8707908135768241799218) (lf 26939175854089)) (node (lf 133053390676114) (lf 92363808899096) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120885273) (lf 9150404811357684154414) (lf 8120885273) (lf 8120885273)) (node (lf 16577880247) (lf 122608700981260) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 116561319460916) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 954876376337989656) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 113254932742196) (lf 1827023) (lf 1827023)) (node (lf 9445872510601273245884) (lf 1098993765584724050) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221199) (lf 954842291477086224) (lf 221199) (lf 221199)) (node (lf 50033081294923) (lf 8855256896282189807644) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404841) (lf 123157785149498) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375385) (lf 8559955859918876213260) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155659) (lf 3424553) (lf 1062957273595084812) (lf 155659)) (node (lf 1319069) (lf 9150287701274697891856) (lf 1319069) (lf 1319069)) (node (lf 59929625501773) (lf 981870486714155036) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943819) (lf 1080987068354396218) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3227993) (lf 990889780730806320) (lf 2885787659)) (node (lf 15772115115) (lf 123154966609936) (lf 15772115115) (lf 15772115115)) (node (lf 8929206032956583854226) (lf 1080956277062434856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 9298113889528636407886) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155233928) (lf 927848735286345744) (lf 9002947960054632546364) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 4832264216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 123156979875886) (lf 138003407855771) (lf 138003407855771)) (node (lf 1121531563521933496) (lf 990873288258060308) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361547) (lf 1135014320964337722) (lf 10537361547) (lf 10537361547)) (node (lf 17248526521) (lf 136354475212824) (lf 17248526521) (lf 17248526521)) (node (lf 1892547) (lf 1135023662652096564) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 801715503818473480) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1098959680723877908) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 6715398548333900709904) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405532717199) (lf 1080987066341130268) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 981897974504865864) (lf 16175177963) (lf 16175177963))) (node (node (lf 42333143965709) (lf 3342691) (lf 120959433146416) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 1008926172962832400) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 117112149942421) (lf 8855401018067335692328) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 1135030265627770964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161436819) (lf 116561319460888) (lf 1098992671441977424) (lf 14161436819)) (node (lf 66524279136309) (lf 1116992771199516696) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718491165) (lf 9298122879135705120814) (lf 68725718491165) (lf 68725718491165)) (node (lf 9298289549712696230074) (lf 107764488331320) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 123159128334414) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026937276495052932) (lf 8855193845887406506012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 981884780365283382) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 7674674271766769500168) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 8560181044298291658772) (lf 10134560903)) (node (lf 1384489) (lf 963849490866274320) (lf 1384489) (lf 1384489)) (node (lf 62127843418129) (lf 837761893560385576) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943791) (lf 1080983764853276744) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3539313) (lf 8707709977384637136946) (lf 9731956875)) (node (lf 1369155862660448272) (lf 927827290380009496) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 135804116164759) (lf 963865983540690990) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982748884) (lf 1135043460572610680) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 117108525670533) (lf 92363808899107) (lf 9003056057440805912656) (lf 117108525670533)) (node (lf 94905178124558541550665770) (lf 119852807815192) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927827197329564) (lf 1116992771199516724) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719085) (lf 129757338959980) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730829) (lf 138553499082876) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 837755296490618908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1008926175512969270) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 8117459179931387346952) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 909834888009039910) (lf 40134926082057)) (node (lf 128105521160359) (lf 8043618164838932889616) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222141603906) (lf 9150404808059149271080) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 123159664312396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398537) (lf 3506557) (lf 936856486981271608) (lf 44533509398537)) (node (lf 64325255864371) (lf 1080956277062172696) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120770585) (lf 7822257252446690033710) (lf 8120770585) (lf 8120770585)) (node (lf 2039929) (lf 936825694683004940) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 878304194132918326) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 1080977167783411736) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714698912) (lf 131948912115764) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1056863) (lf 1099008059235991647) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 1080943082922508304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233316286277107722) (lf 7822257242551085383708) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136904835899561) (lf 981886979388571706) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375389) (lf 7674611223571009454092) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 7674755338759085572108) (lf 1204357)) (node (lf 1843361) (lf 6715371526736136437776) (lf 1843361) (lf 1843361)) (node (lf 12249124504285802504266) (lf 1134992876326453276) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15772246187) (lf 9298239979323086733370) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3490139) (lf 1044936275599491120) (lf 10403029131)) (node (lf 1941675) (lf 7822347307946563190800) (lf 1941675) (lf 1941675)) (node (lf 7852433491) (lf 963862685006004264) (lf 7852433491) (lf 7852433491)) (node (lf 16443662515) (lf 1080987069696573518) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812111379) (lf 1080971122617221136) (lf 1044943978355294278) (lf 1812111379)) (node (lf 101717107859607) (lf 119852807651352) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 7822347324439237607470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 107763280371750) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 117660831105096) (lf 14698111123) (lf 14698111123)) (node (lf 17181409440) (lf 1135043453861691416) (lf 17181409440) (lf 17181409440)) (node (lf 1089999768121016514) (lf 131956428636212) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050865) (lf 891787497708060680) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 882806691966943252) (lf 13221568645)) (node (lf 96218610196615) (lf 7822203192758487072784) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 9298239962830412316700) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517101) (lf 963886874261880904) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797112474236461060) (lf 3309929) (lf 1044943972181000240) (lf 9887797112474236461060)) (node (lf 96218677297294) (lf 1117015862554853392) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206549) (lf 9298140890235679752232) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 1008926177660452950) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29138736029715) (lf 131954482479128) (lf 1098993770953605202) (lf 29138736029715)) (node (lf 31339638497305) (lf 927843783054671896) (lf 31339638497305) (lf 31339638497305)) (node (lf 12839492372788972978204) (lf 1117015864568119342) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329235005) (lf 1062952873400983612) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 123159530987604) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 6715398554930970476572) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 1135007169977581622) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 7674692286165279014920) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 9002947938064399990804) (lf 13355835527)) (node (lf 31338833174537) (lf 1134986279256490000) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396716465226540187664) (lf 954855485616848936) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8855513644349823500462) (lf 138553498501192) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3375481) (lf 945863685833375794) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 123155771523096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 1135002771930906670) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 107761267105800) (lf 7986896951) (lf 7986896951))) (node (node (lf 116558232961156) (lf 107214061240366) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 138546787188760) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232471708) (lf 954865381221548084) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527037) (lf 1004417079669555274) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615939724) (lf 756683904919994384) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047028807) (lf 123155771719708) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 1135030263614505014) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408145) (lf 8707800026287440527368) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760605869319544422404) (lf 3211601) (lf 8117504232420335550502) (lf 79791760605869319544422404)) (node (lf 15637749897) (lf 9297996761853464100880) (lf 15637749897) (lf 15637749897)) (node (lf 102158438020456222074355730) (lf 7896044225443127574568) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507057856721) (lf 123159932780620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 82209907429036952849072136) (lf 3408255) (lf 8560226100085774745656) (lf 82209907429036952849072136)) (node (lf 33538930286613) (lf 819750793317302296) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549304248285069336) (lf 9150422825756193669166) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 8121032761) (lf 1044912086343999500) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214797333) (lf 954870335600754742) (lf 2214797333) (lf 2214797333)) (node (lf 12685107357) (lf 123159530078232) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 116553870311476) (lf 876647) (lf 876647)) (node (lf 974959) (lf 7305541231908302716936) (lf 974959) (lf 974959))) (node (node (lf 1826977) (lf 6420169578360718196752) (lf 1826977) (lf 1826977)) (node (lf 129206509461643) (lf 85767007830044) (lf 129206509461643) (lf 129206509461643)) (node (lf 1080992019110461608) (lf 1135009369000869946) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490077) (lf 8560090967907697573900) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 882796796362145812) (lf 1597575)) (node (lf 1384581) (lf 7600815242275805528080) (lf 1384581) (lf 1384581)) (node (lf 100949364644900102929432590) (lf 1008922875233206300) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478797) (lf 117653516157000) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624270987) (lf 3277149) (lf 936852081955274800) (lf 13624270987)) (node (lf 1548429) (lf 7896161305839299887120) (lf 1548429) (lf 1548429)) (node (lf 7852499029) (lf 1116985074618302504) (lf 7852499029) (lf 7852499029)) (node (lf 16846315699) (lf 8043744303011894837332) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 13086654488) (lf 945866985576218698) (lf 10134659219)) (node (lf 828762948696850582) (lf 138546787024920) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605909) (lf 8043735274921919152174) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 13154115632) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 136352529055816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 6862945485923151052828) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1135039055815114804) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 990866690986606600) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1220741) (lf 3522871) (lf 891820488291565588) (lf 1220741)) (node (lf 100617059360903) (lf 8855220860888101011472) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523156041) (lf 6862972514117985091624) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211023) (lf 1117009263874179144) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940485) (lf 3260781) (lf 1098992666072973360) (lf 9731940485)) (node (lf 1071952929991475342) (lf 9298275985030361579536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653364884) (lf 9150666016837537234984) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028053) (lf 1135030265761988694) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46732801155093) (lf 878301993364799516) (lf 1062977068562481256) (lf 46732801155093)) (node (lf 12416639145) (lf 123157785034776) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766869) (lf 9298276001523035996206) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 114362363404368) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 1080981571400237142) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 7822203199355556839452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 1116992771199696950) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 909834885995773960) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 8707908119275567382548) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 8043600150440423374864) (lf 57728186064937) (lf 57728186064937)) (node (lf 132506252353681) (lf 1080956277062271016) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 954876376337989708) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892968591) (lf 3473785) (lf 1098986073164251186) (lf 13892968591)) (node (lf 133603213598867) (lf 783718697226534936) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120885333) (lf 7822239238048180518958) (lf 8120885333) (lf 8120885333)) (node (lf 16712130791) (lf 1044909887320743944) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 102259078152244) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450858) (lf 15033008152) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778319) (lf 1080966172666970164) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 990906273606893648) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270359) (lf 837748699420622864) (lf 270359) (lf 270359)) (node (lf 5436416009) (lf 819740898920677404) (lf 5436416009) (lf 5436416009)) (node (lf 108807456308923179341512744) (lf 102259682246714) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178773) (lf 9003056017858387312648) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454789) (lf 3342673) (lf 936856486041747498) (lf 92918464454789)) (node (lf 32438747488267) (lf 963849490866438160) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361361107) (lf 9150422822457658785832) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731837160) (lf 136354475212876) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114908697059465) (lf 3539327) (lf 936856487249707068) (lf 114908697059465)) (node (lf 11363464596172608782356) (lf 954858784151683096) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 104576584825608357357895706) (lf 954858784151896110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 747678908379611156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825410057) (lf 1135014320695902262) (lf 3825410057) (lf 3825410057)) (node (lf 1548445) (lf 981902372551442456) (lf 1548445) (lf 1548445)) (node (lf 942115) (lf 136347495530548) (lf 942115) (lf 942115)) (node (lf 2105591) (lf 882786899952041992) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 702640711539064848) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 981870486714122268) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 1008922877246472250) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 882808890453360652) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 945863683283238924) (lf 90117)) (node (lf 2214830097) (lf 8043483056850111528976) (lf 2214830097) (lf 2214830097)) (node (lf 59929625469003) (lf 927827290380402716) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846266603) (lf 1008926175781404730) (lf 16846266603) (lf 16846266603))) (node (node (lf 92368641532038) (lf 3342675) (lf 828760191729549360) (lf 92368641532038)) (node (lf 11745452171) (lf 1134986279256653840) (lf 11745452171) (lf 11745452171)) (node (lf 133605361344659) (lf 963862685005971496) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 8043735292514105196622) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 878304191582781456) (lf 1098986073835339836) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 1135002771930857496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 1135002771931070510) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 909808494965243924) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107144219) (lf 963877535123947578) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 123159932780568) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 123159530078260) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 6789149491433807593480) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3162419) (lf 990873288056373268) (lf 1089541)) (node (lf 30239724216359) (lf 9150341744470226436112) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858267791) (lf 9150548916650155622428) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845590604) (lf 138546787221576) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3195235) (lf 111063828348976) (lf 1155085)) (node (lf 1433647) (lf 1008923973939544080) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 9150539916047970631720) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 9298140914424935563348) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 113262784528408) (lf 990906280384888912) (lf 14161207443)) (node (lf 1515577) (lf 963870381587218456) (lf 1515577) (lf 1515577)) (node (lf 68725718556749) (lf 1008923975952810030) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250203) (lf 122608701292594) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 131954482479180) (lf 51131384569869) (lf 51131384569869)) (node (lf 125358554259650) (lf 7895963154052764991516) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443613413) (lf 100060658991158) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 882803392626704392) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 1044942875622440980) (lf 4764803079)) (node (lf 1035923583082487942) (lf 79169669464080) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62127843434513) (lf 1008901985317273640) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 1117010363385823304) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3457393) (lf 882806693980209202) (lf 3154255887)) (node (lf 1369121227842846736) (lf 837755296490422296) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5839151175) (lf 95662343880750) (lf 5839151175) (lf 5839151175)) (node (lf 1135043461982863572) (lf 1135030266030424154) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 83418980840614172431630340) (lf 123158389817372) (lf 8560226107782356140102) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 113254932742168) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 963870381587218484) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 127556503011391) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386137229) (lf 1135026965952036954) (lf 103914386137229) (lf 103914386137229)) (node (lf 963883583311200390) (lf 9150368772665060474908) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 1008922876978036790) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 1062957273326649352) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 882806693174902822) (lf 22541666230281)) (node (lf 11342766217) (lf 837748700628860944) (lf 11342766217) (lf 11342766217)) (node (lf 1080987069898670224) (lf 7822239234749645635624) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991998988336) (lf 1080980466318344268) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175837705) (lf 3416479) (lf 8560136028093227171896) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 92364077334552) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120868937) (lf 9297978763947629002798) (lf 8120868937) (lf 8120868937)) (node (lf 16577781975) (lf 891789698409218060) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 119859854393396) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 963883575726948376) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474257) (lf 116553870278708) (lf 141302345474257) (lf 141302345474257)) (node (lf 1056891) (lf 1062970465587028060) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 963849490866044944) (lf 778267) (lf 778267)) (node (lf 99740291233317385855918146) (lf 9150404801462079504412) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835915945) (lf 1080966172667084858) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408153) (lf 9002677717688710758412) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 1098986070614114316) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 9297861653864642740240) (lf 15100813469) (lf 15100813469)) (node (lf 51132727140365) (lf 123155771916316) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943787) (lf 1117015865373425722) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3277145) (lf 1044932977064558640) (lf 5033271307)) (node (lf 1053944579064422538) (lf 1080943082922934288) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8929206034056095482002) (lf 1116985074618269736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1008923978100293710) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155217544) (lf 954870333050617872) (lf 8560280145480326545468) (lf 936836693155217544)) (node (lf 101717107957927) (lf 5100699672) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 1080959575597350958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186360) (lf 1044916484390510612) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550643867) (lf 13086851144) (lf 12550643867) (lf 12550643867)) (node (lf 12617973920) (lf 138553498501144) (lf 12617973920) (lf 12617973920)) (node (lf 1990891) (lf 123159664312372) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 828737101985349640) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 882803393432010772) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 6862972500923845558288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532684431) (lf 1117015863360159772) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484331) (lf 123159127375944) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 3178857) (lf 127556503011376) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 8855419019271705673744) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 9298122875837170237480) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187077582389332) (lf 9150666041026793046100) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7748434236364146507923) (lf 117660831105048) (lf 990907379896516690) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 1135007169977434136) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788973043788) (lf 1008926174976098350) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2072701) (lf 1098979471933562936) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 1135020368882270286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276495052932) (lf 9150341751067296202780) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007269) (lf 123157516714038) (lf 2007269) (lf 2007269)) (node (lf 3260675) (lf 8560117987306438590472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 8117504222524730900500) (lf 11208302727)) (node (lf 31339370061863) (lf 123154966413328) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843385361) (lf 92363808997416) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911055) (lf 1117012562409111624) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3178869) (lf 891820490304831538) (lf 9731956871)) (node (lf 1466419) (lf 954848888546885656) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 123156979679278) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 9298276037806919712880) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 92363809120296) (lf 9003074071839315427408) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 15032975384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 1135007169977434164) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 134153572876383) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6936696433977169445004) (lf 1135039060579942512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5436416071) (lf 85766739230748) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266164902) (lf 8855419040162426601526) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 8707754990291166740488) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79790579942186610048679940) (lf 3490127) (lf 936856485773312038) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 1008908580776525840) (lf 128104447402121) (lf 128104447402121)) (node (lf 102157552558725185994768402) (lf 837761894499958824) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107217) (lf 1080981565829988428) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 990899682509815864) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 1116985074618007576) (lf 33538661834773) (lf 33538661834773)) (node (lf 1549304248285167688) (lf 8043618181331607306286) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121131113) (lf 1004417075508805644) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429905047) (lf 107214598111286) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656064114740) (lf 1117005965339246616) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1153045214564941984) (lf 136347495497780) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 5460866824533992112136) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 1116971880478343184) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 1008908581581832220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803241) (lf 123157785182266) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391773) (lf 846753699786522636) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 7748542315054057996300) (lf 1597573)) (node (lf 319523) (lf 6862945479326081286160) (lf 319523) (lf 319523)) (node (lf 12249124504285802504204) (lf 7822347314543632957468) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9224444023324234301610) (lf 9298276008120105762874) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3178845) (lf 1098979471933243440) (lf 11476770955)) (node (lf 12684976269) (lf 1008919575892967440) (lf 12684976269) (lf 12684976269)) (node (lf 5704933397) (lf 981877083783921704) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 1117015866715603022) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 1135014318145765392) (lf 1062958376864809030) (lf 3422724115)) (node (lf 135802102669479) (lf 15032811544) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1008919577906233390) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 1098969576328912934) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 119859854393416) (lf 12550627467) (lf 12550627467)) (node (lf 17181376672) (lf 6420223628153316507676) (lf 17181376672) (lf 17181376672)) (node (lf 1876069) (lf 136354475212852) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 909801896485978120) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 882808890990231572) (lf 10000375941)) (node (lf 127005338443943) (lf 7895990169053459496976) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 9298275991627431346204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 981901273039798344) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 3342697) (lf 990906273405468720) (lf 86321394720907)) (node (lf 130853629149350) (lf 1135030261064368144) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470204565) (lf 1080987067146436648) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 9150566962934502342742) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29139004465171) (lf 136352529055768) (lf 1044956072983199836) (lf 29139004465171)) (node (lf 66524279119913) (lf 954865381221548056) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890978005) (lf 1135030263077634094) (lf 123709890978005) (lf 123709890978005)) (node (lf 68726792364093) (lf 108864805265478) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186389) (lf 1117009268907638868) (lf 103914386186389) (lf 103914386186389)) (node (lf 98530627489893313900199942) (lf 6862972507520915324956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 981884780365316150) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 8117414143935113560072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 8117513229723985657876) (lf 11208417415)) (node (lf 57728185999399) (lf 819734301850910736) (lf 57728185999399) (lf 57728185999399)) (node (lf 132506252353743) (lf 963862685005807656) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 1117024657037197384) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3408249) (lf 990899682107162674) (lf 13892706443)) (node (lf 102816619585683) (lf 1080949679992307736) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 6863008546213539004462) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798647) (lf 891787499385962504) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 963877534318641198) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 113254932774936) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 963872580610506804) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 1062972121162809418) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414155484147122316) (lf 783705503086870544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4899528713) (lf 1080949679992504348) (lf 4899528713) (lf 4899528713)) (node (lf 62129453998121) (lf 9150666024534118629430) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457297) (lf 8560280116893024223240) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605869320014209030) (lf 3244369) (lf 882803394908405802) (lf 79791760605869320014209030)) (node (lf 128105521160329) (lf 79169938063376) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953392339) (lf 8043618178033072422952) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347153) (lf 1080983764853276748) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 82209907429036952849055752) (lf 3441023) (lf 9002947957855609290808) (lf 82209907429036952849055752)) (node (lf 64325524332597) (lf 837765192095219736) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 9297996778346138517550) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 1062926485121916940) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31337759285257) (lf 963877534855512118) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091067) (lf 1080980466318344216) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 117653516156980) (lf 942183) (lf 942183)) (node (lf 974943) (lf 8559919828922833928200) (lf 974943) (lf 974943))) (node (node (lf 1269911) (lf 702640710196887568) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 927827290380369948) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117020816129425576) (lf 1008919578711539770) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522845) (lf 882806691430072332) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 801722100888240148) (lf 1204363)) (node (lf 1876137) (lf 7822176171160722800656) (lf 1876137) (lf 1876137)) (node (lf 114912858300615) (lf 8855392004271011168284) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930661) (lf 119852807848008) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476885643) (lf 3293533) (lf 990895278289027120) (lf 11476885643)) (node (lf 1941693) (lf 1008922874427899920) (lf 1941693) (lf 1941693)) (node (lf 6241820693) (lf 1134999473396219944) (lf 6241820693) (lf 6241820693)) (node (lf 16309182643) (lf 1008923978502946900) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 107214597963800) (lf 990902981850005578) (lf 10403094675)) (node (lf 1107986675685277862) (lf 100060390408216) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398294557) (lf 1008922876441165870) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 127550328922160) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 138551552344136) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 756690504137375772) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1135043453861691444) (lf 15906709733) (lf 15906709733)) (node (lf 2105593) (lf 1044909887320358920) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 909834886801080340) (lf 13221666949)) (node (lf 127005875364007) (lf 9150368766067990708240) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434573) (lf 783718698971414568) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 1135023662652096584) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 3342701) (lf 1062970465587003440) (lf 10537279629)) (node (lf 26941189333009) (lf 756690501989793816) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098995421161226388) (lf 9298239969427482083368) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205973) (lf 9150666042126304673878) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29139004465157) (lf 107212853280796) (lf 1099005865581510760) (lf 29139004465157)) (node (lf 16711622839) (lf 1080966172666970136) (lf 16711622839) (lf 16711622839)) (node (lf 121510733455517) (lf 837769590141796404) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 122609506746448) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638229) (lf 1117010368419266646) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023109831) (lf 7895990175650529263644) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 1135007169977614390) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 936856483760046088) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3244363) (lf 828753594659766310) (lf 1122313)) (node (lf 57727649128457) (lf 1008906381753237520) (lf 57727649128457) (lf 57727649128457)) (node (lf 131956429430990) (lf 1116985074618105896) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722499121) (lf 123159127375948) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 9002920932959310135346) (lf 7600842263877932630150)) (node (lf 102266796662930) (lf 92362466721816) (lf 102266796662930) (lf 102266796662930)) (node (lf 5839167513) (lf 7896026214343152943150) (lf 5839167513) (lf 5839167513)) (node (lf 16712130775) (lf 1098953083654496264) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 107214866432052) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450842) (lf 131948912148504) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843423) (lf 1116994970222805044) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 1062963868517261392) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270351) (lf 79169669234704) (lf 270351) (lf 270351)) (node (lf 57729796874249) (lf 819740899189112860) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 954865381221662778) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277077) (lf 666609713886167052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 756683911430455428) (lf 3162451) (lf 1044942877098836010) (lf 756683911430455428)) (node (lf 58827831894059) (lf 981863889644355600) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410819158163) (lf 9297996775047603634216) (lf 120410819158163) (lf 120410819158163)) (node (lf 1085498367919587536) (lf 138553498501196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88520417976457) (lf 107212047581200) (lf 945863686504464444) (lf 88520417976457)) (node (lf 11363716799950966136882) (lf 963865983540641816) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733439179) (lf 981880382318772270) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 801722103908155412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84626873552489231146975240) (lf 107214866546746) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072765) (lf 123159664312344) (lf 2072765) (lf 2072765)) (node (lf 106994141370981130044981282) (lf 138546787221556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 7674512142180183867400) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 702640711807500304) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 123155771883548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 8855392020763685584954) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 9002857861673805905932) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 990899679557025804) (lf 90119)) (node (lf 2214797329) (lf 1008892088101863440) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688525) (lf 954848888547278876) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726091) (lf 8855419042361449857082) (lf 15906726091) (lf 15906726091))) (node (node (lf 92368641532036) (lf 3178841) (lf 846774590507466800) (lf 92368641532036)) (node (lf 15772016811) (lf 954842291477512208) (lf 15772016811) (lf 15772016811)) (node (lf 8929206034056162730178) (lf 981877083783888936) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 1008922878588649550) (lf 7852679251) (lf 7852679251))) (node (node (lf 7674566190327676371080) (lf 107212047974416) (lf 8560181066288524214332) (lf 7674566190327676371080)) (node (lf 93696104730989123407855654) (lf 100059182432280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 954858784151928878) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 936830092729516052) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 123158390063162) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1117012562409111576) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 1080980466318344244) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 882796795556839432) (lf 1958111) (lf 1958111)))) (node (node (node (lf 872488965) (lf 3227955) (lf 1044916484390125588) (lf 872488965)) (node (lf 30239321546759) (lf 9297915697060171284496) (lf 30239321546759) (lf 30239321546759)) (node (lf 131405532717255) (lf 1008926173768138780) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358860) (lf 954876376337989704) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 15944059559947) (lf 3260771) (lf 114362363281456) (lf 15944059559947)) (node (lf 26941189349415) (lf 8855401004873196158992) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785941) (lf 9298113868637915480104) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867061) (lf 1080987070099226708) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 116553869975576) (lf 1044949475913433168) (lf 12013756563)) (node (lf 31339772813353) (lf 123157516566552) (lf 31339772813353) (lf 31339772813353)) (node (lf 51132995575837) (lf 8855401021365870575662) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250171) (lf 936846585403932722) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 136352529055820) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 116561454579844) (lf 8043537106642709839900) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906676933) (lf 954863182198407222) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 6936804508817045258248) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3178813) (lf 1062957274131955732) (lf 4765048839)) (node (lf 1035927981128999046) (lf 79169937899536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62127843418185) (lf 9150368779262130241576) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 1135024762163740744) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3482023) (lf 7674692309255023198258) (lf 5301739535)) (node (lf 1369155862660497448) (lf 85766739034136) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 135804116164807) (lf 95662612316206) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117027414004498644) (lf 1117024664016584816) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840616371454885892) (lf 1116999920441557020) (lf 8707809069770579001418) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 116553870278680) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 123157516566580) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245757) (lf 127556503011423) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572181645) (lf 131956429316208) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 9297942725255005323292) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 8855392018564662329398) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 1098986070345678856) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 8560118003799113007142) (lf 40133852274697)) (node (lf 15637749927) (lf 7822257235954015617040) (lf 15637749927) (lf 15637749927)) (node (lf 131956429430928) (lf 1008906383363850280) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991730552880) (lf 1117009263874179148) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44533509398541) (lf 3441021) (lf 891820490707484728) (lf 44533509398541)) (node (lf 33538930286643) (lf 954855485616750616) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704851481) (lf 837765193034842158) (lf 5704851481) (lf 5704851481)) (node (lf 16577781943) (lf 909804096918732812) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 15033983028) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 981897974504865816) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890896033) (lf 119852807815220) (lf 123709890896033) (lf 123709890896033)) (node (lf 1056887) (lf 1098999263142862940) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 981863889643962384) (lf 188431) (lf 188431)) (node (lf 99739700883462732043010058) (lf 837755297430192156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803301) (lf 1116994970222919738) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424537) (lf 6567788564747913576460) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 7453376395475658784780) (lf 1106053)) (node (lf 1319057) (lf 6420223621556246741008) (lf 1319057) (lf 1319057)) (node (lf 59928820162573) (lf 1080949679992700956) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250187) (lf 1135030263882940474) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3359067) (lf 846777889042399280) (lf 5033517067)) (node (lf 1548459) (lf 1116971880478769168) (lf 1548459) (lf 1548459)) (node (lf 1744981) (lf 1134999473396187176) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 9150548944137946316878) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 981891930814890000) (lf 909835989533933638) (lf 1204243)) (node (lf 101717107957911) (lf 113254932578328) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 1116988373153185838) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968632) (lf 1062930883168428052) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698127515) (lf 113262784528456) (lf 14698127515) (lf 14698127515)) (node (lf 17181409464) (lf 1117024657037197336) (lf 17181409464) (lf 17181409464)) (node (lf 1925315) (lf 123159932780596) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 846751500763267080) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 7674647256766074994708) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 783705504831881232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 1135030261869674524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 1117005965339246664) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797105876965343236) (lf 3211625) (lf 129755526299696) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 9298140877041540218896) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 1008926174573445160) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434528969722038816768052) (lf 9298239993616737894484) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 119859854393368) (lf 1044950575425060946) (lf 1220629)) (node (lf 66524279136297) (lf 102259413696536) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839352759550854397980) (lf 8855419035764380090414) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 68727329366109) (lf 107764756766780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 963886881576763476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 9297915703657241051164) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 1080963973643829302) (lf 1876165) (lf 1876165)) (node (lf 3285391) (lf 882808890184925192) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 8560226080294565445652) (lf 13355786375)) (node (lf 26940786663433) (lf 1080943082922737680) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716465226540220488) (lf 92364077432872) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040911023) (lf 131956428636232) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 3309941) (lf 909834888814346290) (lf 11745239183)) (node (lf 32439284441139) (lf 963856087935844376) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951430) (lf 1080959575597154350) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 630578720997998600) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 123158389915688) (lf 9003002015344788996178) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 131948912115736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 102259413696564) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719037) (lf 1098987168514957382) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117288054694580748428) (lf 1135043458626453624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729796874311) (lf 85767007666204) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1080987068085960758) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 8117504215927661133832) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760533807327459983364) (lf 3539279) (lf 1044942876830400550) (lf 79791760533807327459983364)) (node (lf 12416524425) (lf 8855274904083629555728) (lf 12416524425) (lf 12416524425)) (node (lf 102158438002440724053245970) (lf 837761894768394280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192074449) (lf 1117010363385823308) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907429028706310520840) (lf 3359103) (lf 1044942878038360120) (lf 82209907429028706310520840)) (node (lf 64325524299827) (lf 1134999473395925016) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549285556453179416) (lf 1008908582789791790) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 66528306077753) (lf 945832893937762316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 963870385950048390) (lf 107214598144054) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11658900734477227950108) (lf 963886874261880856) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564843680) (lf 138546787188788) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007727) (lf 630578717843881992) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 1134986279256260624) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 8855274910680699322396) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 1080966172667117626) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440925) (lf 107761535156236) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 9003001976861882023948) (lf 1138823)) (node (lf 352291) (lf 756683907067609104) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 1008919576698273820) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 113254932774984) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3195229) (lf 107764756480048) (lf 13624254603)) (node (lf 15906349227) (lf 8855364976076177129488) (lf 15906349227) (lf 15906349227)) (node (lf 64327672045651) (lf 123156577222696) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 1135030265225117774) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 107212852920344) (lf 1098987173883838534) (lf 5570207763)) (node (lf 135801968418983) (lf 131948911951896) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 9150512897748741242926) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 107763548807210) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 15033983048) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 756690502795198492) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 138553498501172) (lf 7315726437) (lf 7315726437)) (node (lf 2105597) (lf 936823494652854280) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1155205) (lf 3424567) (lf 7674692292762348781588) (lf 1155205)) (node (lf 100616656707719) (lf 8043564121643404345360) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 783718697629237288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399416036) (lf 123159530078280) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940491) (lf 3178861) (lf 1044949469739221040) (lf 9731940491)) (node (lf 130853629149326) (lf 9150666003643397701648) (lf 130853629149326) (lf 130853629149326)) (node (lf 1098999269653364932) (lf 1117015864165466152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576213) (lf 1080987070233444438) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29139004497941) (lf 138551552344088) (lf 1062970471492714588) (lf 29139004497941)) (node (lf 66524279119897) (lf 963872580610506776) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218715) (lf 9150666020136072118318) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 111063828521034) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 1135023667417153620) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 783712101901647900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 123157516746806) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 8560136001704948105224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 8560280123490093989908) (lf 13355901063)) (node (lf 57727112241161) (lf 819734302119346192) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573265) (lf 981877083783725096) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946225) (lf 1135039055815114824) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 3424633) (lf 1044942877635706930) (lf 11745222791)) (node (lf 133603213631667) (lf 1116978477548142616) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 819750794525327406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 936823495659749384) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747780) (lf 123158389964846) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001260109995) (lf 116553870311448) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 981886979388424244) (lf 778331) (lf 778331)) (node (lf 139104127525053) (lf 1098989367538212938) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615890572) (lf 79168327057424) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259986953) (lf 1116978477548339228) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 9298239977124063477814) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490065) (lf 9003001974662858768392) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605869320014209028) (lf 3260753) (lf 882808892466626602) (lf 79791760605869320014209028)) (node (lf 1044936279962468488) (lf 927820693310603280) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092925651) (lf 1008908582387138600) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419314385) (lf 1117012562409111628) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 79724190736521) (lf 3473791) (lf 891820490975920188) (lf 79724190736521)) (node (lf 64325255864341) (lf 95662343831576) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 95662612480046) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 1062972117002059788) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677893641) (lf 123158390030390) (lf 1677893641) (lf 1677893641)) (node (lf 12685107357) (lf 1117009263874179096) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 15033008180) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 666607514862911496) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 6715317483540607893520) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 954848888547246108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621465768) (lf 9150512904345811009594) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359007) (lf 8560117989505461846028) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597579) (lf 3244337) (lf 828743699055116308) (lf 1597579)) (node (lf 1876101) (lf 7895963147455695224848) (lf 1876101) (lf 1876101)) (node (lf 131405666967755) (lf 9150539909450900865052) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930637) (lf 15033008200) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3318163) (lf 1062952873400696880) (lf 13624369291)) (node (lf 1941645) (lf 8855391997673941401616) (lf 1941645) (lf 1941645)) (node (lf 7852433429) (lf 7896161319033439420456) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056519836713138) (lf 9150548947436481200212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 107214866432024) (lf 1044946177378549834) (lf 12013707411)) (node (lf 1107986675685277846) (lf 100060658843672) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605901) (lf 8855392014166615818286) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980598971) (lf 134148203995184) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 113262784528460) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 756690504405811228) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 837769591349788726) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 1062924286098276360) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1613957) (lf 3391803) (lf 936856484565352468) (lf 1613957)) (node (lf 127005875298439) (lf 9297942718657935556624) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523155985) (lf 783718699239850024) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449731119) (lf 981902372551442504) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 3285391) (lf 1098999263142838320) (lf 10537246853)) (node (lf 62125695688745) (lf 783712100156669976) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002017000365523092) (lf 9298275998224501112872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 9298276023513268551766) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 107212853313564) (lf 1099008064604766316) (lf 46732801187861)) (node (lf 136901614297257) (lf 1116994970222805016) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766813) (lf 100060390408244) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 115461875032146) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506840682645) (lf 1135024766928781398) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393151111) (lf 8043564128240474112028) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 1008919578443104310) (lf 15638257863) (lf 15638257863)) (node (lf 3260681) (lf 945863683014803464) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 107763279986726) (lf 13745036271623)) (node (lf 57728185999369) (lf 9150404794865009737744) (lf 57728185999369) (lf 57728185999369)) (node (lf 123159329751184) (lf 1134999473396023336) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129454063665) (lf 1117005965339246668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 3219847) (lf 8560226096787239862322) (lf 1187857)) (node (lf 133053390700723) (lf 819747494782369816) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120885321) (lf 8043600166933097791534) (lf 8120885321) (lf 8120885321)) (node (lf 16712130743) (lf 666609717040283660) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175955) (lf 13086851124) (lf 3691175955) (lf 3691175955)) (node (lf 1126003273486385306) (lf 136347495530520) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827035) (lf 1135009369000722484) (lf 1827035) (lf 1827035)) (node (lf 9445872513899808129212) (lf 1062972121565462608) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778273) (lf 79169937670160) (lf 778273) (lf 778273)) (node (lf 7047028745) (lf 7822239228152575868956) (lf 7047028745) (lf 7047028745)) (node (lf 108807751488355205353373736) (lf 963872580610621498) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293461) (lf 882786900220477452) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79174032212100) (lf 3195219) (lf 1062957275608350762) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 123154966577168) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 92364077596712) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837136) (lf 1117024657037197388) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697043081) (lf 878287698908119056) (lf 990899682778251324) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 123156979630104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139091) (lf 123156979843118) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283577) (lf 828743701672427540) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946378259) (lf 107214866579514) (lf 1946378259) (lf 1946378259)) (node (lf 16980091037) (lf 1080981565829988376) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 123159127375924) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 8117233999950018412552) (lf 2105567) (lf 2105567))) (node (node (lf 999887088542466190) (lf 7600761199080276983824) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132727140427) (lf 1080949679992668188) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742763) (lf 9150539925943575281722) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 891820487754694668) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 1044942875085570060) (lf 155655)) (node (lf 10805813393) (lf 8855139796094808195088) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 963856087936237596) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 9150566947541339553850) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3211609) (lf 107764085309488) (lf 1138699)) (node (lf 12550758539) (lf 981863889644388368) (lf 12550758539) (lf 12550758539)) (node (lf 8929188018558074372242) (lf 123156577189928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 8855392031758801862734) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233932) (lf 107212048007184) (lf 8560226102284798001212) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 102258474123288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 981880382318805038) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 945837291984273428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 1116999922454822970) (lf 10537361555) (lf 10537361555)) (node (lf 12685090977) (lf 131956428636184) (lf 12685090977) (lf 12685090977)) (node (lf 1990887) (lf 1117009263874179124) (lf 1990887) (lf 1990887)) (node (lf 1153058960071049438) (lf 882798994580127752) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 1062930883168043028) (lf 1409359877)) (node (lf 56628540153895) (lf 783705503489703952) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813078204559) (lf 9150566931048665137180) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 963883575726948424) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559941) (lf 3309923) (lf 115461874925616) (lf 15944059559941)) (node (lf 91277957943850287122137102) (lf 9150548910053085855760) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319301) (lf 1008923975550156840) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 1117015867118256212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161240211) (lf 116553870237720) (lf 1062963874422947920) (lf 14161240211)) (node (lf 31339772813337) (lf 1080963973643681816) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718556701) (lf 9150548926545760272430) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 990889780932476978) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 138551552344140) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 1008898685977034780) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941733) (lf 963870381587365942) (lf 1941733) (lf 1941733)) (node (lf 3195139) (lf 882806691161636872) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1098986071150985236) (lf 9597689991)) (node (lf 1035927981531652230) (lf 954842291477315600) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388905489) (lf 9297942731852075089960) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 123159932780616) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3506545) (lf 8560136024794692288562) (lf 5301985295)) (node (lf 11216124826914795094032) (lf 85767007469592) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 954858784151732270) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 1135039062526099568) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525670547) (lf 1135014318951071772) (lf 8707908152260916215888) (lf 117108525670547)) (node (lf 94902964506261946789871642) (lf 117653516124184) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135030266232520916) (lf 1080963973643681844) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067180253) (lf 129755526299743) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730837) (lf 136354475827320) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575395639430) (lf 819740897712701468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1008923976489680950) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 7674737322161552801800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 882808892198191142) (lf 40134926016521)) (node (lf 101716168335497) (lf 7896044212248988041232) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 8855256902879259574312) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 1135023662652096588) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 26940249612297) (lf 3473789) (lf 909834889216999480) (lf 26940249612297)) (node (lf 31339638579221) (lf 123156576927768) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120868889) (lf 837765193303277614) (lf 8120868889) (lf 8120868889)) (node (lf 16577650871) (lf 1004413776973873164) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 138551552344116) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 123159127375896) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 15032975412) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1056879) (lf 1099005860212703327) (lf 1056879) (lf 1056879))) (node (node (lf 778263) (lf 123154966183952) (lf 778263) (lf 778263)) (node (lf 99740291179273090748661770) (lf 837755297698627612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388457) (lf 1135009369000837178) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490073) (lf 882796795825274892) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 8560181039900245147660) (lf 1138821)) (node (lf 15100813457) (lf 756683905725431824) (lf 15100813457) (lf 15100813457)) (node (lf 59929625468941) (lf 1116978477548535836) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250155) (lf 9150666026733141884986) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3391835) (lf 107764488011824) (lf 9597722763)) (node (lf 1400973) (lf 1134986279256686608) (lf 1400973) (lf 1400973)) (node (lf 6241820755) (lf 954855485617045544) (lf 6241820755) (lf 6241820755)) (node (lf 16443662547) (lf 1008926177123582030) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 123158389719056) (lf 936857587298205766) (lf 1543675923)) (node (lf 135802102669491) (lf 116553870114840) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1135002771931103278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 1098959680724262932) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 116561319460936) (lf 12550627475) (lf 12550627475)) (node (lf 140750106329248) (lf 1135039055815114776) (lf 140750106329248) (lf 140750106329248)) (node (lf 1990851) (lf 1117012562409111604) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 107761266720776) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122437) (lf 3506485) (lf 9002812830075578630164) (lf 1122437)) (node (lf 100617059377319) (lf 783705505100316688) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 9150666010240467468316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 1135020364117164104) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797112474236461066) (lf 3260777) (lf 134153572876336) (lf 9887797112474236461066)) (node (lf 131403384938639) (lf 1080987065535823888) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 8855419032465845207080) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676543674628493180980) (lf 9298276022413756923988) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15944596496403) (lf 15033983000) (lf 1062964973934575698) (lf 15944596496403)) (node (lf 66524279136281) (lf 102259682131992) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788973043740) (lf 1080987067549089838) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366077) (lf 990895278490615868) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 123159530078243) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 783712100559470620) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1116992771199664182) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 7305757404690416893960) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 8707800032884510294036) (lf 11208351879)) (node (lf 57727649128487) (lf 1116971880478572560) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396576851988690042896) (lf 927833887449972776) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040714415) (lf 136354475212872) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3252619) (lf 936856486578618418) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 981870486713761816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 1116988373152989230) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 666607518017028104) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 107214061076526) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399648939) (lf 136347495497752) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 102259682132020) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 936859779543466058) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615939732) (lf 702640708586242064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453641) (lf 954848888547082268) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 1117015865104990262) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375377) (lf 8560226073697495678984) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605864921497911300) (lf 3178833) (lf 1062957275339915302) (lf 79791760605864921497911300)) (node (lf 15637881001) (lf 9150422809263519252496) (lf 15637881001) (lf 15637881001)) (node (lf 102158438020455122562727954) (lf 7822257249148155150376) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347177) (lf 1135024762163740748) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 82209907429036952849072140) (lf 3383707) (lf 1062957276547874872) (lf 82209907429036952849072140)) (node (lf 64324987412501) (lf 95661001654296) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248285167640) (lf 8855274920576303972398) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8121131065) (lf 990868890211549196) (lf 8121131065) (lf 8121131065))) (node (node (lf 1677910025) (lf 927848737836482614) (lf 1677910025) (lf 1677910025)) (node (lf 1548475) (lf 981901273039798296) (lf 1548475) (lf 1548475)) (node (lf 876645) (lf 113254932774964) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 882782501905465352) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 6198808649475800924176) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 9150422815860589019164) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150666052579048063144) (lf 1116994970222952506) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473693) (lf 990868890009862156) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 9003056020057410568204) (lf 1204359)) (node (lf 417827) (lf 756683907336044560) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465358) (lf 7896161312436369653788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 116553870311496) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3244381) (lf 891816085010481200) (lf 11476787339)) (node (lf 15906201741) (lf 9150512881256066826256) (lf 15906201741) (lf 15906201741)) (node (lf 64327135158293) (lf 1080956277062467624) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 9298276019115222040654) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 107214061027352) (lf 936859786321461322) (lf 5570453523)) (node (lf 135801968320663) (lf 136347495333912) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294605) (lf 7896161322331974303790) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599027) (lf 122608163455024) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 131954482479176) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 6715371533333206204444) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1117024657037197364) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 945830694041813000) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 9002857866071852417044) (lf 13221601413)) (node (lf 127005875314855) (lf 1008901983706660880) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 6715398561528040243240) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1080980466318344264) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3195245) (lf 1062963868517138480) (lf 10537246859)) (node (lf 130853629116558) (lf 9298239956233342550032) (lf 130853629116558) (lf 130853629116558)) (node (lf 990909030104334484) (lf 1135030262674980904) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028069) (lf 1117015867252473942) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190542357) (lf 107212853116956) (lf 1098999268511744092) (lf 46731190542357)) (node (lf 66524279021593) (lf 981886979388424216) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890977949) (lf 9298239972726016966702) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 122609104093258) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 123159665205334) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 783712102170083356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1080963973643862070) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 891820487486259208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 9003001981259928535060) (lf 13356032135)) (node (lf 31339370061833) (lf 7822239221555506102288) (lf 31339370061833) (lf 31339370061833)) (node (lf 132505178595473) (lf 123156577026088) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 1135043453861691464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 3449251) (lf 1062957276145221682) (lf 13892706439)) (node (lf 133602945163411) (lf 1134992876326060056) (lf 133602945163411) (lf 133602945163411)) (node (lf 5839167561) (lf 819750794793762862) (lf 5839167561) (lf 5839167561)) (node (lf 16712130803) (lf 990866691188293640) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 107214597963828) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 117653516156952) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 778327) (lf 123157785034804) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 945870277333106768) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 819734300642705424) (lf 270363) (lf 270363)) (node (lf 7047094345) (lf 1134992876326256668) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205487820840) (lf 9298276005921082507318) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522833) (lf 8707908112678497615880) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92918464454791) (lf 3293521) (lf 891820489767960618) (lf 92918464454791)) (node (lf 1400875) (lf 954842291477479440) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 8855274917277769089064) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445818464107210014928) (lf 131956428636236) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697059469) (lf 3506559) (lf 909834889485434940) (lf 114908697059469)) (node (lf 64325524299797) (lf 95662612267032) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 927837185985019950) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554745) (lf 1098955282677751820) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3825410069) (lf 1116999922186387510) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 1135023662652096536) (lf 16980091067) (lf 16980091067)) (node (lf 876611) (lf 131948912148532) (lf 876611) (lf 876611)) (node (lf 2105595) (lf 6789068426640514777096) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 6862891436130552741904) (lf 1826971) (lf 1826971)) (node (lf 1053955576127045770) (lf 963856087936204828) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117024664621449384) (lf 9298086856935755857978) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408159) (lf 9002839847275296391180) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597587) (lf 3260721) (lf 846758097833033748) (lf 1597587)) (node (lf 15302197380) (lf 1008898685171728400) (lf 15302197380) (lf 15302197380)) (node (lf 114912858300559) (lf 9298113862040845713436) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144652) (lf 131948912148552) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624500363) (lf 3514795) (lf 1098981670956531760) (lf 13624500363)) (node (lf 15906349197) (lf 9150539902853831098384) (lf 15906349197) (lf 15906349197)) (node (lf 64327672045589) (lf 1008922876038512680) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 1008926177526235220) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 13086818328) (lf 1062960575888064586) (lf 14161191059)) (node (lf 1107986675685179542) (lf 927841584031383576) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398229021) (lf 9150539919346505515054) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315739) (lf 828760194346844210) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 117660831105100) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 7600815248872875294748) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1008908583326662710) (lf 15638241477) (lf 15638241477)) (node (lf 2105585) (lf 1098953083654111240) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1105927) (lf 3440955) (lf 945863683820109844) (lf 1105927)) (node (lf 819750800968704134) (lf 819734300642934800) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62127843434569) (lf 7822203205952626606120) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194347) (lf 123159664312392) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 3408241) (lf 1099005860212703280) (lf 702640716170477700)) (node (lf 62125695688721) (lf 85765396856856) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269653250196) (lf 819750793317351470) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513108) (lf 1080987070501879898) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 83417800140907063963435012) (lf 954870333855924252) (lf 8707773038774536716358) (lf 83417800140907063963435012)) (node (lf 16711622825) (lf 1135009369000722456) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 100060658843700) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 120959433171036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682637) (lf 123159932780579) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023044231) (lf 1008901984511967260) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 9150512902146787754038) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 990899679288590344) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666164743) (lf 3293515) (lf 882803394639970342) (lf 22541666164743)) (node (lf 10920940896786848227366) (lf 9297978747454954586128) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 131955422773392) (lf 819747495990444072) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991999184976) (lf 963886874261880908) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 26939175854093) (lf 3375485) (lf 9002947954557074407474) (lf 26939175854093)) (node (lf 133053122240658) (lf 837761893560287256) (lf 133053122240658) (lf 133053122240658)) (node (lf 5839069209) (lf 1008906383766503470) (lf 5839069209) (lf 5839069209)) (node (lf 16577880279) (lf 107761535541260) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175943) (lf 113262784528436) (lf 3691175943) (lf 3691175943)) (node (lf 1126002723126591642) (lf 138546787221528) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827031) (lf 5100863540) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 990907373118521426) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221207) (lf 927820693310210064) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 1008906382558543900) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 981886979388538938) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 8117234002149041668108) (lf 3326229) (lf 3326229)))) (node (node (node (lf 756683911430455428) (lf 3227987) (lf 8117504234619358806058) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 1080943082922901520) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 927833887450136616) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731804368) (lf 1135039055815114828) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114909770817677) (lf 79168327147536) (lf 1044942878306795580) (lf 114909770817677)) (node (lf 1499191) (lf 1080959575597105176) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1080959575597318190) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 107762072412180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378251) (lf 927848738104918074) (lf 1946378251) (lf 1946378251)) (node (lf 16980091037) (lf 1117010363385823256) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1117005965339246644) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 8559955857719852957704) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 7822122127965194256400) (lf 1318945) (lf 1318945)) (node (lf 59928820162635) (lf 1116978477548503068) (lf 59928820162635) (lf 59928820162635)) (node (lf 7181262891) (lf 1008923976758116410) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 909834886264209420) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p34220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15748e951758a7a45d221ac56108694a9e1cf91508a17157428543a587360e921d5c39b07550e8e1cd83a287f70e7c1fd43f5873e0fd21f9c39f07e510be2b0842e885b158421644338ac210ca242c3a10909122e1d0848a878f0e741e344d58abe1352269c55f09a513462af84d087930e741e443c5873a0f121e0c39d07810f0e1ce83c287ef0e7c1fb43f9873e0fe2244c3a1091113362af84cc899f157c267456b8ab615aa289c55d0a25143e2ae850e8a1b157428645118aba14422b4c55b0ad1159e2ad8566a50f0e7494352a58b5647f2907c209241d46862af91a0a54700dc8c3488180762202950c36f1ab54976016925d02954a7e2ce86c0a40f191433f414582260b3c9038144a53b042402782428fcb235c3f2529b8a5235e294cc11f02a51fde3fb81e8a52f16742f792958b0e1b02404c8d7101120d646b8834a527191433c529180c63e2a947c23f048200342be821ea51b1f74466528b8c4e18b42c85289832a053a157c787055e07f2943c0570b920f22942c0d501a20082941c53f0ad53fbe811909b033a3fba8aec19322b94a06248849d207d49fe0668154a4fb06040d4527b8b3617ca3f9c8490fe50ea601883a8a4f316fc2f9527789ce13645bd52758c8218fc2c848d591ae2352939c0bb03a549c62df85eea4df411c2499130a4db0e841cd84baa4d71e443188758a4d32d7405489eaa4cf2e2465a806315614996017804b00f5498e2fe80890af609f44548813908e204a930c11f0911497e92c925aa4bb005c03d525b8096091292cc5c70b861e1a167c217059d495e38e835aa38f1e448e352558f2a0e3a243c3a1090d494e2d880430bb601c4928c8b10f7f22743df524f8b7e0902926c0c3054d492e38e835ca4931e243528738a48308241c55235a46a4902923c5fd0bfe447a922c2b3248719343248590a4830854044827ea47f13a471f523d89c2137c727523b8f420e4a91cd0052012100c7ff52378816100488d523590161f0a919d01d02ea3e2a918c039029548be3bf87770e1548b63c58738a457417412a90aaa453101489a52278d1a1a441ac5225842a023413f52238d861a3c25b52218b5a00f410f521f8b561b023eec89d0fb91f7e42387dea43b16142c38728a2e717248b9521b827a06a290cc59b0b7e47b290bc7a104220e3a90ac7950eb9484e3d082110721484647088e3117d483e1be920d8f2a0e42905c20d07211d8605d80b70ec2013c01052098b321cbc31141438d0e12740898143059e481e41187d8a40b47b43c787868adb1e842b652038df21c043c3520182ea12740a151ff811a09f2411c8db104547f601c821e8adb156c108856ca3f7033c08251f98b221ac431a430787060c1a8fbc025200147d61ce805101b20f228f9c30b22e547c6010917905ae0c728f7c09507e9205647788148fd7238c3f551ed8e321c5c2c851eb841a47a60668108a3cf182432851e5812a0fda8f1c79b06760e4a8ecd12723b2445a8f0c60d07e61c7c2c851df8b3a1bfc2f751dd83c203ba085c20d0215476e0c184f8a3b3101c80051d78c760af433244318ac2036421851d5812a0fe28e9c71f08f2143a8e8d127081e40028e7c20d021147361bd8758a3971c540c2834aa3931c948e3c63f0f0d47162ad85410ad5470e2ae87270f0d0e9e01d83a6a383087c01e8039097d46fe35c875aa37b08441c951bb8d3604a416f51b9819a46de106810283ab1a2c2c886d90d89074e0e981eb03a946d62db8045076d1ee646e87b8a367191433e470d8066052a384c70d0ef21c228d8c72d081e188a8d7c5830afa0f1224fc72d093e1aba8d6c72f0d5d46ae373816b063946a600a800f00f9469e00e800f074d469633786690f0d468e24b811502894686373816b09a11f6e45e87da90af215c46d87c2a33f1bd437d8786a33b00dc1d3519b8c8619f28ccc1ef03da0adc3c1831e82ab191415b414f8e36143a042c1550022053a041c085001a020a8cbc55b0ad946561cf91948c4b16fc13483118622188602982448adf18942b786208d0322b40a5467b8cf61dec34051958c22027c1fb5193a3263fb2456c11b023207f23ffc8ad0ffd464e14e90aca3230e6c2d283a68863193c218518f8c9e0ada8a9c5610c9e10d23b0c1b1037202dc0fe811922a51d7e3af87770ec1454e05f8021036206e48a95185a2f207f2403c56108611ed63da880690a72274429484b91b6215a3d2c7a5109522b646d88aa91030e6c8c2480b91b6202a3d6c7ad11011ea63d488ac909b1ea4426518d873616b41d3518b8f6220428c4c78b0cc9200646e8800a30b16a48c251878736167c1d3518589660ea242fc39b074d1ec63d8885ea307200446e880ca303236c3ff517f8b4216b488e4825904a203e467880ea2fb16cc2ed47d3918a1f4a8bdc16502d200828bcc16702c600828bbc55d019e032c010847b0a1e143430683f6a2eb1c6c0c6850ea2e7015c122517186e245be1048390a2db20ec47788dea2d7047416f46c980ee01e401046c38d9216043615169823a459e34882dea2cb07b40f981d0a2c743ac20290e6a2c3439c20390eea2bf161c16a8246a2bb1ddc143835ca2b71ddc0c5835aa2b345648ab8e1d087f10fc72d51599cee3934549c44708722a4a8abc445087638aa8aac04f22a7014c0fe5151806e0eaa8a7c03302a5) (ReplayFast.packedGroup 6 0x61c0c48020869b0d9c1a652f9841a48326c7c18d03a1223e44788669177174c0338d8e8f9b1de43bf875c8c47188c3e688baa5ef099495252f58dbe1e1a979c3e10c7a105a34ac6950f0d4bc610492ef8f3e0e42976c77b056d4bae307828a9b271c941ae48c9818618ec464429f9b260a7c90952e98d161b12973c2811a9207d492552e585021ddc3bd835d03ea3522971cd490f020d721a6c71306994b863cf867ea5bf0194078466781820784333429f86f20a7a96ec03707494b6e40a87cea5b314d42b544f98e2a0f8427c52d780f24b1605c810a9b3745e418f4d7f818e106214fc37b053d35e639385129ad705f40d4429f853e364a5eac62f0b21293e05c80b500410dd6289851108e6154214fc37517aa366c6bc8529053e293a6adc033017d0d7e390835e962f032c084435f831e0b641af4a4f86c20dbc6ad8b17030208046cb8a4f015206ac3f787d30ada114c6b58d7f00ca03140754d9788b215b21bac7a106e9352614082b486eb365c2b68d791b360dd45ea4ccf8c3a1e2c29481830e220f8439d92c509f10dd630e878b0a520dd41b0821107260dbc19c8d5b162e35241c081810e2608040ac873b11d2237c3f8883b03560d3405180a904ee293c22a8d7f0ab207a406080c70206333c13382b0a5ab1fac3fb52a18e7623ae3f988ea853f35e414f8a4f088e35aa14fcd792542365c3ce92d7041e0a7c21b8107019e4b5296bc4370cfa190c96acd7f087235aa6c3c1ab255a03ba1bac3750f3e361a969c04b048547768ee81aaa5a316fc12152cf8b4a0e8a966c4370ad94b2e0c68510a59317241e352c783ea04121bacd930f420dd2962c84711d14a862228d6a98b704dc0d447678f06134a1bac37b06e9199e1a682770569198633387670cc10dd66c98d791ad6316c6cb84450ba6366c962861d0f16199c45f88bd25422f54105878b06c20dd46ad871324a61cea950cd971b3618743c583610a524a8439d52c58c3a1e2c1b082c1057a293c66780cd06f20dbc5ea8d5b0a520604389873b11be239c41d88c3069a197c13b863705694b0e3b68662a583033415a45438a864aca95fc02f043d4af606692aea577083c2b54d8786f6361a95cc02f24011f8e3f587e2a56f02a40d752b5841e465a959c20b0ad501fe8ff807e9b0f0de46c352b1805e0202957c6450569361e6c38d92a537193c15a4d879b0e4aa2153c63d054d4a0e2df925aa4c7167c1d14d87870e2f546cd929b1b0d363e07887d70cc9361e6c98d6b18b6366c1b09283162e2f548cb856b1b0e10dc03482010a66363c6bc81830e22498c52780a9035603cc956c7d30fdd4a0e62d9283149e465c1b08d7924c64a8638992a0a507316c15d82c1199e365c322829b051a19e415992818b4249e2937c36f05c1361e2728d86a4c710dc22c84551b2e35fc3c585d30c3a18e432f92110e75494e28a856aa49b204c3fe5229807248062d0821ea3ff011c02481fc8ff71ebc3fd51f983d222a2464c0ef0cc61f5e3eb88c8a3c3190c219407b802a01ea8edc6430ced474606280f0a38f190c33f51bf8c8a0aca8dec1290d360b828d8c7390b321cea3b0c0330ec145de064917691f3085493148f78b4647e247ac3d524a5050e10b814291e74a0493748ef804e480224fc599093d238e2cc91b091c3474489148dd8ab64a0a46dc40724511c6638c91c691af0e1492648cf8bfe47fa462c79f0cf9227e2aa91da913b1e748de4891873e4782424c78f237d09fe10a827e84fb085413e43eb872e0faa1d8c39507610ede1ca83b686130e0c184422d842608b2115c213045508a61098228854f0e1415343e7872e0f9a182c38306090c0e1c1830286930e041a442a9870a0aa2168c21705a111b61cc846c87670e541d943b5872a0ed21dcc395077111a61cc846888e30e64238446b873211aa27cc55509f1105e2ac84168ff321243fc4839909220e23ebc8490fad07a644f81e88fe3227c3f84863913e218a435c89f10d5211e44f88908fab227c3ea47e7913e1f9a005c8470015208642388208f9b211c3e647c1908e1f023d7c89d0f5d226e44e889a90ef227443b47cb913a1f2a461c8c5118521a64628868902f231440b482d91ae20b245ec8e311c1223e471888e907b238c41e482b91c620aa452c8ef11491ece47787b2911b23bc446486591de219241dc8ef107520c64778830913322f444c488b917a222a44bc8cf112d21ce467887290b7233c42d481d919e20723e3c8cf0f8d221e46e888690e32374438481b91ba206a450c8db11411e8e46d87a290f7236c43d477591ea1dd2478c8f90ee923b64788774915323dc3ba48a791e61dd2452c8ed0ee915ee452857a9147228c2bd48a1914215ea3fec8a90af51fee453857a83d31fec0f447f98ffa07a23fac7f903d11ece3fa81e880171ecc00547af8f5e002a3d5c7ab00151e9e3d3800a8f471e8c00552ab807612bc1d5434787020d1a1a5c38106950d361c0834c89ef155427b44198ab2106221fc445087d0f961cb83e487d30e5c1f443e3872e0f8a237c39908dd4a262ae928887530e6c1d4414f8aba053a932c26324c94aa6108923aa2a30e6c8a85261874249828f9c5c923e548962ff9224a3df0e7c8f751d5873e47528e2c20b2389472e1c091caa3cb0e7c8f251b5872a46d21d3c39b074d46761cd919ca3a7)) (q (ReplayFast.packedGroup 6 0x12ac24353bf801a005c0a853bd811202b29ddc611013e0a2a9dcc6590bb14ede2d6928ca7674ecc73453b584c247f29d9ce7909c22d629d8c58507ed4a3601e885e91df4a3447753af8f5a21429d6c4e115454eae2ac80c703d101c60ba8070a7532a4c715843d14f94e9e2e48057048d4e9600a80bea747106c8ca53a18b620ec29cfc4fb23a94e7602683c6a73702342ff83e88d5b1bac24e86aca2a316a42569150a733181431a53978b3e4df29cac5950cb2187a9c9c69105b94e4625881c501094e3e00d8150a71b07148a7538b8d1e1d3c36353898e061bac14f538787aa16c402183b6a70b16f41e353838dde0a7a9c0c4ab26ff047c0a8537d8062217a9bdc5a907514de601793778b56087a9bac04b047d4b9622992e4a3c3115c8f048a587021c4c4525373979635b41b38d4c8903161c1e2848109a94dc63cb85eb0cf11a5634c8694a6df1c4c39d536d8152080c0d5536b8b524672119c2b5056e0a141198590a6d307bc40353678c0e18d29b2c1f30a254d8e3bc87830cf14d860cb87270a1d4d7e06480cb00414d762a0935b8f324aca9acc1810e260d2a9abc37724954d561088568a6a71e6422f9196a6a30de41c8534d841a4cd619f9334a69320d441f52a18a524a8299bc83d11d94cd63cd8392a5430d9c950533186ce4d42997d17b09a5146e290851b1d510c2619781590d9e0c22995d23d171248fe5a584dd16f548f691e923f1d6d4c8e2e78cbca64305ac26a511ba472236c88d4123824e048c0fe531988f61532933c4730999477619c889ca3972ac421e8e92a30b062c1ae515d8c9e0364219515b82c24cc2464c6910d8917de101878b015223222fac5f50afa17da864c2030faa1fc48ee46d582c21b540f49099906e0c1a7c6c0d504720ada5f1c47309a1037e0c0838104062f8c0d280df01c61fd43f2817a97c71fb43f487e50f6603840bd41d197c607448e546638b461b021b8c04104590a5e327933483a31cac0e88371031645c41c5921322b61ddc3be835d0cc6187484c909d052e181c31a915d039616042c1811d22d64c3419c92671f1942661b892132645198e1b892131cf1074699084492192198c28a85230a3a074278bc7a10ad507461bc83912426426478b8777138e11847538ec1031a073c0e885110066051c05b841f230a4cda331c61d08921e2c1bc9213213242742308e0b0e261cec47388c30cc618ec69891d3852235aa864d3210c3a112414f93190a2a148c28e82bf053e0de49098e0b265634c47538ec11b9e474c0c682cd218a07448648461052e35aa98cce0f057e1e2c1bc839107161dec1918e0b265634c43898dcf0e760b345c488e511be056441a883b06064c641a453219c1e39e28e5d1cb17c549a62d692aaa4a71e848e251cb9d8a383e1bc921297c70a7c7078be314122a348e58a6f26962ac28e5c5290c3a1e2c38981810e7623a43f889eb184f04d410081a897c7383c5f1934b184d381e388873a984f30ac3c582031cf21124054932311924c825f1ce0f269a1e849349253269a1e845f1856a97df1dc41834be3853e4d3495483230f161cac7038c0f17de2f8c30e8713059a1cec47288df105a20ec8e58c270a661b0c60e86a9265d381e3c582032692187405492a1167a04d40d787f111d21cec39f8e070d5214cc6fe534996ba36e46f78135059a1c4c0c0834b26674c7c0d452699c1e4d343d09253053e4d349548339269249a41608def17de2cf422480a9040604d403180f3255a06ba934c2c10f161c4c9348c0f15aa112430e820500c61cec47488df11ce1f5441d88c301e2198c06186370cce2f0a934c2c125520c8c3c5829f04060604966933324d22d749a8c61d25414cce101813500c606a43f687ef0fca1f4c999817aa6931e2c64c8bab269231e29a6d34d269f30ac2948e78a69b1e2c6158e0b1cf24d26101861d01524a82707c29f156a30bc73e93491c1e3b149a5c36f24254d2629480a90406060438981ab0fda1fa43f787e510761f4c1a582cd1ba63b14954832306722e3465c813500c605ec0f2856d086e03aa9a3c02d00f94d1616691caa67f058499f5343823a0b6a9a0c16b09a54cfe2ab83810daa0b341838839907223c299ec0c501863452118c2b7046208e41a053379c160a7c99b8dcea6771dfc287533987420e7c286533785b60b34842533581b20ada999c1e501e14cc636a8306a65f307414f8ad5010a04e481482fd05820afc5d58bc3262a4b8c5f182cd17dd415e00b814a90db1aa409e90568ff31fe4436532d832207f2995c2c1057e32d498a8d30a6531444993c1f5100d381e38987111c0d4c5619c83930ef21dec98a532591d606aa991c2bf26434b8c698531f8fe2210a950c1810e264a840d5531d91d61ce298dc38110761ecc1a5815705960c7298cc22104ee0aca98bc1f50a214c4e11782b305621e0c9895315845e0adc989c1f9063d474e16e82db024a474a988c47323414b8e1b792e2a5370a046b5c0d9253504ce0998d6aa61f1c94144835ca61b00b48ff8020a61707d4084530980620e92983c7eb03554c1608e8150a607065c1ad53018afe162c36242d3850e0b4a97fc0c501dd4bf6138867a9193187446452e58f3a465a971d2e505020e440f581ef25c50b4e1698020a5f716842f945438f3e482a1a6c7930a8506260c0834c830f) (q (ReplayFast.packedGroup 6 0x4940fe552587a2444aa91d1611fe554862db83b8aa3f065c0c784889f973f2c1e88fd6aa3b05ac18f551b802e01f2a09c5b72825450e1e99142aa3304941a854e78206539c085551782461222a8ac17515b5544e0c193251c0d54467e1950f87a6444aa86c13502f5075ea8381ad835a075c0d755078d4a1e2c3f687f111aa23a4924873f0ed6541aa85c437232d542628a8f16aa0f196437955058d4a04d481b5503a50e47d41585501878a035415854ffa9de015c3279498a9fb53f4a7f89d50652275aa7fc32f066a28faa7eca5d053e0c9c4f55065a0ca0a7c6a3832f16294196832833506522c9a832cdd3064e2e327c1d0651f56093c7c1506584b6093483254fb89ba138c5b654f98a663c5aa7bd1bd064153d662594f395c204d45cd54f195d232e42708ca8a9df015c121482b905620ca3ffc5b3289a1ffc2ec545b8d4a516a0e8c1d11d950d461a882e0a9db27b42738aa0a9d704f481754e98e264cfa827c659224d4136827904ca47b48f4753505989d20a7a827c65d0cb64162826d04f0cb24132a73c20f08b553963bd87830e15538e0078015010147e6367815923f1538602580490641537e3df8810a9bb460c11554db900a214c8da54c9838e021280bd0171fc20bbc7f848d9a9922362058c0b129b307e408154d7841a0e4aa6ac1230915534e3bd87830e05534620e9194816315fc2be94c7020648fc0668650815f1f1c40140038162000c05754cf809a501aa66c42108b5532e06682b0a993230c32f54c783d607d408154c5840e072aa61c41d23c9530602683c4a97f1a1c08982d0a97b081c08142cf82260b3aa42c5810afa0c2c9fa801705c545de0fa91768467490c11946d58aae1b52118c0d5046147c62c791f08d57166435551ad85ee46b2a0ac5952829120600b84808bef11242fb486d8a4e21b20a1c2ef028549de93b9484a34700a48d152f3818e4bca27cc18509f14e2e251938aa9771e7c1c9549382ce524a9f9c25527e50ea62d483a8a6b30d9c9ac48dd8f262372467c215119d478606791e0a2eb15748ba54b9811217f413e54b789f60fe29e8c03927a152d64568152a6831b9c9a054b38b7216ec3c3535184124d42a56c53b295952c63678306a95f168413a54ad88e652a2a55c01b002203fc0df80bea953063428754a7841615a2a52c7830f021a7493a54a380aa0f0aa50c1f303da0732a4fc01702ca1202a4ec60907f5526e1398082a93317041e24e5b80a207f2549ca931512110472d5497a92e2abc2228a88a92f112c2238e76a92708d418f43cfa926525c1ea83cea92f524c7dd83cd1f81524ea498fb6a92b09b40415493879e0f6c88743cf879e4492a48c5b304550f3e1ed83cf22214ae613892b8a91f1a54170523f8ac2033c0fe492b9256164291ec6e9247a48faa46d0fd080643daa45c5571d6d522656a81391839521e1028ab0a90b2e2426d8eb6a9070b3417e548186f64be2a3fc6470b2151f63c088069e2f084478b547b813a140c1fc54798ef61e043ab54778f1e1c0a996c55d265951d6104838e859f1a1c1675473809601f2a38c6910d8151be2d58261043d51b61368080a8d716a425683aaa8d316b424683a2a8cf0bd4376546584c64de292dc26724b5518e10a82a5119d508ea118b12a8c30c2c16e545f8b4a4672a2ec29d1dc123c612492208fe71fcc47846ab8e5a1aaa47cc2a511f1516e3538eaca7cb0a949f254598036052aa2bc2fd28ab20b441f5453823a052aa28c45b1e75513e2d683a2a89b16cc02082550455512e3a986c68ff31fe420b544980960202a23c691288b0474170544384da4afaa20c5a926f913d62fd840309ea0f8aa1fc5a5255550f639586c0a877027c30883faa8731a4417054378efa07c41c8543597162c4c3528b88a8672b445c18521171550c60e68299039d50be18f82dc83f707ec0f885a526fa4674081542d8f8e1eea99bc715266e4d12a15c2a5045550a612492a4a84f047c24554258b4e47f2a11c4e11b15508608e9230a83f169c95f541d8aba1584a0dc60507e55066393819706b94b2602b92c88753129c1d454178f2e1c2aa0ac25b27714b1e0f592c6a75b4eb455846ad8b2e1ab2a09c045045550462f885f30c86480aa07c5bf27e90fa6045840507d15036476940b907a0d2aa04c6710c6a1614301860124064f52a03c5bd078950163ed87c8a8074ebc23454018dd613aa8d1c2f7033a468a9ffc60507ed4ff630883f8a7f7022c20380aca7f3151c0c68550a7ef063428943e7811617ec1f343b58b620f5402183b4a7eb0c2c12253f38b660dc29f8c5b107aa176a1f3c40707cd4fbe18582dea7db187471b53218dce4c829f5c57f0afa106c1e293e9802a0fda9f3c28703260d5a9f2c22b058e2074401422789f64982112c213044a089c3fd53ab822e4eaa9efc5bd27bd4eae344846e91534eac45453e380120b429c5c5a327154f864118844a7bf106c1e053db84964f6a9eec011003602fa9eac59b27a946b624b868523594f6e15282c2858b0a9416248e38bfa238a1f4c4f507d14f6603792510bb14f5e06e80bea7ab19c42f653c7804a4f1a3fac8350fe94f4e2c28634a7a3071c0a653cf822e1e8a9e6c5a30d7e162c31a53cb8c0a47929e4c5a30e9e1afa376c6ed053d4f1e071806ea78b162c36053c38f8602aa9e0c68f023e) (ReplayFast.packedGroup 6 0x276c5a682bf15e9582625d84bf08e61532afdc4e91a620afc5584d2389c2348aafbc36517c956f6ade8bc6abe30e4caf5c1ed063d4e9600693a4abd31a3c90f4d2b95523afc15f8d2aaaeb1e043c19574abc7179c317867a9d772b445928b6716b250d45c58b390d9e15643c48ebaaa63373c7648ebd1c163726166933297bf2f7c6a28dd12a623722aeac77b26a10d463c28783064207f4a938350ab97520431a55b1826a1c4cad855958b4618d2a93c7850242549a058c0b10ef609b4a6b4fd197a2332c6ca8d7d1a8a3f446ab55318402572aa7dc2870141533610780cf08aa041aa44c26d04c60c7a7ebc09b2c1d3f46100838503021c4c367855911513af69a78ec8816302c43bd829b24153ace7628eb3170d3aee294959a9d67138475a4e9d8b820f22746c7810ef61d64af586c488f711ec2894e459c8a197432c8fd09c8b3f3c32d8fd68ff357dca44447b8a2211ec2a844598b625052058c77b016257c408540b188b21e0c3fc80b1017202d48ce95e108aa3a32058c7f908b2533410780b10432217a3fcc4590f061fe4af18455084258223fcc4590ef61e0c3fc92bb1c8a02e405a845b1d1b1084af74e45a9b21dec3fc92bb0f06391421095ec9c8b1dec3fc92bb2c151fe63bd95f10ff12e1614c921296af43fc1ee8fac8ff310dca4084590ef618dc3c194d9299a083c22a81032b5e032ca4c84d324164d44a6b959506de0d8419182dd16ae1fe42998b112a822d1ca98829e968f139c2708e3096232d145a384d9169d1fe658887f9170a1384af44b859c7a38647208e451c4e333c5fb4b11ac222c425abcb570a662df65be84df09d2139474e4b7da9f62dd426b8b7e96af2d5c26f84e91d7a3a346118e6d1d66333c75d4b5796222df45ab8ad516ba2dac5c28ccf17212d5eafd84dd2baa57e430e8b5696fb2df426e8b8cac234cfc5a7560f8c160a2ab06d23f08b5580e7278e510d4a359aa66d4cd2c05582e22c845aa99b1164a665609ac0602e405a95eeac0f081c05d8102ac0b4d0499556038f065364af65601a576116aaffc5c1078153660f694d880b3032c0b38058abc315f4af055fd802a003411a917900b12c4658c8b0d162a2c2c5888ccf157d57ee2e790d4abf32cac1668b3e8ff3330c3fc8d5eabef551409e8b74abeb1a9cab68b76abe71e043bd86b50eb111663bd84592be30a64905488f911e2d62af7d32f265547c6a4991f0a65f5634997533f96a22d1c596933f16350b5e2c882d7149d569e0f695a688b31e0c106810303f2190c32095d709a6042c22c932aabdb134c995523da4ee48f2ae6c6912b9957ae3c0877b0a721d72af4d5311ca5579e26e8994abcb0a841ad828aabc71e043c2877b2966565caf0c57f0ca1577e42a87c100e5577629485211ce151e635e9478abb718241fb55d98d22487a047c091011e07f2aebc05107895756a8785cf1fad574e568813d16254c2e0f5930aaba318248f255cf896e12fc34786c0ab9b562c25d55cb826a56aaad2c1ed2b4957263c0877b06e61d64977869103d6495aae3d16d26dd56b632086430f0613a427384e1120a29dcad68a78929f19043218783129e49d42738cc72b22138466455c599c656ac66e55c3875a1352ad5c7110a42060cad555c189ce3982adfc32f197d54c672b8de51b5e54c4721533f8e261e2499f55bd826a04e45ee55bb8a7e3c5aadcc13718a1295e2738a56ab6f237ca84936eab6b16e42f855b3826a0a7aad8c15929060b341a48828ab5f161c2c58650ab5b564493a55ab835223ae4759248a7c307b4268436da7c20db2ad4c31d0636059c12155a783f20422ad2c1f9020d568e1b180deab4311d4268559f83d60e42ab5c5272ad523663c686a50c3a2364379559da37a4682acdc8a50e260d9c46f8738ab33149c999d35906ce060499955978b7217b2acac33929ad51fe325947eab27084499a4fe3827a02a47f1559188ea563e26884cd02d20f12ac6c3a1073a1332ac5c3a10d361642ac4c33923334c541179198ab0f00ac04055858d1e1b12ac1c4750999560635386a5194955fe46f9248aafb138c5c4557b9cae38ec3538d6caaf33a043538d7aaaef30ac2748bfaaabf13a4760488faabe387227cc4f9111e4bcaabac51303e61352ab9c139174155c6647813918993a9eab884e509d23a9aab8ce3509ce393aab7c139026e2ebaab6c6a30d4a2c3aab5c7392ad323ac0d455678d520a7aab2c6a50d4631423fcc3851ac234f46b28bcb0ab2031c0ac87f8aac732d42748c86aac313a467e555f89d239e2aaec3df0a250c1e41a83068ff30f840c182010ff14a76969929caab716b42d5913caab3148c20952cb8a7a4b2aaabc7e302f520e62ac81590d9e20e2aaac13513f1554e2aa9336aaa3337c1668cecaa9f12c4042554d81d64ab40d6434990620d22aa5c01b002e036a1a4c83b06060a941a4554982d60c82aa3c0a901d5306eaa38c1b17a5551e09a81371b09306e09c8c1a90730b343898789107252c299bc383266d350619d8704978f2f1c09b8d40aa8b04d4a44554383d6143aaa0d53f1ca61394755553f89d2139c71b553d9c9a13a4762553b8a7e12faa9cc3ad268154de0ac94b08f4f01bc3dc87a6aa6b14442858191090d54ce45e88d2aa631e2ca74552f82d2091aa96c8ad02d954ae6af8ccf1ac954a622a92b4aa4f)))) (q (q (ReplayFast.packedGroup 6 0x1dcc76042f98c863a4c2ac829f026a1e043bd8dcf02b2568c705836f072207ac0f6835b059646ec52c882905f1296631b8783106221948ad84192b863ada52bc6431d9230b46ca8e95066a156452b8d95026a0cd43c0877b0f0637440ac95a31c1a0dbc1c881eb03da0d6c8dd84e109a23ae252bce950ab230b43bd8d95026a1e0c19c838d07260dbc0f68e0d063a568c8de815b23423ae21bac1d10c8602c43c08ab11566292c5028335026a0da410095ab09c22aa45518a5714b6560c1b78197283246541ba4a57840204d43bd878106720e341c991ab06de07ac16591bd14d6280e99985150a1d20ae8de93208ee718dc20c8417075a0f7caba422d808a08b20e8c77b26a202c43c0877b0f06074419c838d07264aa41b0836f06f607fc0f581ed063a0b2c8de93ad2c221dcc5df82bf18511dceb0c87731b2204d47048ec7266656ac28a850f1a551dce15f9633066a04d46998ced0d4a515c9ac41e78a4e316a0e8c091016218dc75d836106de0dec50181d10ee658c459383830d9e0ca44158ad316762e3c16687130f12079a415c2bf157a2bcc5819611059a1c4c9ac8f1710761454abf4773840a1dcc4158d4717c2375409a86a52b5637346e594f9010a1b0c6e28fe31b6d20ae10282bf176232fc6698ce3026a0cd40c095c519be53e466c85272a0e486a3b9c63707060cbc36787731056295c6188bed0f12229e16687132a6e20cc41a883d114e078c1a54a57840a04d41838e1109ce56ac6fd8e0929f23812183c13502b20cbc183482b97a633346ac8d9903024ab43f496251aed1dce36786370f1a0afc3b98baf1766139c5dc8bbf29f2554c5de4773857e0cbc102877309ce295c09a86a52b5620ac78b85152a0e06a40c08ce90a6633aa415c32f19da5544a41882b2a6d295e15f878d040a58cc78b8515198a02a4998477382b20cbc6688cf3026a0c1e16681812b4654dc3b7940b10650746b0981d12c5e374a0e8c29f060e0afc0e882111d890c1e0ac832719e22f0c69c82cd026a4d64ad1883f0ee60c1a501c63729fa549c50189e913ae273c4ea89d913da1e341c186cf059a1c4c0f3d359107e20f441a88ed03ce52c2501d527140627d451f8a5f040204d452d95ab14b253e452b4a03aa4e53f45018a4d140e28e453695b1156d280e31b95270d9e53f43c684e72b063c5c5388a6513e627fc4fb85332aa6280a532c515040253b409a95072b5606a40c08a650a6629a2a76c78d144e290495688df148a2ab630e936e94e31b3c52894ed14e214ccaa98aacab072acc5358a05146e56c45255527ac260a7c52e8a0914de2ae41008135059a4ccc28a8f1715614ab6418883b06120a940c451cbab8e062275dd2131d753af60f6856a9d7702c475d96112a7a0afcafd8cfc9d773aec05896409d7702c4b0d4d1385b6005ca934091abaa02420d7c0c50186344a048cb850ef64ab40d78b890ef65854321963701621e0431b80911d7a3aea751c02b017d06be5c29615035e3a8c3bd89430f060a6410d84e7072249d42708c1903da56846104ea38ef602c49ee870d2c6a0ce4b0a96370162190c31f91e5012206bc8e581350f021dec10093a50c821e0c14c821904360a3c1c880bf03d607b400e835d24ea3a8c1e495a106ea139c7548e9f2a630da4ad54ea389c254c43c087830a2a1444b1e95830a37146c7518e70ac7b3ac42908eb8aa6304d410087810f061384a9883752b061534a279040aa63371c6ff8dc91d71521e1b48e0ca5e707b41c851cb8ef64ab43bd8d950f121e0431b8d4502b23f4475ec299051e567c1ae41af816258dcb0a8091053e30aca438135035d024631880910cf506be3bd92ad0162028cb0a86431cf2472c75e8c2b053e3b241b481af1a623a4c3f4886525e63b04a98836f051e5062751c5290a3e149475155ad843656b2b0ac77b26a202c4b0a963d06f6484cb259646ac9b0afc68d564bac2254f42749649857e33f2b23c37b24265906b0884e914f958f6b1e80b1170a5842b1ec0b12c2a5904b2380a3170a58f4a9e564786460cd49549632ac7b0afcb198bbf1a66342409a85292c7959060589615170a5902b22c2012c8704d46e45641814658445578a051566292c09a83352c7a58fe2948a88ac7b0da40eb563b8c0218d2b0ad61506f6484cb0dd61915615856b0980a32c360814b0c921304220d841b781d1057e3c5c28a9614ac370a7c5048ab91562080409a92a924260ce41b78a5d14de0b3478b85152665024610c961b012158e63c0877b053a0a643ac54c38c661642048c63f298618c43c0877b0532086410d926b0eba02fc93a80912be61a3c2898548a55b0ce4b1a41a5834a4ab407556378ef609bcb1ac299071958ce66582bf1b2158c657782bf162958be15f8ce0ac5b13a44f353ada3424eb2a93c0db2a4d58ae9ee870cac5304a424456278a6a1d5ab12c52926d954860229520ac4700ac03e56218ff22b545ba8b91167a566610182cd2b31587e35286a7154158761bd9214ac37007405f56199a620afc76251cd8f021dec8e64afb8c861e0c48b8af524ea138c26e8af92b222beab0bc9db09c613744f0959113c558565e18cf11a7258546865331975e3314660933119a156c635295b0ac2b1e2c99853ada75a5842593cb27057e2bc2b09cb8d16020afc4f5561195fa2e1c15f89e6ac17) (ReplayFast.packedGroup 6 0xa847468fd70d1e144a0b7c77b0f021d74af9869126061522058c1a503a206bc0b791dd24260d841b7889d064602c4108821b075a030c1c286431072190431f86370f06120441787890ada10dc1ba8ac9157e24545628ac1158615642c886cf0e26137499b8775159a2b3c434847d0ee50dd63c1863f0c82190c1c280c3105e120431b87f3106e219c491891d06ea246a433c6430c8218fc31b87830b22564404286c3294a11f42a7886d16c22c8459983758ab20dd241bc385267e20dc2ac84dd166a0dd45914837963e2cc45b1855706e91fce3c48b0d16162c1458385590a521b3c38981810fe64db2417c48115ae2c6449a8b2b167e080cafc859103021b545c09591010a1b0c5bb95f529d512064998ad5053e2ca459e85910406588416681812b221b545bf43ad8c822bec58041a5816205bc4f588fb03a2190c320863f0f06086cb0b859082df06bc0e891dd242622741b0836f064605bc0d283ad0c6e120441784e917b120be3c483830d9e229c2748be4890313a45e543ad834a05bc2748c00834b05bc0e889450c8619043c18bff09be13946118c1d2b22086c93a416f83a2190c0d783ad02de0694240878303a21904321921306c20dbc4178135040a1384ad580b123ba084441c863f043613a46d3896b1b521644a7c847d0d865292417c135040a1384ad584e7060e13a46ee8ddf2b1e11cc6ed4481913a484c1b7836123ba0a6c10283230c86190431f87830432086c4a78385018620bc2ac8867106e34ec69e895701be0194270859102ae350c240886b0882052c33d82731ef521ae21b8d3f015214a4aa648378ab2056427380df106d219e2ac8789040a190c320863f0c6e1e0c09b883703021c4c8fc8957178e13842c895911a8520de4ad8d510b221384ac88d52905f13a46b041a5a4260dbc1b091dd105e20dc062921306de0d848ee81a50ad920e616d801b1a25069609a8205086e20e46d08dbb1b6206040548065034920e618384e91bcd20de6e083071bed20be2748d6c82df074432181af23ba484c1b7889d06460eb414f882f026a4cf41b086410c7e1e0c10d88370ab215b409a820524260d8421b8f170a2a20e40c095a3035205640b787ef1b721f4caa34839930e37942c884df09ca3804ac88dfc906f081468a8e2d1b7e37d43f0c0650693056438982cd02f60d243f0482f826a3a5c6eb8e130ab20f7e0ac95a2875b07440d7889d0646484c1b791dd0c8602c431b83ad141227c450589fd13e627d44fb838510710eb605881d10c8606bc8ee921306de56b41008a3b15722a5c14f8a5d14de0e14063855902b2060416681e910864d6217ec4e919e90be636084ba835f0744321809101621e043bd82f917122c4c4f38ad116ce2e2ca1a8afd035e080c1b48559070a0eb41b7838d072207ac1ad83df06460bf21efc43701ca578ca388ffa875b2c4c5c58ad106d21e043bd86370f062ce40c0871306ea2c9419c8393263607ac0f688df063a49248de85150a1e50ca1bac7130f121b3c16688ed107a4d6217ec3850ab22c4c1b487890f021dec31b838d07220ce40f581ed164a1b3c17e8b7b06ea46ec1ad8b3903021c4c166940c86eb1e0c26842fd964a2c4c3c0863705fa0d6ca748b3885fb2c943c08637059646ec8ad86d5106e060c4358b832aba105a17cc1d10c860dd40d78a5705f20bf41ef8335075a305421e8c0a87bf35f421e8d74875b074417e84372bc60dd40728a570122190c0d782f9140610f46ba81350d4a0da427083ad06de39a41ef83391fee51c48d543df9bd60c1c6da43ad8ef61e0c1c88a691ff607b436095a127650bf6abb81d106ea190c0d78a5705f208143bd86370f060bf41918335065e0e341c98d7d199635141b0836f03da15641c28a5885fb07441ba8a570c8606bc17c82050ef618dc3c18a0307be04d4352836909c2219c19c838d07260dbc0f6831d059646f417e882f105221ac41d841926b20eb49908dfe90cf07441ba8a570c8606bc17c820514060f7c09a84e106d215643c18a5f06de219c5ef8dc71b3e568c0ab84d108e6139c6e14867840a04d41b495ab09c21e043c184e7060e29946fc8dff1c0607cc239850f0ee614544338deb0fd64ada52fc1d106ea295c32181af05f2081450183df026a1a9427083690ef61e043c1839103d607b452f835b14ca2f7c6e38be314d30214361903694cb081409a83692b56138427383071bf237fc5f18e0294bf18dc3c182cb23760bf4417882910d620c420c9537075a13546e343df8ab21e243bd86370f06332c1c283df06720e341c9836106de07b452ccd57063a060438982cb237a0d2c421886b03d210640ad83ad2642362a1efcccb070a15643c0877b0c6e35140ac8fd106de0e440f5835b059646eca9b883710d607a420b818307be144c6c64a03840a1dec3c08d7d026a0da427095ab1d163a3c52c8dbd06720e341c991ab06de07ac16591bd140637ca52cc205026a0da4ad58e8f09c23a2c3bd878309ce0c1c7428df317c60dbc97942f9840a190c6158e9314b20be421e8e7894b30a7c09a87810ef61e0c1918327071a0e4c6e7836f03d607b4705831d059646f499985150a42143c76042f98c863a4c2ac877b053e0da409a82050f060be419c838d07260dbc0f68e0b063a060438995a3059646f41a5815b2666210c75b852110d6)) (q (ReplayFast.packedGroup 6 0x21dea4f88790f82502c78785d91db6009c02080708763502c78785d91db6009ca4f8559076209241348f1d1e2603a4020844f00de1f0443c43b18bb23b6ca4f85590762213c439861fa7f6113a1d8cf4b0b3e176476d949f28163c3c2ac85570762194c22688751116187c82985f31e2616f48da8f4c8c3f155c374817509e10ec61d885f10b7a3d322eccf4b006217648c38f668bb3527ca4d886f0f4a502443b88b110e222dc7a5803123223da432b85950c3e176412480808c3f00c48c88f690b2a15c430f53a18ab2155c9d0549ba93e156422780dd28ae526c7b354b1911613b21d8c5590aae0ec41d991b50b5e010c78985f104d63b6a1f2c08b07c9527e7a5949f294b0f6476d549f87ae4e5c7b354778aaa155c08a846aa8c3212c44954578ab20f5c226865d1e3950fe08f8020a86b0f5c7b3541183da133aa05d4111e963da4a05803b0ab210dc42f859f1ece195c1eb91db9c3e385470e879d23b550ce02183b2a8233d2ca06c5a5074d502ea068ef71e96502c9348f4aa81b3d2c206840b1ed250fc7b2540b9eca1024a2f8f68a81315642ab803f009a0ecc7a653fd84b63c729fdc0e91e394fe63ca838ca7b3009403752d3a57e15f49694b23842a2c8a9d4d3a91c394eb635886b728fd4cfe36e878697ab18a45ea533d813e4ff2981c05726054cde2f285df0b2145568aa8246a0ef41dc83d83d51f0d4cc603280eb840a04d405481ad0fda1fbc3f287d302f60794075531f941e019456d531b9612018c52153138d2a5182981c5c907894bce034806713a94b2e37184d2a56f16142bf85f2a55b1a5416e52998302062498f936ca51355ec91d8d630d4a38e2926cb9b00c62b124dad24d136a27343538966a49b48ec4d986a512c148ee351956681a3465406883f68d271a5c3498786a4731b7c3c3869709a9486e7338d710d4a39928ecd2130f3e476414d929281a3034415a51fb8b7e09128ecd213255219142d0828d23b1479e100820313b9476615982b5009e09a42df9053067609128d6d5332491455e3c48713031245b439c514d8e2606248b69248a23729cc63e8063168143f614d9212a0b71a343458786a0a709a493c503786f6484a7fdc5ab0d8d0a9e3cb91b2818f031c1534ff78c7a088c46b4fe38b3617b27ebc6d90dae16427e8c62b29853e2e14893129ef70d849094ec98dce372a763c20f24753b1636d870290af4fec42b83e69d77114c321879d0cfd3a5e3cd94d69d2b1e3c3ab4e93805a0202748c6b128ed01d62638055078d01ce36d84d2800301d40008072917718ec06188ba9be737cc6404e8d878257fc721c5c50f0d3846a5985ec9c0b56047024e0da5920adc32795fe9c171e642b54e0980424a1402582b69c0b0a7c65186a91979380e2e78c589c0301441e14dfbaa661cda6fcc4d7136537de2c395d69beb0f1c02888069be7328c2e78ca09bbb0de49054dd580760e926e9c60d07e537463c087770cf1373eace91aa9b9705ac9a091a1186253da6e2c7770efe1c0a6e0c5e90bc647b26dfc7810eee19f26dec5e50bbe47b26d3c5e10bce47b26d0c799232d367e3cb867e9aff16f42f84d7d808619642ca825b0b620f549ec4d53822a044c8684d45a7f253142a84d3b833e068c80f4c15873a3052695c599235917de15f85f694d307145344d158dbe5682689c32f2a6d33ae2d3955a99a718f46bf4cd18dbe527a65fc71b2595316e373951c98631724a774c2b8b365022614c561282122ee22588ba8b87170ca7f4a5794ae321a611c421293130562e08590978f47645e3840d07fe3ffa5f6d0ef21d210347f946ef8dde1bc485f4be181fa19ea5efc011002e02025e9c4ff03312f1e8048401223d2e0688783d1224910fe21f8b811ced2ef62228cb2970310fc21c8e9096ff16949be4b7d80962a5a5b1c1f30a1d2d1e04e85070331280e5018c86967f19b40854b3b8cd6042a2b7c871116e15ba59cc8710f892cd6107845523f52cc60668102964f170c1204b238bfe49344674b1f8216531ca6c960c9623136c6534b0d9f16424412a905a95f716e42d085f08ca31704210865095a317542e98eaa959f124c24d914c959b127424c849120a52b2694493fe8ff701143fd4a978b86090a538d0af093a4082534c033094a4a62532c6850d5d297e85283d91f1d29762cd85f094b338fc26d8b4a906f20dc70e4a57996a13746534a0395ce13a465a49fd8baa174c73e494f9f5a43fc1ed90f891db10948f346238d3658a2056c5fd0112188c056489d913a42aa46dce171682139c71048a79ca654fc5a6489d87a24282436d0ab07ba3e3a433cb7d10cd21ae0c181811bbd21a673c95c116b1219e5888b471c72136c72148398f061704ac795fe906f455c726482f9d4e2d2cabe8b70820b07b40fc81048fe743f41fe90f68eeb1c4c0c095690e751dce1d080130736007c240c14b096d11ee5f1854c875b064423d43758a9a12fa0efc4790aa107462d19470835f20b4a4141a58c1210741f9416fa962077c1a540918ef64d4404840b1a472446c46d840f223d02460e880b1012218c41bd82a10436484c3c0961d0c86190431f919502de583c0d2801d0a9257cc2c8416f8ef60dec1c881eb071a0ce490986312b9205bc92b801f05bd05be31886410c7e1e041bb821b24d605bc2c841a5812218c43c0821b24d6) (q (ReplayFast.packedGroup 6 0x51f428944cb9b1a10dca0584cb0f061e04212936509a1132e21b940b07760e746c6844f11e2363421b946d01ca113c26593fd26fa3b641ec949a899710dca05946d0996154c3c38d8d03f2201c1f78165077a0eec1ce844f0062008496b949f0f3617b2a4fc7970f22580aa4dce1d16960e8c1d3919d26fa52b40828bfb14fa02a476e81751d994b5e22785530f0e10dc96b919d26fa0414a4b8797111e111cb168ab0a5af113c21b949b0f2e17c496b9496a937113c2f6866f2802223aa36c43728160eec1ce8d8d089e13443bf86df24c2201ca30c3ed0b2149860fa84270a2536362ac8555259a3a3c7239261275e3632930d2cd0aaa10dc93085571d621564747940b1c8e0eec22787830ef6190ca2b84d10e061c1c75f85f1089609ccad38aa89b1b4b342aa843724c2155c75885591d1e502c72383bb1b1a2704227880728c213443bc86df0b22181473884450cfa3afaa30c5551382155c75885591d1e0eec723855309964814a1ad55f1705502e26784cd03f21e0c2194d8d80624b342aa8ec3281650d476086a51b19515e2aa8ec11c8e13a45c15435a59a15542ab8eb124c2113c36d84d1286a04b425d85551c8e10dc738919d26fa111c0828aa8a86b15549668e47089e0f64a1a83a726fa3b3aa1ad2cd0aaa391c1ec92610aae3ac436d84d102d212ec768802d00fa4d34040540b8aaa3a7ca04cb8309ca391a9f0cda10db64f82750c4e91d414ff60728f44a4c34b3493053fb9b7a1e1a993d3fb1c924c9c70d53fba7f62aac2228a86a7f7111c2258e72a64f112453d52618ab215547478e47275e4fec2aa85571d624c9c26285591d1e0eec1de8e470742113c0188437100e39c422284471d7e2aa49fe85910c0a0fc49308e9f08ee0084a00919d26fa042aa00cf4707b21034768802b1dbd498624692610746127477f53fd8aaa391c2a9869727fa3b043cb8786a7fb15542ab8eb108ea138c74f53fb8aaa155c7588e470ab23a3c1d0844f28fe11d474f84e517054c9e2aa8e470ab23a3c21b93fb264e10ca9fdc5550ab24ebc74753d7900e4ebe0678aa9088e39c2993c6430bb94c5e0fa8512a51b2a8c2248e68a3b710b42178781262d4646285850d0f024c9a6bcc1971af1463640380cf1546111c7344f698aae156474586431d6a11147344f61aaea10b2478c71f0e461642457c643100d22163cb93370cfd0ece9d783b290f315642ab8e691d1638fc22284471d6a478455148738aa6390a438ce470bbb39c42228ebe8adf1e0c21284d48a5716ec36f8590889b505478c4037881210341d580371ddd039601880e50cae15642ab852b0bba15bc438840907ae1bac24c844d10e613aa2eec5571e7a0f5c3758491110a13aa2b7c52b07ae113c018856f093a12449558f068adf00c437580e50cae165c2b7888b115e23c42ee48719ebe0f5c24888788a57039432b83d710e218542e684370a5521c6072865707ae21c401886eb0b2e113c204840d1ed23cd479f8edf273e162c7b0888b115e17741249187806a087a7b4c0e5081a10242278f691dde12841d14f69889e46727b3c4991e7d12e61d384b8911307cc26840e581ca113c946487390e6222243cc8791ebd22164428f2a9ecb12747844f138c0a164259cc40b1de521e6795887d110e15ba228c5590aaa02342ff83ea81cb3d1c1eb80e5053a3b7a072c8791dfe00a42ac829105363c6478a8f2d0cba0394044819d08a22ce40554879889e156401c8f190cba039422888791042087c12482c89def0a8c9d34009801202aa76dc02f28d90f8e1f1946101d121c62ac83ff07c61134438885890eb15642ab8e8b2916190c3cb867690df1e5c762461f8f323b122b7c557280114ae2ac91da889f16b422785a11e89113e018856f089e169c7a3840d1dbe15fc1ff8f35273e3cf404a861f10f6232c77b887d10e23c4c2ac865708a200d49eb444f8b4e15bc0188f130ab23d1c227887510de14ac22648758afe212c43d83e31e6a4e7c30f8f3c889f3b7c2d08f4700623c4c2ac8edb089e21bc42583e31e6a21d4445856f0b023d147b0c5570dd613ac246849d09223bfc1138f3c8adf00c47898f611e8a166c7a38f3f08121cb478c85590cb615bc2264f619e7e00c47b084090b4e3d1a7b0cf3f1e2615642ab86eb093213ac4448873089a197478c43e58ab215541f24f55894a49827a6c4a5044d03a62aa80e89e5715542ab868508d13c4e2d08f0f87ae3d1277bc1c503923bfc6958f2c8c3f1a142aa85570c3d3b6e0728f1890ef0254010461f892211a2295c65b1e3103a6396852a80633d2c07480310b3e50d2074c0311e964df4a5240319e96502c78780310b3e4e5c76d92a31dee187c7894031a8163c3c0188edb116e3d84074919d0c3e3bda074c87701d13c4e7b088b78aae05d424984ed28ee221643d888490ef15fc2d28f69081a10241ff8ef71eca4e7c7aa461f81d21034200840b1ed23d547b28605094252dc00783aa80634df40188f6701d215fc2d28f69081a10241ff86571dee3d947aa809523aa4c2429d8533017e2f8472645d991162142074cf4b01d23b6c1d8c031231903a6a4f85590c3e0ec4795940b1e1e05cca4f88790f823c74074825700010ec6a4f85d91db60ec47b388b710ee4ff463e43e38ab215542fd83e2916f0ec4a2b8f6690ef092443b82611e25) (ReplayFast.packedGroup 6 0x15542a98437084e15bc43983bb084a391c82d8f131d7d10a601885a9085121ce33b8031086e21cc347940a90e710dc2aa92cd084e270433b80371d3e21cca3f843303f215bc018940b2596129c78993271ce121ce01885550b5216741e68e468adf4b342138555006e3a7c0188e470ade1acca1a456fa59a109c4398555138251fc2b748738aaa3634738456f884e4b342aa8e47086e4f5a213c677259a00dc0188437084e46448ed83a10d1e11cc26283bb1c6a15bc9fe88068adf00c43238c15256a10a62ce8f0e884f19dc96680370062154c2b781f50852109c82d93fd0efe1b8c287847326ca39822b7c3ed0cee4b3401884371db215bc3bf87810d1a0e7c01885911e2616a42ce931d10f115be2a980310cee15bc21b8ed907da0e7c9668037167216442d48873264e398259cc553006219dc2b784371db23c4a2b7c68f0a1e07cc2b7905a90e719dc96680310aa611cc28781f30ade416c43985a30b3a4c9c43ccf0f1c3921ce33b84371db20fb41cf85908cef4b3401b80310aaa155c21b8eb1136e3a6c59c86771d721ad438d86bd28fe4ca41f6859110f221cc21948798aae4b344db80371d3600c433b8eb90d7a1ad42aa8eb1086e2ce438d947f2652109c43c4677a59a155c33b8eb510eb155c43a8e689ec70ceca3a4ed391e216441f685108cef10dc01886430cee1cac9668557136e4fb436088c50cfe177c5ea4b7983de52ea59cc037259a155c74d85551d6214e429d8eb918422ce41b48d8a967300c496680370aae3a6c2aa8eb10a7214ec59c864327da30847348eb9095a145434f876f03c607743b484370e7223a43f8936d03562a8c206840123c2471c7a38f350b7a3c4a59cd2cd0aae39a475a8875888a38fa01bc875086e3b4c01b8b390aaa155c27385670a6a2de2798c68d0d1e52a201bc037167321d4374848d0d8600c229ec61d1e8d00de2ab8ed30aaa3ac421b803110ea1ba42468037167239a429e8c210e9e362c09e80851e1b00c4786840d1dba454477f4b398aaa155c758871b136e12342a9875d1e62168c1f68e69167230842928f2f1ec64d846ff83631b153d8e246958496731c6c3ae85a3031a45d434793c10b2251fc0e781ef1c8610ca01bc5550aae3ac438d8031086e1d4c3a88f311cd24c9c2d492a7006e2ce47b14f31aa6a1a3c8c84197832e1c9c1ad4875a59a3b4c2ab8b7b1da64b34a4585550aae3ac401893af1842362c09c88751d7245d49e08f6490eb155c9668ed30062522c9d78c2110ea0d8410492ef24164a3475a48758e56155c9668ed30062522c6c58139275e30842aa8eb1091a21d4363868d0d1e4fb4a5486432c7639a475a861d1e1a071c79848758062155c21b85a90b46167443a8eb51e373d1c32d86571e354fb62a9905aa75f155c6c58557026e066c246869f0ede078c0ee8769010a3d9475c836903cd3d962ab89b70aaa3ac42a9871b275a4cfc3c38dc70dee0c9c77e4ed39eca15549f68e471eca3b4c9f693ae8cef168c2ce8676a75f15549d753ed9da607bca8553e1a7c23d127b2ced303de10dc8cb8ed30aa600c49f6905b086e4ff4a04842d073e3d94a3e5365873e00c421b936528f9516670e8a7d08923932a04c77f098a49829fec0cf03f2154c21b878727fa0e741dd8427006210dc47885a30b3a363433b94971c394ff626a850508594fb676981f90f0610ac26953e187b63b429b2cf130b524c9e9938f3ea63b154c99387870a023cfa0f3c527263a079a993c4091e8d4ad62d485909db3192c1dd8432879b3d141e68f329da700c42aa84371da63b643c192b50d1e13440f6919728114ad63c1958d006216aca3f4ed99da600c42a98437100e10cc82d83bb006212347b48ed90c2a155421b9365256a466c99353658c2a155421b8e471d7f39c4222919b1d7d3da62d483a29db30e7c0188ed91e8d3c4e1cf8ed98b463c4a769ced9086e201c7b2843708660eec403839f0aa63b4a7b2c48d006210dc2d485a30b3a19dc7a38f4507ae195c726856709f62d349f095409db33d9401884371db21a3c3c1958d28fd3d962d580309b1b00c42d185a91b1a3d1a76cc7832816134421292d69da723c43c388070dbe51826c6c3ff1e6922162c383bb28f9132e71d93ed1c2d00c6966803088fb0644010444f89323d92072c00f28b100c62278559006238ac072946d26fa0f2c1ec8ed281cb15640188e2b08fa039422785bd27fa0f649be8ed888fb15640188e2b089e0f14a6093648063363422780310aa610dc26583a1110a11cc23e8f691c6a51fca3e84c5077623c42c883ed100e033c3c38a7d293639342248e1ca937154c38c87971ca21a8c727547da8fe10b421983ed03f24b2c2c84f69899636344428473089e3da41d1946d87963cca7b4c4cb1b1a221423e83a1089e0eeca30888509963634239844f074610dc44283bb099613146c684730742113c9fe918d1ed2201c0f7946d0bda4cd42f8546d8aa620bc3cb88f10f0d3da63bd86432b6a565c1398706910b155c71f84cb074210dc43c8e6928da11142c285870c96221475a44cb9b1a155c21b84cb136e38fc7b483ed10f239a421284451d6a51b42c38885910a4caaa36c44f078e4e749b2c00d10be46361ec8ed09ed3155c2658e3f1b1a10dc8c6851303ea3da4403518d886e155c2658e3f0f02463296bc1f303f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee09d8ec716e104ee0af948116ee04ec5ba921b15960ce45878b2106d205bc946415f82be04ec5ba948116ee1e2440b8ae504f22dcc3cf854329ae0d841b78323161e55b41a08b330e26492447288d5256a0764379427996e24aa45878ae502be2be415e813b16ea18eca408b770f12205c90d8acb2bea0da43618341213e3c741b78b332b36076636586cd1b962db20afc13b16ea52045bb8789102e0aa413b921b159603346b594cb056a4b8c587956d16c218dc59983690ab205bcacd8b210d9a2db40aed303268104ee9538b0f269a2b943cd82a904ee083490d8acb124e249440b836924160dbc8f1839316662c8419181810e260b341a5883f107620d446f8b55155a2dcc95e8af904f2088c13d830506061d9436886d303b2057c0ae91b10ffa4ccc09d800a955b1e2c556514d8f3e535a154d15706c252045bb88170552083490d8acb06de478c5998b0f229a2dd28abd15715f252045bb82a9041a486c565854316e6478c1c58b7506722c3c361956d15ca0da415e909ea2af52045bb88170552083490d8acb161e478c1b48b752ada455c9718b32a56b17545a242a985524a9ea408b768553486c56582a906ce4a32154c2a916e64a9c40b878b23b62ccc9b7861d16a94a9e90d8acb11be20ec0c4928d9666476e1b791da902f486c565852916a90aa63cf94d70646150c1b08b2124362b2c1b78b33161e06240b782cd107e21045ba8835102e4d3457282a915f247645b842a984460c0c18281e50ee20aa293bc79b26a149862be85870d8d486e1bc91dba4262dc28eac36502dd3d8e3cd8f62a38f03643499516a3230b0411188d7818618ec46b92db01e146363c087850ef652cc8ef51758676454636e870aa1cf16142c582e12b513f6eab28c5c9ecb3d9414f833718993d96198833519313d8690d923b2af1248649080209e83102c20490089e5f18141fc45e98bc617a42c84f27aa5a07f278dc77f09a93c3e7f990e90802439a2f7c5850afe17ba786c5890b0617ba76cc58d0b0618d2760c5850afe17b275fd1a122e53ade9a08c3118b53a7e2f58797067a1c2a747c6dd06393a2e93a86789bff106ca674d3ba08a124c89741a19a763f6c0d08fea9b8f4edc7a04d8d842a02243d147fb84261fea6c5c0e31af92ce64eb89d9059a2752237c115092e1a1423748f788ba476422f4885a9ba09f2414cae9175204d462c416f86520b3438986a502de20a417d48318f3e19e20b7c831107605ba43bc2cd26b204f40d7c1af107d21d661880d92605073e0c6820b0a6e073a2eec5dd191d21ce1b992568bbb177463e48718db613322eec4e515c5159e35d86b30b2111f63268786885349d433f43cd8b7a0f020cac3cd0b5215a42b381eb0f32065434784a70d7d109e2568f68806310dc2b68030879b1e4c29a8566832b143c3bb8566820b065423e4037805621da018c559006e38ac2148427006e156471583cd0aae3a2c2aa8e8f006210dc23984ad15264df48ce8105258e4cec5f1456f86f24bba29ec58b0d8d10a601b918d1e1e533ca3644279ed200c2212d3250e710f36018859d0b5215f401b85591c560f34a6093e0806f00c421b80370b46167433d8037085200c42ce85a30b5215bc78d8e4c806f00dc3bc85dd2b1a10dc2b7853d084a1dec44284270b220fb440380cf0cef525ca2c4427886e00dc3bc85dd2b1a14f444284250ef61ddc018867708e6518421346778f2e1e4435f45dd8aae15bc01b88751d6a1e4401b856f0aae177421288751d6a1e5c36080308bbb15bc29e80310aae16a42d18e69264e1774258853b1b163c34610813516f517762b78557006e00c42d185a91cd24c9c3a58eb91d363d1c30e8eb50f2e49da2b7c7a1006d154e106838a8a7b155429e8e470a7a00dc2aa879f0bb914f601885ab0062109401b87930a7a1ba4360453d806e1e8401b85551d821e5c4384425806e1e842128555086e00dc3bd80310d1e155c7588e470b1639c42238aa9019e201c8ea8779086e5694268442580621a3c01b87770ef2155c21293610a1e52a40f581f30a7a154c2b784d11d3630842928f5f09263c244408f3e8adf154c01b877700621a3c212850f03e61de42ab84d11cd1154e01b84370eee00c434784250a1e07ac2b4453d886e15a401886b50d221de42ab8d151d7239a46108d8b1bfe14a41b48f271e5e0b346e383890639109621b80370eee1dec018868f084e0fbc2c7858b0a2a1d2c2128533096212b429d86b30a7a34548bd888f00621d2c2a98f0d280221e22a9c0310f3e565229ec76f03c607742ab8eb91cd230846c58eb706d2492447487f103561034796829b1e8d109e2169261100d109601b87a100623da43a5858f0b16161c3bd87770aa61b0c3cb88f7233e3c3c7268e510a7a387201bc031086e00dc9668677084e1a3c34584250ade4b5c268456f8062155474f86b328ad109601884270d1e19dc2a9843720b61094a054427806221cc2d184290ade109c96680371c6a3874258853b1e1a21e65fd8d67026a2d2a439c4370cee15bc43c855310e521e61d0839f073a3d82439d47f110a51f4478859107da201ca0487868adf109c33b92cd006e00c42aa8553086e270474f84a3095a502c1dd8e471e1e10a4a3f85910ade1dfc36d8e1123363c4c9eb456f89a207e4403860d0f0d109e33b92cd0062) (ReplayFast.packedGroup 6 0x2243d58675210e157c40888530f5e0ee40868d53098213ec3b247ab811210349db90cf080e4334350841d082a11b486580450b6e0e541098227205600a486a8f23081e434c843855f054a204440688530f5e20041dc810d1aa6504c26084fb0492092c24585f521861c0434947658d26122a38fd4b110a11a8620693b7219e11b486586a108be101c866919520e6022402283950426089c815802921aa3c8c20790d30146421ca73855f054a09c4408880d0bea1ebc4008d53282613ec12581a51ba6480c86146a1a76e101c866919520e6022402283950426089c815802921aa10348678f23081e434c33690870abe0a94408880d0f5e20046a9941309f6092412583f31ba6430c90192b688db084c9db8227205600a486a840d219e3c8c20790d3080e43349d193eb083616f41e0940720e62244260803f002a015404483f52bb613cc27d85031aa643440fe83990aca1ebc3d586a110221eb48cf855f14e211aa113d3b721aa10348678407219a1c7c113881708da432c20d9407002a0fd22bcc099083e0fd2236d3b7044e417c20793b721a610348678f23080e43342368563102e069440490d109864cf483988a307e616142bf87651f460f4c2bc91b4914701142db93b7082a0ee42bcc57910a920ae2af9086902f4edc20790d308da14dc0424227a76e417c236840d219e3c8c20790d3080e433430a822709e613ec28090d10a8e205c8cf920321b2430c34284911056465422d845d20e64af49b8908704960a9461f482b882a106c86585b7008a130ca0183b8902f11b441746a1881a4edc8678407219a465422d845d20e6194c06e9087054a157c406881b058e092497d45478cda107422d4227842611b420693b7219e103c8698407219a4cf42a390730bfa1a8440b86750e96116c86c84150836166486585b7008a20ac86882271143161c2c085ec9057432c1ca86851055205e35093b7080e433499e90730bfa103c869846d0a92071c2a3840d219e06941098f23101243441cc88170f0e1d0c6e990d9082a106c2cc8685219616dc022882b9146130c42683b8902f11b430a877f0eb2167497446a1881e4edc869846d0a92071c2a386150f1e1a843bf86f50eb11a869db8407219a103c8698f2308da103486781a50a8e1e3c40490d107324cf483985fd011215240cd8213073e1e1c30687431ba60fe486c841b002a166434290cb0d4237042db84651142037474987c31f46009405548098d26089a38fd3b721aa11b438f47fd8a02374a38fc2650b7e10349db90cf1e46103c8698407219a168493c85f10cea19b438f860d0c224cfc3efc245249e013c15a471f8cda19d42df839f1fae164435087870e3e2244229854688db10349db90cf081e434c20390cd091a12c425290d921a21664342846d1f4637fc86584c3210e1f7c3fe905e8fbf16dc1cc8407276e43343ef8415232a23e483947fd805a012c13580808fbf101c9db90cd0b6e01141dc885510a2204c3d6855f08d241cc279933c8ecb4edc20390cd081a433c7919195112241cc84382710be617c433a866d0f0e4cfc90186db2506430c82f82b304960a94620446da76e103c86984a521a212c486c8685091a10348678407219a11b486593a3083616f4839940726060f0400a905f09820fd42798469110615e684388130abd11b620793b721a612942d090d10986010c1e991fd049209bc13290872186417c07181792bbe46d21dbd3eb0836217c006800f27620f12052c5a910bd002e0ba8115073200a402183d3098611b42bc8573076e21543ef87c100160504052806c88db05d408a80290086130c236876511051fd61cc80430986002c441846c8767010c1e984c3076611aa3b2c7df0f820504054806c8e771a3c39cc4fb09111b4e0ac87f51a2506ae0c0836703551b4629095128d9b20ac8d546a18f1e19b49fd453d8afe14f230bd2230d8115be25980848abf0a94a5c434b854a5132154c37b072104ee09d837b05510d1e2af92f4860b161c2c085f2844b0dec977413b971204ec5c891d9044904ee09d89eb17220c148ec8b8c860b1e2c1608aeb24260dbc1bc958906c22cf414f8ad516520b349ac883b2b6d04ee90991d9171a0d8418280cd056a09dc5c88b5d06de0de459e8ad5027606248b68aac860b18dc327864516d62e345c482a906c2084414f836f06f60de459e8b9115aa2d74389878b087604ec30e873b11be239c41d88c326b2197c1668b29262a2bac2e98b4e8607160431a42a9a4262e2212fc181068d08965c6861d16b9076e104856e83b312fca5b84ba82772e442948ad481e700b4a1f40ed81da076c079413386764a3a053cb7103b22dd410880a7266a2b92053c13b014e2dcc0ec8b750422092404189e123b22be415d8b4500ce156c3cd92ef2552478c1b78b0f16422ccc11182cd1f023e245939312814f07645ba879b24362b2c09d89e10406249c5b88211259a476c599933515ca0b0490992a923c60d841bd8323161e2c845bb82cd0f161c4c9ac883f108620ec40488350fe2237c8ad8b6d0db615ac28a90c902664dbc8d88739014a029c30b869f0d421c0c11285cd04bd09ee909882e84f31e7c1c641d98dd220bc909921b15960dec1b78b77166655b40c0871306c21e2490d8acb027627841018817084a02a45aa416f8e3a48520afc37b27f1)) (q (ReplayFast.packedGroup 6 0x272c4d2899d0ba2110c85a49cb9346187485b49c38b1e160c1cd83a10d8212d21bec20906fa49520c2c9cb131226ac4e189cd126a25e431c878d070206142ac80c50e2a08148fc4b75a7a60e6c1bc935124264f04907879b27d626d489b93c513411b4e00e8013017e1b4a4d3c7770721268e21e89a88da71b4c4b1c5830026087a49ec1ef255d1b4e369893d12c6268c14a858f003e160c1cd801307423b648ec92af237e052c0f7933529761b0413384bd136a3f5480a89c893474fb41cd839f0162268c4b6c64511ee23124b1c39b073e484c4b180b11341258e76c92ef04f207bc1308154927b057c3ca837b0552484c0f7893d0c62271249ec39b073e02c4130815513451b4eac493ed07360e7c49e92e30da602c44d3815f0f2a587413082a90f022dd2369c6530da63b624a3c967059a251c00f8013126a052c0ac8135064e568c80d46d38ca6057c3ca837b067e0aa490981ff03d6118499c8943130a007c00c801d00260e040c08963133a25b4490895d134a156406282cd0da5258e1cd839f08921fcc05483632022257c1f08962a7fb1e541b9959f24ad24f63c5872b0ca656249f6839b073e4b8c76c80b112fa267449e896d070206043898559018a18e410189a1003e006400e80132b2624848fc89a4a02b4b8cac489430a4227044c2897512ca4ce48ea81eb266a271a7ead0151faa038c85e53fb827a1aa4ab553ed8c9e0e741cf80d908694fae2c785830d8d4f8e36d958ca7c309c495253d78c8610b29e9c18d26714f16291851713854f0690989b0a2a703648a953afa87246f4092814ea6cb0cec1c6533b86761b7418e81ed23c54ca62be85870bbe3a2a242c69709094c9e8b98296a64b0a5ca4c82b6a63b0a7c98ccd6709d22c4a23dc47b0aa1472e1b391caa62b08348f14a2d857a28b2989c693091149ee33e867f0b7a49ea97ac79d25654a0e9418cb2a5d3322415f8c3aa5af064ca7d4b9797322eb48ea8b96a58f033c22b8106a56b171436d939ca563538c1fb52a78a0a12f2946c04d25614a0e50f82bf1885180630086030f0d2b6656c82bf13a1488e5ba8390a43715f49e951db8d1e1b1a8d8cc510582291a8c7d2430b22181c15a4ad398362b4c09e8b148fe71fcc87c51758e821d1c25f50d1852e576c868515b8afe4f128abc853220704a48d050d383de1dec15a50d1a32a0aca866c4771147059445150c98e161e3c36350c38d621adc2c8504f86f2490232dc65b0cba413a32dd1250cb644e2839c79b22e9417e3bc84d09f130c9c6704f23a2e60ada78ed033093a440a75fd57115c53a4e23b84ba988b311415f8a229bff1b6c37383409b83411c24c90409b170a942fe9491000a09f26a9d46320f1310613693788aeb15d41684c298f2e10a25c4d3190aa10eb61d6854c96ef12c4a6446118b1618425bac1ef056d2db606780c907ed2dae3478f12967b19140484b338ef21e0c33f4b21868a4f8c13f4b0f8e9e5652572c6431d392b2e3cc86db0e152a6606682b6924f00bc03e4925819e190c22b880691471b6c26848538dce5522308c285248913061b282cd268a4d248ad446d9d7e4a1a005d3b7080e4334260809f20e6002c4298fa308da417c02086108e77128c39d4853a76e101c86684c1013e41cc00594e32352092406e90870cb2098c82f882b8abe0a94350c80d10360b1a308c6a1210d13069db908708da417c20390cd081e434c2a3800b081a433c3d590730c224654a3d841f09811eae12786590abe203440d82c48d43093c2af82a5101a2004a48446d8016101c9db90cd081a433c3b290cb210e089c7d1831784c600bca244227804a362a005d3b7080e433420690cf08da417c20790d321aa089c35085bf04ca002c00a809f04860ad43368afa80174edc86a822708da417c20390cd081a433c20790d30d42028c18b804b236e002a2a3c60d0a020fe218bd3b721aa089c236905f080e433420690cf0eca099420790d30d4216fc79180a30486091440484fb0a02140c18b93210f5618940fe85650a8e168490192788f570e7c79187ab020207f401791788f57040ca6c85651d1e4caa3b2c41b2605002e9db846d20be435413287ab276e11b482f80572196101c866840f21a6103486790d5044e1a842df902b073e3c8c120880909f61404281876521a210741f6800b08ca19d43c392fb102f17947eb4809a67a35ac1fa47aba76e11b482f805700a6012c20390cd081e434c20690cf21aa089c35085bf073e57f418b83f507f215fc30692b718523a3a18bd3b7080e433420790d3081a433c86a822708da417c35085bf20563c8c27d85010a0643443b2841d0836432c00584650cea4cfc97d400b8b7e3c8c2b185650f0e07f42498317001618841358fa28ecb140c28085bf232a576c22f845d056a19d42b291550f0e0c5c0fe46a1a05607e4027841f0af2501c27d90cb21a21a8422e85330a6e133c2618493182e02a454c46a1809e16fc0668265048511b69db8227205600a420690cf081e434c20390cd042611b404c841f0af20fdc8ca84fb0b0a41cc6a990d12bae02241cc90cb008a1ebc408882a88db4edc11086a108da41cc20390cd081e434c308933d0a0251ec260d18f27760a341ad446d881a4edc8678407219a1a8420e841508da432c02285b7072a084c113902b00524354791840f21a6) (q (ReplayFast.packedGroup 6 0xd344e184d8803b00649ad8910803300640b0891102ad00664128d970032007400980bf039206fc977482582c2245c0ab44d9904a266426c898e904b13746fc4161904a066c4948160904b0064412958d0ef20074009920b017d209614c801882c325144ca4157936e20940ab89530032145400e80130ada1e844cf80bf086e365ca40920b13723b644de836106de26443c5861d0c76260c0b0936f2422197a412c9b700320724909439f8d12209200cc019120e268400c8907073e26dc47d829b1212250caf3890e92130064483839f136e23ec484829b0336244c279854c92130064483839f136e007c1cd83a10a8a268447d874f246212ea1cfc019120e0e741d0958d099e1de40f6839f055227221cfc72b0032241c1ce958d0f060e7c1d084cf03f210d44d4877f03e6144c4e093e3138e4c84246858f003e160c4d0854d07c2066c486896505be1b0435290da920f14fc2a0858f003e160c009821f029649b4ac9921e8033246c00c858f0b0616342c4890727c624e44d64907920e242c48489ba9217139c485491b9362246c4db93e3138e139c4974919abce271a48ac3d7222124161d78cd291f70e6c1ce83a111f62414203900309863ff2482c39b073a0e7c1d0891891f70e6c1ce83a1225e130c889416187360e74a924019873a0e7c48b81611b2e240c2a085330032241426f8915125a248c47d83af07c202a48064905922e240c00c8533091a365c0b089931276263448283e10152251a48bc91f12661e64481848d0a8214fc2998ed90032245c26f89931336265c49d861d123a0f844c693ed2a5225442fb8904922f24c448a8935125a187448e83e112464fb4a9489170bee23ea00cc01f00320074009898b09be24824a3c39d073e0e8480684c32025247e27084dd123d24ce49984df133124361ce83a1099e07ccac6877f121a4f8c165858f0b060e6c4a189b10a8a1b044b284bb059a071c1ad8984928b4f8c49784e9138d24a69f189091276251427489150a8224a24a2c9b30a82251249dc98f0a8224ea484d3e3121124fe3cd8390927324ac2728990921f271c0ab89551ec6210c104933525de25d4497890f129a27141028449126f018c8c84903920624a426b891e923b0e741cf83a11239240e26d8902923b4514261913e923726c426d892e92334464261910c92270e6c1ce839f074227046bc8539130a27241b390fb098643d2488c92f09be2652486c39d07424f8c990891b12ee13a44b54909921224cc485c4e3123d24269f184e709ca2662483c9b3125213a44c7490389be263a480c6dd0e0d07de0fb8786904b045c168c34505a2209491248fd83160d5a238c5570aaa11c2421c79b24151f963cd838c8e1f099412246d389761d4c25b43818dba3a7a17cc77f0eee1c1a116c5b7045906163bf875882c30e741cf864308a610b20abc15702c2061400f801302960be49098965128608341c8858f0b061e6c360921325c60e044e489c72a0a24ba1c0c36906c6262217cc013041a00642c482f9266a478c12294cb052602048dc42f98026007c0a5858f25c60b841cd82f9053e25144c38933026a210c4bb82cd20550be61b08013003e052c17c83810da624fc27389148da726d42c785830d824b8c369898109ce2472369c58f003e4b8c17088430da6269449a46d38302080409a902f059a25c44bc87130f124fea1c0c58f0b061b04009801f029649b217cc58f0b061b04009801f02964b8c49b896712b624643898789030249b41008967136a079c4b04185a902055a0b0c1570b06004c3f28589019a3774b03904f0ef6496c15b41578da6055c0b0838105f206147078964830b0bfc38793ed073e0e8470792e3241e4d443bb879b27ee06144e391d513091ece8278715a6a21e6c1a042f992c6163c00f85830736004c1d08715067e251448a814b09ce250c49f853f05f11c569548942870347640ed894282c3055c0b042e3862609120d4c209266905862c1816100261f920b0c9391c1e25d20abc6d30e1e14549f6839d0742080c38a92e302c20b8c47e884312de255c4b48559018a0d9409a838103021c4c0d487e90fe21ecc474815702b649244b989770db6135247ec583002625e43f2d589043d0b8e0b092e30e1e4fb400f858f05fe0b8c0cd87e5135626242ac89468fcb05641018515120225fc4ad8559018a0da409a83271206060c3f281ad015225f23f2c7ed0fca05ec03288fc920705641c192d5184d24060ac8383040614540c083672c86257c2ac80c50f661fa49b6895c82c31c3c9f68161018a248a0b0c70f02c2246c421d58912c505869f6884325c605840c0891c908715644914161a5c60e0c1018935123a05840f4884326b20b3448c41618b1e160c2c68589073a0e840ab8161099e24aa47ec39f074225ec6bc89928e2b1e542c1801306f6057c1c881ef0e2a18c40aa929304d2087a38ac19b003a004c05f86d3206e1c3c9f6839b08c226844d180a920011c3e487921306c2476448887a127da24249a892e306f623f4481890112260604387878b0e2a242c9fd820111f51c562998907199e2432387c39f07421c3c3898715122624343ca837b2b3e144a369c6d31e2e243a369c6d3241e26724d2d1d5123526764ce8209266a270c5ba499d83b64fb41bc935124261e6c4a68f0d1db211844e489c50582) (ReplayFast.packedGroup 6 0x3c360f8905a9d1b07c47464f0583e2455203fc1f100fd3bd60f8933e9dd707c4a5a4ee983e252ca615c1f118551a560f88694824707c4091498b83e2262a773c1f123fd0abe0f882ae8e3307c438c4ee183e2496276cc1f124bd1d860f887609dab07c4901497f83e225fa769c1f1233d3a7e0f891a49d2307c48e4468183e21a02456c1f111591e1e0f8878683fb07c40fe4e8b83021c4c2124e5b83e21a4ca6a4b1195ce2c4464f4e4393361c1a71dc1f103621a026e3c1f1149e0f123bec02b2891012e025826b25a115762c385810be1156e2c386c483e350dc0f88dc70efa156c2ae935106f61532718c4ad26f509a6134940e9c131c3c703c00d043d37e600690569b7b00e425893049b4f168413291fc8e1f16fc3874785805a052a2b0c5bf0be1130e18583408813130c8da41fb8b9e174c5d541f18efa07c41c8935106f607ec2ad855d1cf639c42908c0a83f7369c0fd855b0ac21e141fe94510812369c3c281fb0ab6158422d840507fa381a204cda703f6156c2b0845b0811369e2ae8561283a369c1f947859e6e07ec2ad856108b610247a8945f08163b9a0fdc7850efa36f433c8dbd0f0a1df433f8e090ac215746fc83f30ab607ec79b4dbd9c1215842ae8df907e636f49518f369b7b36f4773867108163d42704c5610aba37e41f983fd080a100c7188e090ce236f49518f489c131e143be8e090cf938c620283fd0f0a1df433c945d0ab61584a2f81fb1dd5382679d8e07a8be3baa6fccdf90b0a162c4c941fb83f611726fcc77d1b4e36f46fc8f4908063cda204ce070812100c7a84e079ea60ff47ae4df98afe162c95189a29b7b36f477a84051ea536f620784031dcd369e2bf855d0ac247bc1fa91a71e92103c7704d9b8db21b5c3c1899326e10e961d283a3001a46ba6c7c64f0ac2471a6bcc501254d30a62728b5880f7003c03d4b2198624d024e2c5a113891abe34385990e5e17f435788cb1016208c59046df8dbe05942674bd58b3a1bfca384b75881e42b2567c6db0e0d2a4e23984ce94cb16743634a4f80aa396a4e6c98b039906be0d793449397035c010492b8e2624aa4e4c0bd016e25da4e3c7530d1e547c92b49c584de47f24e1c59d09561a3c37f86c48dbf13349a086df05bd1a8635094b89383149c73d49bd8f16187470349bb8f061dec38249b984c2521410f44a98a6615ac0f68be286ff0dfc0e9403b8076047c2548150845b536c11649b78b7e167437d919f20b626d6307859093671a442d5943905ba0044117821e80e3009c03849b18b82390a009c013185126b6009918e9357004c86149a980263f424d3c0132651205e00988168c23004c30840f3802603ca2f4c0130bd1159e0098566806f004c01b49a580263b4a478c01311e114ae009852a9347004c745410580260412214c013085126860098e08830f004c0c3499f8026369a4cec0131b79266e0098fd69333004c6cd499780264eb24cac013266d264e0098bd485a7004c16942d780260b5a4c8c01328fd263e009935e8467004c119498d8026490a4c5c013261926260098a4e930f004c9454985802649d24c1c01324891d8600987609303004c90c497f802648120eac01303a925f600991ec92f7004c8bc4979802645da4bbc01322f51b2600986c88043004c0104591802616424bac5371e2d25cea11829e92e31a5c27e848a92df004c8cf860f0acd25ae177800a92d3101c83449678f0219fa41bc581106d243624c890c92cb0ddc973496395264ea24b0c2bb1fed24ce36b893292bf1e6c9b2495d8f3e46ca4adc26325a5255e36b8e90806300c4782495580623ce24a9c0311da925460188f58929b00c4792494780623ba24a2c0311eb5250e0188f4e928300c47ab493b80264a1249cc38323f11dd61b38774860f0d8c18348378b0e573221fc43f106d24d637091f09267161cac846d587061b52498c49d159d24be6b59502871f07b4190431986360c643bc81ed071d24b619f87e4925706049fd49298412363a491c2b10ef607bc1c949218402555c00f491f86ae07ac4d383588e7f082c2a081cc8e7b1cfc3b1873c923b04dc09c8bcc92370cfc04149198cd619cc82d49178db2172a489ce331bb638ec71884c11b491c9600987210e4a4cda3fdc5b70ff5244648883d307b24502488cfcd07963f22487c90f1f6e0f2c7dd490f87a60f64887490d892244aa485c499091e44c20d0c1a11fdd24263218d9e920f144c286871b0aa110ee224843b13bd240e2cd863491f70cfc0af48a98f2e4a4a412c7810eb51dce36e831e8b1f1c741bb926a8b1b44f489084072015162619192a8803b156400e4583a91a440226cc1f9086912063218678874321ec4658a64873b1e54a6b439b840e02ec59842a986620cdc14f401f86ce49f200ec63d11510066191837c80270e741d0801d099e07b400c958d0ef215ac9f1801f0736004c49789c709ce26c425b82a91392483c0a542a980320e841cd801d073a133c0f6958d0ef215ac49793e3138e139c4d884b50b1e160ca1e41618f2a0aa20a6d041092644aa00ec0190b1e160c2c68589003a24ac4db814d069a4d6c4e189bb09ce26b20a6c019003e0e6c00983a1090200744a0858d0b12160c2c7892b0032007c1cd8013074226b40a681372082055e247903e803b006400e87731205007600c801d1232)))) (q (q (ReplayFast.packedGroup 6 0x53fe19f8484a9f709b4242d4810909523e6998cdf1a62332c8ea8ceca8af1e2435286f2a4af495c7284fef98ae32dc1b48ba6890b515c242469d91e21a7259fd36329d512161a0948f0bca1bfc3cb94ef134e3fbc6cb81db29f6531ca6c8b3f1daa23c4448854d041a371c91491c1276e01cc24280b111e63982a7dd2b9291f0d043cb94ef134e365c9b186790e0618fca47920b06f2159c2a88c41236e2db40588e1d185330a473054f789be3a6aa77c29b0a850d6e35e898485b30a2416c835aa9db25dc26846c98f3e0834a76932a89ab01e4364897702461352a76c10b08ae040c10c821b131e33444d1526b933a1bfc9354be58f22269c33c863f28792f665f28c0123aa2f62a1fd43f097d3ce60918f38a9d751b410f52739a8a49ca4cfc99f0f0d53a6117927e93771e449b189a713761c644d554dda60616f462d83c0962f501ca678b16a9b7040407c81fc868f0d1c3c354d5933a3b52a61c797134d04ae23f812a8ebb1e443ae54bd8d1e04aaa5ac99b26da1d043c354b3813a0fd2a58cf5b048552b61a98f24a94b1e043ae537b8efe4dea7fcc40d1ff13ebe7da83d11f5d527e3488984a9373b84120549190a630c4990548f8ace3da2590cb2110a548de891923720095236082850c9fff25ec01081fd024a0c82009c7971666004c2d187049f230f747c843fd88160ff47ff4b81995a147c5d346bf9e1a1afa48ac529174d0f2e5c083cb122951fe63e947f19e94fae79b92cb0b212df637185ca890705949f5414f8906053a492c64516f9015662d831f1332015404a89250791522e456812309750d462c08350a90b538caf7547f8446368aa3ec3f7178d1fd624887f48ff70e543fd546d8b561c0a437c7970e0621bc3bf8e8c82bb05744295461a65658149818852a8bb317457683351979515e14c8542a8a338843528e22a87f25c425d45ad8b5a46720b6c6db02d950f64d594d2a86f2d7c59791d5163950d64c794bca84709ac5f04e4b9bca340472584f91c59507698195eca81f05dc0bc8f74a81708145025409a8120ba417a902ca813414417390dea8071a544ca5401ab1e07e440353fb8dca0c72312c1f90c4a0ada9fbc9ef00ca2e6a9f6ca2300ca322a9b2c6e50641430e10494ba9f13430c9b283351f114d969b28b00a7d711dc26741df83be15328efcee923bd348e57e8d231a614f8e1068b1ea7a755bc55e813d15dd4f162ce87451c214f062ce8f0d0d814ef625d88f3014d40fe347903ea75b1e0c3bd8706a753440c8d5538d8b7a4b2a748c7870e433a44390537b8c2614aa9b7cfa707b243a29afc77f26bd4db64cd8702a6cb0ca4578535f8c261b929add53d170d4cfe62d932aa67325dc0fe53378b561c22994c7910cf14c5e36c8246a627168c48c86c6a61b3c3433151db802a476a976c1352a61495e6f08dab24ae359a4b3c77712cd4b9e786921e9a831e6c6a052d99eb608fa047d2ad011e066296acee11e094b4e8dd912ea55b03fc07b81fca54f013c12249a1802a2682945cae3173a04d46265285875a008293ec787056e1b942e38244a4eb19143cb899b0f0d49b67708244a4bf0c4c3c346dfa3761b7a92dc6030e431c842c85259896a48f24d0c00d13410d1e1a386e30b21495e8ea8e4ea4ab2d4459691d516354916960877b29ad490e0ba9242a3eb26c48fa524381c6000291cc123090d48d624e849b226d48664d883c4a40b410c7bc83d520711b9637286e10b21480e32686490ace534a8ffc60d0f0d47e65e58d6d1ad254ac6b051f18dee1bf43c351eda00e3dc61ee83d11ee1476e00d816c9837306c56980a6a393575c15b51c7933e1d728dad0ff07a243d27e5d50f1f9546be1c5838d03de4bb28d3d4c7298946968ca8bc6937726ec9b849078afa0912171c5c705c50c5634a83150c0216422a4c9070a91467e3c78758a31f25ec0fe49a1802e26823bec26b0ef912f625e882ea2fb06fc0db81fca2f7047480a42d985b216428bcc795244545de3a48f0ca2ab3c342c851458022405289fc20d020d44c6a72867ea257505c38485a31335448608e8020a2331cb4399909e884b060c3888424948f16a425391da93ff27fc52389d5027a273a523c137027227ca4ffc9e1148e04d44ff50fba46a4ef282dd43905ba058c82d50db91e21422861c29f2b7e2bba287c1050a1d142e478850aa16f1de43c1867ca16b06640fe505b8ee60c7c2dd85eca0af25dc26745d98bb213aa81fc6db2b1d40be2b38e42a02b1a5416f45098c1a0fea0fbc50903ed404e3928786a0231e7c7744193832640360c78020a017166c9cc5003894e3da27fbcfed214a10048514fef88ae466a7ebc3ed0e464c5c21a49ad8b4a26b27eac59b1afd0d3e1a791bc9fa314cc5f187790ad53f263c992d89ec7131427e84ff0f0e07c46114f5d88364a1a7adc053009e07f27acc1290d364fba7abc59722f90b3e17782ce9ea712c49c64f5189a205940a84f4f8e3a0dcc3ad409b813607f26a0c6dd1a813d261fb83f50c1a143a4c0c9811205061e0fe81870d01293e19f8278936b4cec77a8695136907c60f88a4e936f07c44db49b183e226c24e6c1f1139924660f8891892df07c44b74f3b83e24ab2300c1f10c013ce60f893129e4f07c4793447d83e211f279bc1f124713c960f8948e9c2307c4708408f83e2023a349c1f10d25) (ReplayFast.packedGroup 6 0x42d25bacfed16ea42a20ecc1d90976162c1f6848aa147462c85151af851a46ba9b2c9ff0582306a56ccad915d127363c28209139a490299fc6910d8d4cde5a28d63026a2fd2993c02f24024cdc95f52ed8d8e47fead78f0c8c1318248ff44b78a0a12da4e6c1b313994966aed92588a131424a4e8ef4a1f717f487d52c7989a331415e8d76a36346c46c252c5a002101488b453d8a7a5652157c47d06220aba936cef524d9404e041802f17be404a666cccd18b2283c15f8c34999b4b1415d82c119994b1652682bd144d37063cd86dd1b81458e307860b23e13a3e19880a68dfb1bf474747678ece4faa830d1631fe53f967f2800b20c14af68858902a533106c9d894c0a50b1e3c3ad527f83de10d293ed15d234949ee8689102a317462c856495792ae26a2288c1050a220284942525991221e1a91ad5db07ee0fd439191f0a3c34c9c8ae4487890e23ca8c5c4071fd944fe89f90aaa2ff31f464c84e915c544fe129905ca21716142bf85f09923324426f8ae289b72e1c26d8eb49fff3ffc9dd5103a67a065c9dd506989a613340b2873aa027263c89f4b899712263a7ffc197287511e623c850a9fcf50fc76a4c458f1e52d20fdc1fb185e17545d44ab5956a3112377c6ef21221bac8494c37857e30da55bcab7057a0b0451e4ab7956e0aec69b4ab5956a0af41608a3a956b34d415d8ab4988b311465c4fd7932210ca685c2bb0582342a7d9cc7d1c42174470f4f8d8dca2662181c58b06053d3e25f84bb0a66122a79bc8cf23164e6a747c6f70c02159a6e5c3f70afe4afa6e0c33b2be1072e0f681ca9b2f1e5c80946af85da1aba495c365125521de354887685ab10dc16a49818c0626024e3c4a3138d26f628e89bc8c2315fc30849698a5225a241bc58b106d12f601c84bc984f191c7eb4be18f2a3d3a599c4fb094215fc1fc801b0b0212221c2c5c70f0d079e10081e6803b0e1400e487786ce21da591c04b29cd2b4e2468ad293770e5c59148bb858222ea4b4c36725311ffe12a87fe880341ac83484011fcd172e3178993130a172a16cd4fb1831063e0c782d8924b48d46e04697897612fc29d848a8b3f012c0414543805601ec05f44858d2252f2025cd970095115e6af8e231c422fc45a08e1b07fb08049764351a9c23ffa02cc181184d012e025931509090156968800d2401012e2a1804b00b201542428293257a2c84995416392f60c72025c485009601640b1810a80970164242816300aa012c02c84852b4a2ccc190892525c10b561fe92368097012c0858457090a0164a30404b8096115ca6796050909012e02582d50cde4d42025c2d50c5e18a4ad28059090a0d44025936486a30b5433780550cd249ec31786290c6256949cb84851f1a49fc066823b24fa1644346869711e23cdc2a6925885ab015424295a500b242dc190892511890166242805929de0d4402a87970dba167c16a946d1345167e36e859f002253aa2cfc6dd28721c0a1a8c59f090a016436e879700aa19b480983508b3f53bc02a867b24024ae496244bda88a160410f430d92d2101c127917e80b3016432194ef08ae231216bcfed214a1034856405985ae121402c94dc85af121418680b5017225ec02c94ef26c626ea02cc059090a0c3405a80b912f6015416b8be125590b5e3cf920b06de46f402c948117aa083418680bb0172514c6e58485016a53bc6df8109118a4044065898f0c7e576c16b83ad0b3e12f26e5c485016a02e44bd805501f603d40fe8be1860a54642a14059861a53bc5f0848506160c3c05a80b90cf603dc07f8fff00b2374493f80550f3e482c746836f1b951c9e00a8242861b12141868727267d0c36a7780550f3e482c1b78e8f061a19b41a8cf2500224802186d4ef090a0c2c02a879f041a482c747830d0cf219041a894c71b8e58121a8c0f906a24afa747c10b257219ea59dc7970cd2500a4ddc727063d24d67d9909b04b6442a1c0c5510a9a13fc25d4055890a0ce402a416388ae518202ac48500aa18a43178163017202d449a89930dca08dc4cc4163890a01541c0826302c51c9e981960482c718bc31483810dca01e418f831b13320a440f981ed03f2058cad280a1258e19cc335941b0f0e1c9c79247058dca0c7a1c0c62f0c52042ca6c8b3b0dca19cc9fd831f062b08dc18a4055890a0e0405c80b500aa03f4a1190b7133101561c084850e0a17ac02a4705817202d44bd867b04ea4d8c9568235063a04944c44055890a0e0405c80b512f61784a85845723c242dc02a9493063a4b248818988870312141c08705090a53a4995895b18b51c1624294d9283a17ac74789bb26e218fc382541d8216115ca6c950f04ea4d8ca0e550f8216115ca85c48529bb5374b0246d386ee46f436950e587a64392205d0eb08163fcaa82c69309a150dea1b8b5c937717ac31889baa29b17ac6cd9416890b12148a642d985b20d724d3c7970e0d1fee34387fa8e0b4d8c3cb89a70e0a159c3488ffaa28b451410f53e58f2e1c12871c62922553e96871908d04b63e92586cb0d14053e0e02085b327c92c367c18b0ca90b02040269484aa074d8c38554ff9abe368e7108dd91c4647546d14bd997b22f2aa7dc5250a523aa2668cc65196e315c65a91d518e92f665ec8bfe8d930b6c66882dc890b1b2413784848d93150c14c84851b2e53eca7f829b0d91)) (q (ReplayFast.packedGroup 6 0x1af42c84999817a02dc4cc452ba1da0f747d3434fa1de43ac2078ff284a323748c5424b99162b842708c82835f4aa40d7423ba71a16442959504835f0d3ca618a65035e0d3c3cb8c650cda092c910823a84970be43838ef50db6188458d8b251a8508ee1a781af04962c6c62b8c5b0c4208ec573424b835e094412582571f0909467c7825120b931961a785e529861e5c85b867d23361c1c31f8c65205e57fc52c9221121d06be1a794c3035e2996831866d14ca40fa831c5e529861e5c15390b70cfa493cad4949f0e0d40fe3cb82f90e0e3bd440b923304812996336804b0f2e1bd44db8f0d1b2e1f7c4ca8a651ad611720d7d221035d3196a6187970cfa466c81f8984835f0d3c3cb906316361b6c383869f18b6315c2f294c3246e19b46cb81af18c943968728fa6835f09e4827878706c223c45738cad174e31d409a81aea46f4dbc6435063a442418a1a7d237069e09e291bd2812442418c5015235806a4802919c2850fbd418e8478fa7049a418a52cca591c6937d66fa83cc8333005c0cc518b8a6648726c0c5a91b023c5a8a8cb5b088727742218b52a29f503c919513f8c1e1ca2873cca319022b842738c8a9947328c27284e315d5328e65180a6a11732346678c84a02f3b84a585013809617d218fd303063d328e2748ca2a00b0f747db4fe58ea615427a7c04b08b925be4b7897e9e8310cc76cc0d725a12f4e549854c96f33ba42c8431f98b60f04a5185c5063d0cde3278b78865f0cbc570432b86560cdc6d74b7981b20ae2197cc5f065e322a23dc4bb097e131423d47df8b7e1f7a0aacb7902a92c6e6438ae709be329a196cb1b065a2d3a372c015002e2f4c0f84199802a06647ad431b8dca0c6a762d5a9249d3ace0cc81f09d2322b48a74a65a5a2005c873497f8df61bd44bf8f0d14c92aa62908aa89b0312b41d146219b023acc19283311635171e8d09173099a133c2e3862084771bd437d859d09ca137c1938c9f194e319435990cd1d6e46ac62d823b131a50e474885f096533adc11f8c31048205a4965434fa656280c98e840b05520c941998b292c0a46ac8d08c5b26060d3c6b54eb395c20c9c62f4d439626137c1958d42964b0cc41928b249b0334f4584832b1895327609282e097bf1e6ca3a49cd85be46ec451440ba656280c98e8eb705520ccc8c54157881643a20a6c14d0936055a0e5c1cb078d23864708f41226a103480242d585aa4b1491b46018c02240a4abc13d02722b1a48bc9570b8231120e5d21d136103ee0f981ca809303ec04180490532210a07dc083009203ecac3804d0056538c48b92a90726262e3bc95ee922f012404180fd0ada0124ac3804d21151bbe3c1935e8daf15f494a46bba09e02fa2cfc77907190d465db82bd181901269108049005a404c04194e317be512407c8101139a262c3c28151036a06cc0c583910ef21e6c1a08351288e245a27fc8ad02a1136e1b28c74896f480c54c4049a4424ae49bc8048861b1e643c986c283b31e648a840498106404c25b8bdf29c611540ec81010dde4a342cf92a924263c5c017941f257e3b6c14694492696383c2bf858100923b9ca65819907ee0b8427f88f3099e4ef426d86bb09be36041868c9c8d77137c72f44db8a22358c1868c80896f4de495c86bb096e07648098083020203e4377859f1b8a534c3cd87031db21b5c36d8a99247223cc58884db057a346a35dc4b7262a020a25bc1d9105d122e7b28ae283b34ae40ec4475903a0b0a0ecc1d90916020c3cc92bb0a66404c08080f926f21e6425d94d31d8a396a0ecd3792572122c0ec8708861b16347ee82ef1fca093c80b830d21c10766245879b01064c5480980f9251a167ca718bdf08b64ae423a81d90d761acc25b899108690766a6981d9086911d636d88711d8a4e5c23a86bb1321122e24592a92656538c2458083251a00bc997877929ad25c664c82bd1cf9144670f8c7d057a33d2245c3412026167c041810101f21bbc9469341005e4afc62094810b0212ec25f812312e2122c27f84fb0d2e3d3ca6d8ee70a2225ec14183412682295c75982bd1a45422eb0283409fbb3f7482284072075372e6308c9b173a21dc63644db89b63a92377d4e30ddd31a630483f2939b1e142a981c713991bbe3778bdf0f0a404c0418101005a020477381b503663c5c1c887790f365212377d22126f21bba39cd4b70b161ce2377c6ef264e29c4a0f8c690dde020c809859f0f36029c8458455227e372c851513f94e2385c26f8e5f0db64ae4381508b88b639848518b752532151c20e8ed5113a38d20fbc1f71e713ece81290bf05de422a634d2b926f22f7c37790130106040425f84bb0e124afc76d8581009a0124773807324691bbe3779309283e404c2cf85f50106040401792bf010215fc7d98ee68ddf4de43774125824a04840fe46efa442167c2fa9375068212ec37791bb053e42d40178c69289244fc5754fb39f66428ca3d8b749f6727f48554e03853e380c62585d11ad1380e2ea8e0293fb3ecc4fe8c970b9e32629bad0130106040407c84bf0976048c01792bf010216040268ee7268248d627f848a922f46f425a44b78d761acc37b92350c1226442b391f1122e4dd48a988090a8e12da9cbc07324ce07e421a93718c120fe28c5c325165131a6154832718d142d680e909305de420a7f6c38706de) (q (ReplayFast.packedGroup 6 0x3baa814d08d21260bb4841501fa03e40a4178909ea03f0bcc17a901ea03b423484982f72039049609282da85bb577416e4443906a344a21dc43b08850dfe2d283a706fd43be8b991532589035e2188c3101ad42e685c8731216543ae9db81d0a18b4b3c0e850a1a81a0742139c273009140d60088fdfa7de161c9fa4fd5948635a415f8cc29e5f06ec0d98ee69d8337e49a34e398022546a54ac4450872111c54a418f86de063a6b9c29f1ae613845854e11826a3062289c1050a252e661418b989c1b013461143d78ef20f5a6fbce370ba238e25f5c26d009100de9ee803683a30744024826d03a1099e133804897c30134b1141d185360a740e8921327c52ade3ca93a694cb3ee41ee911c93532c544ea82bf15dd26067c783d32141074614d81d092ff066412141d5956e311c65d82bf144907460e881d512fe09bc7ea497fa42611924b9d3731e5d209696591288f2b35ac3ca40d59c1a035406c83c283ab484c0ea435f93060d7c5cc47959bee4c0c2be95008eb7038c80041d583a211940de41d183aa074413792bc83ab40dc0ea4747849a3de2380c1b912fd0b7673d851f1d8507560ea81d105ba075438081d08e2f245c4b947019d82240a300d4c914e10b7638086f90c0107563ca81d103aa0b743a091de85bb07441bd81d50e8e26043ca92f9104a1d6c5f092230e2e17d419d82dd08ca516487589c50a8926062cd927113021bfc942474783aa1e540e8859b0e8e30520eac1d1067e38441bd8795072207b42cd8beb06f61e541c881ed0c5626a49198a6503aa1a3c268923c9c231e543a3859b1c21305677485f097d716f42dd95ec97831d043a48e1083a343f40e84b97972e2eaa0e8c29b03a12e6649d82b08a8b151481a910905de431248bcbeb06c6521a319c2c1178114f67ef902283a3074414e93e2875b18ec66542d5a6462e620e8c6330a7a18cc181921b28b211940e8895f0f364d4492d932721f1074616a863328b2119414e85a705224e640e883411c3a5814501876726e90746417833903a24c742a290f885ab18cc181921b05aa509419c925a85ab11943199175105e486ca7f829d0b4e18d49cc963b0c060b54252932b075a4d443bc940109a10eb61d692308ecf37dc61846338f2a0e440f6862b0c66305448b90ef0d721d9c99549178c5618cc417891700e629628bac33928493056907862b0c661e549b6882f072207b49bd917518294dee9b6935f094a0f5c9954c15a65634543b38c15068d4dd62008ff7049e449295fca451aee0afc66249cb93964afa61bcc3718cd496e14885a724b6247c0c782de8d2f522c34b4bc197820aec5d45373801e087a9b7c2c1057634ba7efcf7d01c63f7a9afc4bf096a4cbe08f9230a14f083c5984da19ad64b0415a845f03de368224ad0a7215e125485450df9ad64cf48a95051a98e4cbca62470d8606486c2d18f132c7610d21c0c381097d198e019870d28a6046c1ab453d8606486c331853c952f1c34217d62b0232046c956442da59246849d340d7885e10b406b8a96a05b2bf40318c429bef35ac98189831bee0ac22a2c545205a0bdc86f454585d60bb4828437f8a8a0dfa123c247067a090a997c147029250d20e8c1d1237612ea736c4df1cd9432e1e990ca837b06f499783dd1f754cbe0de91248cc71bf43315327a6e64c9cafb8c00a64f0da41b18de6a6472e945c984f9173d4c2665e836917554b2e7e283db22753f567ea890ea58b30c411f8b27009e10d295fcc1106ca2f9a111c223146d272e1b483631be1034e06989ca904b1dec41252bbac02117a564cac928352df61dd8b7ca52b3b844d450eb99862c246b48a431a7a312c49bc205126d3d96a3d8f6487af43ac26841bd87b20f5c7e041b5837a06d40fe527b8892357a91cc00f271d48de2228447144102860508976a46718cc4be875a8d334d0c8b586992309471e4bd8320a317005c9fa490da64632ea293c90d0a4e149464d490d975a148c5ce490b921624327decfbd092a3f125a2cb451902018c53b513f8ef243aa89bd17309a61de43b3490d921a44da5a3cc2d0a32309216cc2d91cc1049e0938b4681db02a407651159af62f341b38d4ea1ef0b74ad78f3aa1df1ad43a089b113512fae616836517d543ae3bf8783068d438e025845d88ba19ea861cfc5222a0f5489d451391e2144a7edce051fb60a7a000d42d000112061ff90f688bb120422e4eb3964a32520e5c1cb002a005c759485781c6215a84ec00f04324adc1fc5063802e4e1282ec97d0eb1026e3c891c6812f025c04d4f25823a3c921e0c3c1078616149f448079ede0f7480343cd879a0f1c00a80d71e5e201a81fc4e509c62d720aad2a902a93d9620f81fc9a87035c1e34c8386aa44fa632d09f213a1cb484d4a27854a289a04fc09f24f52f4e15287fe813302641fc4b25888e287a4c3d1770e8226c44c3448b9eca122c585833316b925fe0a381b103e20082241c20313cd11ee87187970cd2166c2ef8629102e40bc4bf870682ab05540d7c29b04f105563cf8155295e012c13a85eb105e4caca5d81ed1a2a261433e90c304f20dec14693c108ba06bc918848308ee106c9bd84d0835f573c23d8bd282ab4aa40d79363282e05549958b29161b1e7c949440b802a151a0aad2a9035e4d8ca0b8b0d02aa102a586c1af26c6505c5864a658d6a) (ReplayFast.packedGroup 6 0x12401c820d06f21a040fa81f9019e12bc0e18b17277912be1bc814b023e083434080cf01ca37e40249229043e201c2be857f078a415ca888c9107ee37da1d3c0491e4e00e410684af1e2e43dc1bc8681163e033c6fc84af03860e9c64a89790afa2e041e28910a1ef3c9c2578f172167210c5014f27a16608341c8879b194502b69a686c3015905260a38149041a263c0818e3b0166463a5bfcb7f03a122b645692c51e4d4306252937ea17b17f413f50bb809610fa7ebc5bd1fad01162db8044a163449c88b8403224542863bd94a4a04b0dec8bc4ff1859a520ca2a9358895314cc23984a90ad61dfcaa14f918f0e0c3c79d4f8384ca09c40aa4f1b85de52fa749c63103a139b61dd84d28ddf1bbc7cd4e4ba2a610d40fa81ef03f23c6c96a4d7389d2029a5becb7d11e12cd6562852916a129961898240834f080c05481a685c73d6c1714775852e193c92f46ef82ea40920e1c1c3152d115e037925127e10e069a680ad815a27141c0810b015a012c850838108ae484c9c74457815a42cc1c08457271d198e8ea8ac08b1b18743ba4457870202b4130821b2902531ca6c820f03fa032406591752462047ca10828d276e429c59a8361086e012c3778515071214cc2bc866306de35cc532845723f2163472586eb0d4a3fc46f382cd1b61299653288069ae7575c128921894cb133c7e58a65080e35cca1b84e91cd91bbe9db935e8cc71bbc1904381815a271405680bb1d26569c985829900964edc14786632426083497c923f087e0e0487c4e93853202b401980f701fe2a5c71d81fd016625dc732d2132655384682b932a9a8b484c2e04c83a8560a9423a8802815b09bc056447f88fe153a598ce6509d22d52476c20f019e115408445c1905e582499545a58b4a07421bac5c111d90d7608a87a684f742c41e88f90815b02b414e8b31015a098413d820d266a00d405d821b051e0dd4641885f25f208341c8877726160d741c0c1bd264d0dd697c92131906217c05a80bb06ea0e0495689770e2d320e42f8c828d2f12fc8be89770d2d0dd6a0c80bb06e9320e06e8f8284f72cc4106933504f52e267088d8296630a6405649cb8e6244648604695a1761cbc85e40ada76e02b2095c69519061e1a056c12b015a12fa39fc9cb222902b609580ad0432484c25d905125f22e248db4207833a4022056c29b0256531c05682070e7e2c7a442d2cb02ea3f723d3c39500861e9a022c2a5008a2212056d3b702565364a63820d06720e24081923f019612fc9c780ad24320f141b78250815b08340819335021610dc06484bf0a660fd4a9d851523720d8406e8219051a4d2c4c78e931662201ca8890c3240a00a45329397080e02b46b986a51cda50da598c04b08ae47e472592cb1fba1634352817516a104aea63812b06f25312095d44f0096074409594d9298e083499a921325f248fca2782a11a8a46549fa412ba69a20bc1078b310206042c22a94d9298e09840258219131e219c8ab94811e2e4d2c1c4854f21ee04aaa01c60916d94fd60588868a7d735b46b4861d1abd1d663bd87810eb14fa63b586f2a193432438453e7a80e26029f1c9b1078d37de2038a64977b2ef464a4df3a67a43ba5ffc71d233d07ee0fd8b9b17fe17445fe4ad19be62b446fb53ddabc256d29cbc5950b3244ea2adc57d0ab5438606a90dea0eb50140a04ff1a1c24e5c7f845978b2e44ec2cc91388b2f16542cb4f83a12a3e0c88045978b2e44f2833d04505ee44f27c1d0ff1f5a419c7c19074a70b06f49c2890ea78b26049c2886c962f2c5c48753bda55a06f29c6d28d0795451e1428728a1bb321c9c68e4ea1034524840914721ba1abc88353b19b6e47546f6539b8a0652ca9cbc40722390ae696482b9066e57fa7f3c6ff1fcd02b67e591ed015a41da58fc04b163d42c67cd83d321612ef65de8c86a5b3531c8dc92d8a71f012c9f1538d8baa174472651059912187464647fb82261fea845cc7f19122e6c8458c7c9f5f3ebc1ee83d32209120e1008482987331dc61c82bf14254dee0079200a6eb1b941e453699d920d02111ca5b0446287a7fccff92201141e28383f4a64741f40449008a5973f0c7dc84071edd11de00d847729d91b7e9a086de845f08bc14b5023a046422417790bc8a1b3d2428652c58366052a8fad2af254e0aca572d1f5056d059e3c188530642059c57246bf8b461afa942c395221942ce1bc8084a0ff42cc83f928520e14a562948774a43b0aec6624c2d8dfe4a5a4cdc9ab133611f20a8c03302a1309691081d0922b245465b42dd85ba302c616851d184940361ab93e720190e161208b27243a0e12942c2a51a45431e7d0825b218d1a760a3876083bf15340ef869c9d871ad43a087492529145e28b85231d853e0e1268f829b17093c6c54037a74a00da919c04b2b9506463bb9232829f06440a74b7d8c962df282dc69120b549ce05d92728feb1a143fa408f81fe023a4dac79b1369361e1018d869f0719647c14013802619ea92dc74d2789109629084249c7707ac71d52338f0252b25a3cb471831434e1c690d3071545b61c6838b0ef64da20f9d16d26b102860f981f9014145d60a4814700413e267c4906521270afca7e46e18b0e1b84ad4501f9276263415a501d8a4e0b621ebd4ed12ee0f5a7dfd01f20393ef67de8fbe9d7b1de475e50838072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101c80383ff224a0a6401a839701ba03f407b8fc12156009c14780bb20f60854046893f0aa651bc9bb906d056209240209463054a20443df87af00d604bc0988bae927f43fc89d872f21fe44ec17b80fd1f8205d497c8b1891df045417b88ef1a55227e9db911c8f270f34895410982124a7234ec3990d3911de008847688f3161c23c409b879a026a371c793113d0dce3ce893e861f1e0c187416f86e605ba283c6e31cd9027604e85068b4b18bc2d2505b872e4a127f6c3791fd91c062ce905a8c6700cc38041f783d607da2c0c2490c6511e62c08478930f1e444c3496f8b3a25ba74ac6b91d2944fe10791238a66382a44fc71b2c4d07663cc870b03b24c5a33fc67f079a19f2446c79121c5105e321845a87c303140c183e1034e1fa4432888d082e1db444f47579ba21e443ab86b51345442654182bb1a0542e66258cc30576290a84fc5291b91423632189638096258a844cf1708b50a5602582951ad623da843d15f0b2208dc16f5085a6c24eeca465081879a4b82823c29b208e4bbc1088e1ca08f0a6c87592171c392dfe14d804b041a482c3d0855303a216945bf919d163d403619c833f29fd3ef61b787289f07134426785c5078903c607892db12c13d461e6919a890f12342434927924e09d267fca7f19fe0aec6444e11a76e411a244d39f09f6162c2bc84892956048a700c10b14fd15862d0856098cb106ca6048f584ba1bc40bc88f4986f0a8c2164b7d9e4e19ea4e5ce510a522fea4c5cb7d068d247e9db81bc9227534c6cf4053a74a013c029917c90130a6c14890d2866f07e418e92a685734b2419b8e0105711c5696881548d3b085c9e7469598ca272c34a459f84da4902291d085213e0ba4846435780660a640d88357125a484c291811f246202dc380898b22dd160e23b877f0f06184c89f452380660a640d88357125a484cb1580b70e0238420b1c33924820394a1083390b3e058a1abc1b1053224b4909821b210e0a3c0198085260a4dfc0e2904f1f0645bc90783570646271413683390ef21ddc36194a908ca3d440de890b1226359a28bd64d1d49136e80688fd1bf1130e05b80e486af062c1ab41b1853206c4b15871524810c8661b8a10836306c4b15828f053200cc05b916f12f61de43bb8321230a12f20d8c299051e461c2be914b12be484c9109229254a421c14e8033098658ac0e281b1037202dc34e916f241e3d6ca58937f0eee143c6b5880922b2118428b84db0b063d848844517a42611840248ea9092a3ef4892912304b6145c64d44dba426118448f80492172136c91d91232112148c73b44db88c242048d88fbb04b6136a8a5d04f071a434ca1087792b5140a6814914985ca0bcc86051198b421c948c3508785324bc4b154fa1859a3e82841c29d0cf140568e38321017253625e0cd910096292a0c5c1eb03ea062c84149798b4625e45e04109819a04227fcd08720420bbc8574cb7996e147464a469983161a641ab4497a25e44f424b90449f6b046c9624207840e41127d2c0890052044c0ce8d8d27853a7e0c9924a9beb37d4ab98b949beb04d4adc4b3b8a462ab2532cff921f100fe002803f04fa0a8c12149738096283c05481db172924063bf87791dc22992187c779061e4052448c79b067624023f9cfa504b2095c7da43cd8e4a0f3225cc4b909691c969db8f268cdf44fc26643cd8ce219bc334859b0c523a7c3bf83cd0b7a264c478869312e637d21e6c3cd0c523a7c9db829b0ce215b4314866f0cd2166c97781ed03de08ec219932b04f2076c3bf86290c6219c42cd85df0e4a265459d86ff11224c9c70e81df0fe50f369db8671009644649db928d07994466041890e9d3f19bc2cd8e9f1dd2205c2f94df58b7a37d4a00823a879b16f4338866f0cd2166c79385f32232055414d862925de3b540f688f104760f3288cc59b05221d9a2b0c2650ac1445637f85f4a21b17d493c815497c303f45f0426b84d6012287bd2c923562ada02ac26500a943669db8154a1834edc86c50b384de4802773c4fb267938ee6fc8047808e003471d81b91dcd42268a486530cb207448a5504184da0e0281dcfc507ba44ea7fec34727c53a4e7ad91fa9393316c61886cc93330b9484447738dba26648b28772908b202c42240fb89a2272407d437f8eb24ca21bec37d06fe4b3a1bece9306f906163bc818496f31d2c3a18f0d16f10dfea2f837e9f0702f41d54f4f9f8609348374f2784de3e0a75bc99d1ba137de0328a168ab7156c2d59154992341148208403207501fe01580fd00fd2c5e01c868094af16042be918b27dd1bb638486ec92f31e442ce87410c4e19a48bb8b7890a75674429493f88a6466a0b6cef502d912bea8892cb07a644342038ffc88b73d3c22d414984d60a5a0a3c33b1d6d02ce1bc8039041a01241c8879b028e02cc06480cb019a263c890811f095d02ce1068103016606c499c4147841a0de41c8879b242600e40a3898f0212052491e4147841a0de41c8879b2426051c91e44afa9220d021d3c3a71e2e24fa084c04902110e9e01c820d095e071c34080cf29920d841d3804b127e14cc29f908a927f0e9c64344af841a12bc01c90c123420cec9098a569223071454b44af927e0d020e1c049021505260248039041a05240a38341131e1e6c08181c307210e9e1d3921321650e9e02583a703a2) (ReplayFast.packedGroup 6 0x94822820702ea00040554027828a41f40b7826d1f86050c013812d00da44e4130906f008242b4124803f22020a3c8048207022a01bc3db87bb0f4a1f1c055808b223e465420a83b52226085433d865b1c0104560969101040e40247e18027227216cc02082131f960f6c89382150f8646041b882ff2746447c1cb808b0f46044c08a92d321ad0856055808b2746447a0a2c26d1f86050c036913904c241bc02090ad049205120b7c14300da44e4130906f04da3f0c02090ad0492038c804828f20fa05161a588050f7e0f74038414384da3f0c85690450286037407183572011050e822803902864e04897826d1f8601b489c826120de16cc02090ad049200fc0a29009051e320c83e41459f8644e41ee85b3008242b405193d905421edc0a2918122d20bfc1b84145a1ae44e47e1804107ba4f643db9181289a0a8c3dd881d0f4a0094204869d2226022c88f8fff083621120a1d04504da3f0c130906f215a09240369139227a41041ab900901c6050602083dd0dd64f649288738807f0a3401f8beb1f8500fe14c9009004a016c83e8215264601b489c814120de0984856825b01c600fc9478c3106163f2c88990d70f4e044c82291fd0b2633ac37583aa807f01b489c814120de42b412d826105324024071802500b64c8c01f82a302860514822816f042e170c7e54217a48642b20b7c4750f750516130829900da44e48fe92a519d6534c37591b91445050e6b59139215a096c83e821525820ad40a19045007247f449d8ceb021a047c897846d0fea444a0a1ca0f026a27420a0c299201201b4856913904aa16cc020907d015f038c641403f80da44e401f826104da42b48378fc3015e0a6480440af851a009407180a320fa4c8c1a580af015500fe0369139053240240a0904523fa0a3402490ad0afa164c675907d26463f0c12d80e3004a02ac3e187c5101646043d487b9069641bc37583dd27b2176c2b8803e828301241468fc30282435c089821705324024014806d227241f499190ad04b6038c05587c30f8a460440d834b20de050c1518c311f9623ba0a1d139215a41f48c0834b20de202c071825b005209f41638577248e196c6c680430eca444a0a0c299201201b414690ad20fa4c8c0248215005244e47e1825b01c602ac3e19181069641bc7ac91f3225e3f2c1ae911280db4ae413790b3244248d4006801100462ebc7e1900900da0a34856932301c6050486b8fdf121905061379221028244f491a92b91f8601b48598023051a2ebc00681428283284c036c26f244248d480492b91f862ebc49f90b3002227142d0910100da074c0a286ff215a038c0a090d705d62e544f98f4f009649c20a2d135220244f43af90670e622f5a036c26f2442440491a92b9175e24fc85980110b4201b418785ef21ae0bac02590091f8642b407181db13e501b61379221220248d480492b91f862ebc49f90b3004600344e2913d20ce42b4071806d20de1c3c13482ff21ae0b3c0a28827092e1f2c40680aa82830c3ca1c816f17a901b6071824d00132e548d38a0e800b00240368005000e41d405540098f7a1eec3ed87c7001205025d7c26f2442271482245ef8b4209bc37f85ee927f09bc4e2893f244241124d0d11b00ce01a44ee493fa166008c006826f246a48844e292b913422ebc1039101051a3f0c0a1c17502860bfc8fd893e975f2ebc73645efa52e46342f78b789cdb09bc91a9221201206748804baf84de488489e8a1386f61bfc2d0826f14252cce33a866d2781284e18286c0861f0c3c3488bd50e961d0c3c3898523bd2686137923524422714103826f24424404137922121ae09bc95c92211f8642cc006801104de3f7c1468023246a488495c893fa01224fc83e8089121924fe07190ac921b05d483e90ad20de3d3c02082a500d61edc405918104fa15c4a1548ef8f4e444a44fc04b15d10db6397836c908b196c164480da646022c773911e9003038c05547639426012c63b473984aa3d5a35dc26f25f50db61a2836c8d2f06fc04a84fb273e12242bc858b0d2d0db61b68f1a8d5f243464645e780ca27ba0a2c687028916d6800819d21f104c63578131223d12863cf867e88af0f346cf442f942a10f463f43ffa49a27e21d5c3d50086115a1cfd043207a0f6c7bc436ba0aa096c7be42d18f0e1574885872884572d5c86182f7240908a63b193e883d316fc4c1409b8136179c5bc905c81032684040412f80923dd2088c6912895043e59984a10756003c008873881c300449f7408d838a10bc7a9407f80fe42f203dc07b113e100c9db913280f7227c20383ff276e401c892807b1222410a03dc89f080e401c1ff9125053243fc097828f20f601ec87682f1011a16ac070872b021e43541cf912d0d1e128c363410f8fca5762070c28f20f600d40708343068a4354a1c801b0d750386912884506d5023644f8407200e0ffc892829921fe04bc03d90ed05e244ec8768709270501fe1a191bc80f702347e0826d00f63a8c0db81bf00fd0236191828f20f6023410a80351e8a3d0c1cb802702ea0b44a37937720da092402090ab28c60a94408880d0f7e1ebc400806b021e0444089822b0452038407381e90b6a4262168d0ff051e41ec89d813121aa42ac477912d1eb246ec83682ff00820934a3182a50563460c114413185ee044c34382d0825f)) (q (ReplayFast.packedGroup 6 0x66c04283c1072d0f6e0cd836f010a0f041ed8d051cc60af4647934d072f3d841cb43db810a08341ed8e111ec24cd474b931506464b1c3548dcb1cfe0af468743db841a1b0c93093351d2e4c54616832304820b1c6e58c4c8783066c1d58b5512ae2c2a1d5c135026e35c21cbc6c31c210dc623b847f09a10d7e31893630c621e444cf867886b31454705409b8bc20f343c8871901350d1631786290f2e0f349b64255868a09547ca8359009629dc70b8e35087a1e74712835d8c8619fa1acc2551f2a38dc14e810b14ee112470b43459f3a09547ca8e17081a3e3c96e8f6c84ab0d6470b8e3506ba1854265804b0f3a29dc12a83451eda02a42038bf51f1e3e4c29b9263034a19e212ac35906ba132c71a8f9925ea09521aecf9d259e3e3a1acd037068a3db49c78e1714ee02a49078bf484ab2fd470b83451eda02a4207840514ee3e7412a8f92869753540af4345a5ba3e3a18cc41b07810c3e5ba90a31eca0b5a180c24919fe0b0451642e58b321a1c47c42c784920124127c2c70492093c12d824d244241b2127c2c704920b9412792211f090b9612482d3a4423f02163c249058e488491542c7849248847c742b184c2295c10f41938b3a0f34587874f2c76486c3018ed31fc5038685280e1138a0c3c32981d10cb50386952803921d20384148828f051a400487c82c70562196c7dd810b25ee038c8358193219e0b941808163147d064e95280390b561a44a22820722d10386952824920f2038416390f905320a6c800912703263eec8fb80e310561a8483582a31b4e44946be910f00ae17249d382d30d2251146de834311c243ea169d1ab078d064e1389465224a1eac83540e1a0f243a49528249032643e414c829b2002449c32d92f704e241ac7dd8041054a038417f830122d2433a0c9d07921d24a9401c83610326433c1a282e5046a434c26d8cc1125a154c84942358072058a0c9d2a5007216ac3489169023a36f480f8193002a524c11a8f8d0dba487c31587cc832736f408e91690d22511495280390b56064c74f8d932bb2421c3b99420858f4a9418782c6840f0b4c11a8206861f4a941248039138a3104a379125037a3eec83585b3061e07448938595282a2f4c459907910420a3c3ad82c8861f41ac02089c5224a16cc124804b16fa0d5c057c291200202bc83c42c786c243a413c803902c624b483242b1a14a0a44952836104e209b4a3292fd0cb643a483582b1219e0c0417283191a8d0ac6a3292a504da00e42d58691288a081c8b44289823a3d4a143d0f507a63eb213fc64322ba3d0213ec80b2302362a134d3b72065095630288ed16da4f2c5914217a76e21b210ac28106bd084e3aa93f8840f0a241438f8c82132a8454e861d150903d60f780f5006a04244c781f903ea12141034161867e0582103d377269a05860b0921e81eb0a6408480f50702488405d884329023512084c035131e047407a80f7019207bc10382130702087c14c857d0212210c90583410ef24052109c035040e0334147898f023e033c07b80c903de07d4025946f254a16ac9c880bb0ad23d2428680850b0610fc19f816105ba41fa103c1ef05320e2a0b7d0290a45051620b8464828337d40538abb027a2b6a09fc51518fa31fc61d8c81191a312c62f8c6b09f221dc64285371735038615894b881574dec1fb405f8b7e3b1201fc2491341009e318837e800b2cf44184001807e00040708005230a1ddc8b84005804e017c86b8143227a46f4897868500da165c0a280e1000241f489c80052012464c01a80b7137241bc2d9824f054a30d44dd90d1223d001601f910100da009c002814500be435c8de8143227a44bc34290452272468c3ee88cd0d59017e0a280e1000241f4013803f220201b41a289591892017c0b782a10176290202fc03f2202000483e834501c2066c0029045232604fc0558fc300c6017c7d2413f8226464c0448029027e1f6440588230aea09fa070c0e1028a05020b7c2bb058233045868d58828b00148228027007e4404175906721ae050e9bb8011287105060558fc3007e44040138005208a01b489c8141033a464c12d921318ad05065ca825b215903860138049000a41140008027007e440403691391f8605041038143157e2aec175906704aa435c9bb922701c241ba0a1c005208a05d47e14141800a41147e1803f2202009c0369139014600d48c9937704b6419ca8a4115957e2e5403189f28013461c1504005800241f4013803f220201b489c91fd254a33ac00480052842435c1a2811506b21dfc3bb9388822b44e462486eb053e210c583925d1482018c7e140058012009c8fe8ceb254a000483e803f2202001486b88fd068a04540e282a0822b440489a875f0e623572002c027000200fc0024009804e47f46758001007e440417690d7000b0a840d880bb28410006013803f220201b489c828f201202ac7e1800123fa33ac856825b01c6001417690d714ae05048374005874e283a000c027051e00fc8808207208a40240558fc3004a000488f806d22720f740ba90ad04b6038c004800505d6419c24d8d3b21ae44d4094873a8157009c0244001804e00040248fc28003009c147803f215a4024045910100da44e402d802507ba096c071800123fa164c67581410dd641bc1d58a572226435c61882ed055646dc5074001a012) (q (ReplayFast.packedGroup 6 0x8e43bd94cb05260e42047c6a50e561ba416e808f2492239446a86f327661b2c23b43ab809200741b58b8523710dae05986e9055a065c16c836b13ba0eac1a58a891c1e14321d5d03715110dae0cb82ad05b202cc374834105820dac2048e7e86d7065c5ad80b30dd21cac2708e6b02d639dc7078211181a0ff41cb8fd11ce50d2e54782c11cfd0b666bb82c114890ab657180b30dd2313464a90371c1e326c23a8b9c832f065c05986e9111d083e90383cd2365065e8ec801c81670ab41078197151e326c16080b31cfd065e16c80b3832e0ab400e8645016617942ef834b11ee35ac14b8285136a45cc93a88f121bd0d2e3228457054d0b660cb82ad041e007428892e324ee125c1608c0d1aee37b48f384f8855b02cc00e92b9246a46e2107c19701660074107815f0dfe0ab43268a5d23990ab610785612049083e322834a832f32640599013041e0072059c01d032e3264059820f951a0b0473e91d91cf102ce0cb80b3003a033409d80492c0e303c8f591b925c60a7c39f8a97026a0a6413441978166065c02484b70aea083c2b88b59010a302c2a883ab06d6270416c420f8166065c25b8575058e012400e80cd041e23b42b490a726063a4496e80b50a46576c1568519158e2d041e092048a33012c00e851917e2385c70f8e2304021e2c9718d5f1256376228cc04b003a0a8c034920520ee3ee479b84f30a9e0eac6068c11180a174c28c8fd28aeb01241cd801c8ae3065c024801d240603348db85238a4600722b4c0b3032e012400e80cd041e040c9018523851e4b0225bc197009200740668c9b2c0e2e7464a90a711da31f42ee9203096e4b046a49303052631b41b38fae832f065c64d8511803a49dc9718ae3173a31b46268c9525520cec78b8c610a2a59120cbc01d032e49dc9718497058239fc5ad8c0d1bda35dc10284f989f2145478b8e7689f32d6c09a8dc92666136c6db4497951e27744fd8a63148a479c09a84971b924ccc52a84db85964cea24bc5151e2e2a220cbc01d115219146cf91d311ed02ce05981970f2218c433c4197816600740cb878f2902483c024896506f640dc4af8f3b192a125c1608c0d1bda2d6c6bb8db700c60d8c7d0449794c629144fd8a5506c60b348634485851a1fca1acd0e108b502ce00e86450166065e73e8c990582520454640b3803a1924326943c803b065c00e9037092d00760cb801d0166012c5478d0f0576326a0cbc0b30f3e065c1ac9037111d0d6605981db06b200740258a8f182235ec7408e7b242647741b78dbb060e37c21acc01d16be0d2681b8b58832f0cfc2f58d9b0e1500760cb834906b2007426d8ae286b302cc0ed8bb705762e7200ec349090a065c24b92a906760c8c108921306de0d8400e813509f2335c67383592c8913e610282bb18c231b43f08c7c869312140cb849725520cec19180b324260dbc1b081db003a012c50b8a2f13ba27ec52a8a63007e479c09a8348890b065c24b80b303b60074395804b090a13e44ee850d93f60e5c1fe94f9150d13e600e8197090a02cc24b81db0e5613e426d82bb176e0e5c1fe94f91a0d13e63958b9d15c611d61cb83fd08e9125e059804b09f1065e05983510166125c5ac801d03b6302c09a83690f3e024473c83fd09c239c4734850d06de065c8e182690dce45ea286c1db18161cac1cb8e7916b2138473483fd1ce211cc6f591d5234236d224bc0b303b60074395879f0096564c954921323ba02441b7867f08a6403424b8a55151a475453144978e560074a1b921306c24aa419184971b72303c6f78e5d02b204d42ac80de892f1cac2749436803b02cc3cf804b092e29146628b0b1aea076c1029593242647745e68091053e0dbc69f867f0f12353c367815908a61c4c0c0801d1add13e65448c950576342226dc0b300962bdc15d89dc892f02cc0258a45243a3132242c0b300962a3464c82bb1a190d4619f914c816702cc1a88a8b1a16325c2428e7f257e39dcac992a9242639f419c836f276112161a88409a06e39da1a8c3510812343c81b8d0888130d440598a2f058230f495f840919ce0dbc9098d0888133424ac992a91a1a0ce48ea8cd686a302cc15f82bd142e0d441b7837b14c64afc5478409067e0ce454691d514a910269548a8886a302cc15f921315110b4619c815e81670b44059948106a20f6c2048c1087b702ec1bc859f07b510261a882d1081110362748bf0881310245e6934d181e0dbc5f391d517b60ce49548c0a8813484c605435185a202cc024840d06a20f6e1bc905085a30f6c1688d09192a0af473b42d187b64b1c1ed8ec70166144402488ed0f424d2ca408409090a30f42748d0d262a44fc1c282d1058d12161ed8409026a3b1c0598511009223b43d0934b040252042428497262a44fc1c28f170a2a0b441638c6d1b923182168c6f927ba0b4224bc4e912e1121673f82bd193511d6a7c8c9287b74d34a40847516160f6c763934b067250da23ad34d016611d4447847fa69a5204740829f1d8e4d2c19c8def1b72591429094f91ce911d6a4083db1d8e4d2c236c4e920190f6e9a6888e81670f6c20b835129020de4707904f016649ca20bd34d082e483c3619041209d105e9a68ac7180a303ca408c110d460214361891d1c21103605d835186a22e721edd48107b6210c1cb440996b62bdc15e8ae2872f) (ReplayFast.packedGroup 6 0x148c20393b709f112662aa85571cd211cc738444f88ce123424c8575089e375479f4575891a148c23385750b0649a408f858d1e6a3d342c59239296d163624685590bf6101c1f3884b116a4f449048f2c8b07123424e8577a89e3bfa2bad469092115c62ac85572a4115a62038f3489331264233454f8aae0f4437585d92741148e26b93b71e8d146e20780e88a33196478c451190ae3c62286cf1508a23cd227cc01d1e31135e9db89550536119c27c8f291e5a0bcc26b86ed1e89135e338859b09f2143426b86710c0a181c8858f351e2a11444308813119e0a941328f108a1b057c31a44f989ae0a742d281d112aa19c476f8f4509f2510c27ec3dd1da113e627c80e328863b4227cc04b0ab229f475d8a748943190c25043df868e262c28088f109fa17241ef449189223cf227bcf6708cd135e9db8f1889ab116c3fe8563243112de2ca82c72771119e9db8f4a87bf4c84725407b80f644e20f2d1b9251d078676a92b6834f0074436417b895e05ea0c1c18307a60f447e04183a00a44420bdc01d130104ce1018424820b4c4c9b640fb826a31bc1ef8c62819b28c40828af9019a03ec61f804900c60b1c3cd93511772021466381351d1e04cc7bb40cd81f603340568105198e1e6c9a88bb902f634841b4808515f204d4134836f19d228c461f804900c63a3c7678f7701be0cec0ac8cd882f702b408280cd1462057c1bd833f24d630fc1608d1c819b033407d8c3f1d1e331a07dc1052b26346a066cd1b019a4b3457c80ad146233e40328f170a2a15b420a82111a0a117c57c80ad1462076c9778bb906c203ac66340cd9a2234140568a3119f2111c57c806504224b9468e817b1a4203ec066417b9e2e14541088af9015a28c41a68fc9198e2ee468c813501da060c3e887eb034d03ee78b8515015a28c42238af900ca04143c5861d01f62ee407687d5118e4b0c0bd40fb8c3a3c5c28a80ad1462111c08289751a321c440bd884701f505ee3c588c711d2198439a85cd0d3e187a07dc1050db602b4518844715f2019410287e70faa0e5c0f081e509ee05ec233812d06f203ea24bc62d0c4e3112245cb3d0cfd11fe191904e8737114c321879d0cfd0a4e2e682c684cf539415a424f81620072091c3c11809041668f8cf909d22be2066c4df1a2d02b605680a7019a347c2748cf8819b1e6c6ee80ad0f3608348f1839119b202b45dc80ad198e029c09a820129020dbc6908ce9213e3412056c20d019a048c056934d0f360124082839084631e2c950412389fe00b40198102815b033410680a708fe099c08180ad248a0a4c2a940ad841a033408180b501720e6ca4086c3015a0d046fa823112f6262499681230a9e08348f48381049e0c4c84494ed21c1099e053847f04ce4aa48278b8884cf0334106804900ee099c54c808f264a1e0c26a88668703012c1c0447f809652043618e11090a11fc7078ea6890b3614a2d8eaa88ff52043618e1125124b8c2748ea7183a37f47578f1704021e2c28a858d1ec10e0695c83810be901661b1805888eb09242fa82c688db24c45668e1088af04d4134443f94b210fc27294f6887f2dec26b8b70882f0f748a1440997c611cc5b143dba40248840068714879f146c5a34081805e02021d5c2e72181053e00d93010d8a053c1fd4397840a4b7a1b5c1bd1afe243a175c2eb21820bdc81542eb85d60bb4708434b8efe1c8216cc963087d065e8ef87451859023e0078196803b023c00e958925c60b64a40934d04720dac1a583971d0239ec23692a8872f4d34a4083ab072e08e41e78d9d1bde115c6f543cfa69a0f3c6dc964508fe4d3a1e7d1d507fa12146da43ab97b6303c5f391d518210dae16c808f03360f6c20b434b85b2007497194810696023cac4934d047211b414f42d9803a4b8c04783ab06f6102416c83cf011e0074ac4829f09d253fa16cc40907560de400e92e3011e562416c833f06d6023c00e958925c60eac1bc837b08120b6419f8475151e37c47408dbb060e304223ac08f003a562423a8db917b60e5c1fe8485a9f236ca23ac4571bde303ca84964488af47545f3839707fa53e46f4440987560dec00e808f25c6562411c83cf867e0b621d5d21316b2484c047892d003a4b8cac48e791b6a35d46f5836b23aa483c73d42d9a09e057c00e92e32552023cac482d904720d2c1b5cdb51512302c73c83071bd50d2e9548d7485b34aa45ac92a918160074954808f2b1236d40af801d25c6125c39f92a9011e56240ac8d751bd604d419382cd01be3c7c9a18efc855b0a346b54239a86e2c2a0cbc01b173102ce9818561079d023e156808f047200746b5845a811f012411c808f032e02cc374801d02be47ac1568d6b22b2122c64a82d91f520d2c352825b21e64a5c87842ad8092023c1568239032e02cc3748c950bea1212156c01d06c2023c8698809051e0d84047801d05420a049fc92410e7d08e604792a8820b0a64081408f820a023c00e92e3075637aa082c049003a0dac8dc820d019a02cc3748341032e2d6c6bb94812c0e02e405a82311cfe30344bd802107fa4cb4739408f811e0daca4083ab1cf5023e024801d06d646e40478b851ae9023e38982ad016617443c6834300920dac374834106ca0eac00e91eb2372083406683230dd2581c05c80b512f607f41188105011e21a2118c20d0462)))) (q (q (ReplayFast.packedGroup 6 0x21fc780885b076e3c0c087c40507c903a60cf8ed700ff22dc7af40318052109c2d485590aaa155c5f98bfb17ee2fe407483bb076e142a016c01900b600a42aa8955006200b403f8951033e2fec0ca8bf8805b00c402d80290aaa00b44a8812912a622dc4a0810f2716291c4a18945197e0d342038e70825338c4014402d833600c402d85150936074c094895302a6224c016829b081e25120a9c02910f651dc1d4894082531454a538031093600a40ba88b71282129c5b84019805204a402d8019025a00a42aa855702c612c40df841b084600e42d581c91c8e38fc1de83bb0a26047c26381b502a5072601c84b10aca13fa0dfc0290d3e1dbc2ac855503c607743b48e291c56389429b85630a6a38545f98e2f015255ac53a83612415058e02d80291102058c78c805b1e7e3d1c207801c82c700a44408f3f00724a94148829b1e5a068c496921302c62fec34c837d24ad06de7a3840f09f10066014801902632204799401980520064094c88112a900b601485550a5a14c4247872b148e250200cc02d003103fe3029399161e1d043a48ee916d63c4c564841d22ed02fe2b880371e2209ac768402d805202dc01693e11da100b605b8029004a010c01b88550f823c64071942900dd006605b8f450b624e843d288ab00323d1c05f844d1da1006605b8f452742214444c88550f8200b479a80191da2010c01492a504924f1c78c402d909e216c22882911e2900660148019123218c49529465243e366c2e540198c0a00b401485a30aaa155c9cc8b0f03a21cac3a087510e923cfc7948f2d034614bc24680f701f2040400c8eea81ef119422f834d083a0d1c5fb40bf9e8a4e843d288ab0b623d140149465096e3c6205bc8810051016e014805b1dba220476f409580724e02043c689022e11c202dcedf010e12344a380290ab2155c25684a70b523bbc776947710fa21fc443885b00b63b9427a8ef326fa3b340ba88b709de0f743748ef112f21b5c9ea405b810e00a42d4848d128e0edc9be805a810f3b7c7b4802880ff109c014405b9d9a014c7714029a76e00a2029c55702ea0f4c38f80378ab2155ca19402988ce014c7b3805b00a600a426b84670aaa3b7c7a38f3f0e5a021c79a8095006e224c03f403780523b7c23384d71e8e014c79f80871e6a0254396805b0aaa00dc03fc52f033600d405f403780523b7c02d889b119a0d5c23387a5043a135c7a380531e7e021c79a872d006e15642aa8eff00fe3ccc20d84bf1d0a3a0c3718e8880ff15642ab8043076a0ee47a285af0ae6127c35582f50dd21aec794403780b6014c10e802909ae119c2aa8edf1e8e3cfc768872d00fe021c79a8095253200dc799819b0a5e224c3d2857124ca3c42043c40307c501fe02984f680b7021c03f821d0052016c76f8eff01fe03dc01996070d0101fe0968053043a249425f807f02ea021e10e80291dbe03f4768407f8ab22dc422a8b6080a7087423385550aae0e6405b81291dfe127402980fd1da205d403f8b71170611cc5bd407f8ab2155422a8b650a662d82029c46702523bfc24e80b700a6135c7a38399006a0a3c14c80bf1e2a3cb40438095012604c44308f21102601fa049c09501261432094c0b714d20e6205bc399016e3bfc488821c816f119c2488f3d1e5621ec46584d71e8e34ac79682990731014e23384d71e8e16641cc8555038a072477f8f2d093a1cbc17b80531e7a0e84237405388ce0e640e48f2d038a3bfc26b8f4705ee066c1478f1506da3c8405e80b7017606dc0df821d0d2e04a479a802108a2014c0f888591e223ccc4268570873300a476f421d92aa00a42d68946805300a408441c1823e4f42084d3b712a900a69db802881d3499c3bc84a8805315d422784670a4616642aa85571e6a00a479e83990d0a3cac441887d0f5a204c42680e908b6106c79985711e22042499e89bf1d623c5499085fd297215ec15185af0b6209041328f44821315d479a80e908ce148c0148f3d08b6106c799841d083e113c795887f112e146c79f887d109a155c28183ef021214e40e08e9a82133cf4795887f112e146c79f8557021214ec10e8e691d72308430e80a91d6a012c551421d9e663cf4795887d109a070699094110ae23c442ab8f5b03fa1c3c4bb8f45005e4e1c76841099e7a3cac43e884d1e6615c478887ad0d0a0e642cc85571cc215444d78e9b1d524c8439786191e5a15ec14681c10b5e0ad478240e988ce148c22780291e7a3cac43f88970a363cfc2ba8f3509ae042437180e88213113c01485751e6a15642aa8557021238cc74c8e8308362dbc4388ea08213148c227846700523cf479585751e6a15e443f88970a363cfc2b284bb0a82522c91840e98ab2155c299853701d212642298455043a04240548c1689333a24609861d01523a1c0258a90843b14042b1841d0836309c1f78347043a415a074c5590aae397c70b8e59083621c459840298aea3cd4227852309ae119c2ab80291e7e1cb420780e9113222e44718f1509324cf43718e6708e639ba24cc4991cc100a62ba8f35089e119c2aa84fb0052116c723841b1e66153c04ec3d31e8a4ae476840298aea3cd47738f150112148c2fe84fb034a15e422784670b32158c2b286931cb63d5477f8029013a106c2298f330a9e3d1436f85611e421fec788409d813a31a426481fc8aeb) (ReplayFast.packedGroup 6 0x1be025856080b702fc0158ed1006e21543e08043000e3cf4788808700b6037478c824d00e201bc77f802326fd021e7888ed10052055478c89c3049a01c477f405b88ca2e1400c402b817e0f4c7684007803200a4003848d091e124c2bb805b010e043c440808d1e7d001e00c800710fa21342b8805b017e255477f8f1100a63b4401580fd28e502fe01485a9233a006202dc87d109a00a444085711e22016c9d080bf1e89016e00c83d307a23b443be8f44800f15642aa855728ee021c2358469000e04342b9868307722154428884f0f6a222c42d805b07a204a408b801900660f4c01484b31e42024c07f8ed08253006477f92a31e15016e00c80290aae13ac08b805b1dfe3bec2d492a31e164df43788ecf1dfa459c9f782ff27e63be202dc02909663c848b4805b288d045e00c81510aed043e00c8029129a0a244a840ff9c76448207bc30d2566021204ec4a90ef20272045c4cd1d7a133a03fd39b0ffa15942b181f12431016e01485550aae12c42558128805b511c34891690b564a9401c8ffb0316232419e820726ad00669db802900323d142ce802d1e7e255402d807f09f2103c7a3867101fd01fe02d802d1e323cfc79a8405003900660168f3f12aa006402d802900fe022c7a385a3022e1f2440f885110ba043c79a8f1905360a447968f1502a6068c04481631da2510c794819301ba4994788857101ee3cca0c9c0290b460b249ed86531e223b0c9cc4163804a20020a9c25b04b23b44a218f28822f22641ee8ed1091a3cfc4aa855507a23ccc07b8f35080a14b40d1829b1e5903de302841b18ca0c6422d83f30b8a12a404ec7770811022e30a80f680ff006401483dd1da2310400c83d11e660f7476885cd005a255402d85591e521bc40458893112a212c3d4807f1e8e16541f38f350eca319478885af04a614642eb407f92aa38340268f3f0052168c03f87490e82261c95d93e30f0e3ff420d84c50bf23cd41f48f3c80ff25547068029013a19cc03f408b92aa00641ee8ed107a23ccc70685cd005203dc04589870ce6027207bc05b005a06dc79f408b80320f7476883d11e661734016808b00b5027635f92b50e15022e79f89550052155403f872b0ea21d2479692bb0346106c08b853080ff00a42d1939924364f3479a939d15961014614402d8032016c01485590aaa00b47a385a30e9e01fc79a808b013a0c0c58781d10bf23ca41f5885d1116064c7a286f10d8e00a42ab848d096213bc0bb8efe813b25540168f47003219c47a284fd005a3d1c00c8955005202743388f450ce619ac3a783d11e664a34986826d245d02764aa86711e8a19cc014891907a23ccc4d8899280ff00a43a789550b464e643388f4507ba3b4401883d11e6500c620d804d09a900b64aa805b003200b403f804b0c2a00a40188ed124ca3c4404e8f451e321eac78a94d1106102767939378806300a42d5895507ba3d14793866d00620f4c7994031883616f43fe8ed30be500b600c805b0ab200c404e8ed1005a3cd42b483e70bf6212c45a80f6805b25543fe845b08be158c0248077005a4864799409d813a0f747a2409d92aa027479a939b0ffa116c2b2856307a63ba46e38f3281ef4ae47a293951e3102762ac80250a2100c600c805b006201fe2b484f88063255420d8f33005b0f4404e4019805a006402d85590aaa155c0188e3d1c7e389c22a8e1914f202a45fb8537031a082c0e64031803200c477f802d00b600a42ac85550aae01fc0a98f3f033e2fcc5fd8bf917e211542298405081e3cd47a383ed0b464e643a4871b01ed054e03f801900623bfc016805b0ab2054c2b2856302c606740ca8e171dfe2fc409e8d5e833b54a47128bf3026e2d0a0cac5590aaa06740548bf317f206545fa419d8ab2155453d8a7714ea065624981951ec63cf20b1c5590aaa14cc5fc8e291c3611540548a7a82a701fc00c80311dfe15542ab8bfb1c8e054c24684731e7a51dc43e888709da13ac09a931882a700a401880191dfe016c5fd819d1fca3cb203fc01900623bfc016805b0ab2155403f815302c6391c7158e1d0a7638d40cac02909263cf434784fb0ad23d1c2d193c91322136403941638aaa14dc2a08b491c6604e46b241538ab215540a985650ac614dc2a08e291c66108421184931e723cf20a9c0290ab215547238e2b1c3a14ec20d8421077615a47a38b4b105e168c0bb88f123e23ca203fc031005a016c2ac8f3f00fe054c715841b1e6a101470e415380623cfc016801900b615642aa820b039a0634714841b1c36045e2028f3480ff00c479f802d0032016c01485590aaa01fc1a6820b039a07d40c68e2908a6386c386840f1e8d01fe00c94a1005215642aa8e471c563cc40c685ab0a0e2692018c02d003200a42ac85550aae16a4018807f0a2a045c0a98e471c5638fc798818d134a26440e683bb24fd054e01894a1041607340c680290b5215542ab8e3d0746400c82f91c4822f00c428a94a1005215542ab83b7022e082c0e6818d1c7a400c2674117876e00c428a94a1005216a42aa85570746391c5498e3e80ff006401484271e1200a42d4937d1dae400c03f40318062016a074c49b00a500c601485a926fa15542ab84270746217c801848d002200c40748ecf1e123c1c08b8efb0d2250e416f8129a6c2468471e41178ab2155408b93ab0766)) (q (ReplayFast.packedGroup 6 0x4cfa055c0730492012405583db015601cc009814fa9861e6c1c981ef0c8a4abc4b78285102e1c1a055c0730bca092419d8e0900e6012c009896d0f364d4437f86f9067601cc2f2804b0026530c124804903164884859923500da00340079407015619b476a8d97228a436c975905b0362053c08481b51ede3e147db8fc51f0e16dc17241b580d2019c59c41b18e8e40620a7c2492172053c15d955513b502ae124867d0c7e02ac0d1cbc70039062e2f2824923f9053e57a8bb5026a330a059c14f03162b12039c1b506761e6c9a8824900e60b1c05993b51bf2241a059c249002606d403982c70f3601240db80b303460e1c981922126a2060c0df935308c6393412480491c8a0b0482683ff026a276a0d1d2210f360a840d191a5003902ce12492210532461c0d89213034616ac52b91590a8a02cc0dfcd690582290a0dbc33b10860a640f24073836a0924910879b26a201242ae86f90dfe42cc4e292350b42158457d8787001a0044a0381b9036e5364039943f090e02b415e8e371836041a0dcc2b3051a488a0dbc24900920c0422f836a836b0924024879b29ae0e4c1c6819f03de488414681b50aba16842b0898306d60c020dac24900920b1c05982670601068e9098391041a118a009c0130f36068c14d838c8347092461240138346092431786292102191433482c7164e0cec00941a3a1fa116a0cfd4d72552118a009c6dd27ca259c00992750d221b820ced3b7030506563928631265251e43ab409ba60e026a0c9c7250cf5051e563840d181e302c0c981951806012c4fd8bf108822b1c0328205003a47440ce84df180e1c945ce87cf102a47645db814712c22f6a0cec04b13f62fc40ca8c0308822b1c0328205003a47443e78865102a47648398bb717b624144b08c07173a0cfc565419597e22b1c3cc845325ca190c0f681ef115e3aec2f284df180e1b6c304823a8327303c6058c0d0422064c60888dd180a2b1c2728bf08327484c1b09593173a1e2c00e836f179a2f9c78b856d0e26145421b8193245a1a7c3548891180a2f6c2998325059a30242609345180e20fc420861f106a230c56385cd02b22fbc3324193ab262e742b6843706de2f9c38987a10f16007447488df11ce1f5441d88c317e2174c8eb8665176e18dc31c8c030cce54a4563839713f5062e09b813d1611053e09b8139179504fe2e8811180923e6a05ec299149e0a7491a87970cf2539414e8797246a19e432195d10c7e4d8ca6188a9029e10dc0258323017a4e942a1962b048e0b1c5f287030ace4b7422e8183173632046258c8d18fa0da409e8c9104d216ac088836f267604fa05ec0bd0f2e48d414e8b3e830b10d48a98ed882ef013c11e810d0869058e36e949a82a7126c810415184c230c2094c79702aa04a402b877f24d9053e88c8797029e308c841414f8096076c9d24007800e2e820a6d13907ba3f0a098cf71201e0f4c7b941298bca1c943cb81550e0e26dc3b340218b8a0efc23b802082434cacb02952f2bd9045e025879f08b90236392804b011a249a087c8db207e2cc2086c78711e24dc2084d0cb1f45041e7bc83d3207103fe5028aa915650296b1f8ab2805b1e846ee8adb014a3c5c299802c814b029490983610096316462e861d0f162b6c5ca820118aa1b4466780a3299a313a052cadb04222374016cc5109ca312a00dc7530e8a1d440528e95005a513c35b82990d221d3407f8ef51322261436e8377237a0b8400d814d0022048412780b11c2e087ca4492bb14bd029605280ff86ee4e4a052c0ff014a1af443340a5814a1a443628377288e1b4a07fd1a106ee46f207dcb411c42138470c401b8ea61d3434882e1275e006a052c69106ee0b8400880a481ef167460a40f39dc2090a00dc01b07f614242bf814e81d30b1c5884007800e03ea06fc007127102fe00388a4816f001c06f409b800e1fda049c74d0e8a1e1a037c759030a01ba046c04d04e9021e9438ae480df026c1bf405b9d6e3bd2029cb4504a9011e08380cf217500de7c183c280670f34489402b8616526a014c59d22a9006687b8274800f001c00c802900564dac799402b803202fc4aa802b17c23b42015c0bf00663d1400c8029053200d42de859d005605d44aa85590aaa155c9098b7b16ce2e0c20d8421077a144c47884731da620ba019c02b02ea02fc4aa80290ab20f742d5803700663cd420d8b42806f00a401588b71e7a1a3c0ba855710ba222c27684f1091a00da019c45100663c5201bc6e90d8900ce147801880570064014802b26d63bfa015c02b003206e40198028805700642618029005600ce4408955152e0062015c02b003200cc0148559038a18cc9c084ff016e3cf44aa8f3f0846123c07b8e848057001c0988028800f00ac05f8007003200a479e89551e8a0f449d0884f10b600dc25184891e6a11441478f14806f02fc01480071e7a006479f80371da203a477f8033270100de05f895500563d141e893a1109e216c00c8093000e3cf407e8ea3006e3bfc02380f2806f02fc0158f4507a24e84428888b0052155c24d84ed02ee3104794402ba57202fc0038029021200ac2468f3d1da212ac0298efe805700ac014859d017e001c00c85571e7a3b44021803710aa214442787c11116216c049805b00de021c77f807102ea092427886e924f1021e08f87611ab5) (q (ReplayFast.packedGroup 6 0x6ee0dd8154868b182c3078ed4866f395454182bf1a050c660ac80b685cb1adc4cd42ad8c865262128c79b12be4cec77a83531e49043620e810c83a3534c323864b0acd06de32286410c861c9caed419786de0dec5ec40cba42601b42324099a8f64dc404c91db03f903260a38085078209a205cc6450c86552a05ad163135501b60008552805b1e7c392835f261a19e2000c04b041a4edca4081d100020a6405d80b9051e03d49098843162e00b4036937702c20ce4913925680db4edc05d85c0805b000410682992426012c9db81d101ea02ec58b884329021704000829924260c949db820d017602e48598843051e02d4a4085ab26ee05848ad868f244e2d5c1eb871680030c9402593b703a252041068319236e5364a6391b9163e115406580c924261e84707833706c200040cb85ab23fe4bb490f913f036e3c5c16384a3211600dc0c14001841a0c9458f831908aa4edc8db80cb000200b49f3886c805b00041068325163e0c6422a804b276e0744a6391b9236e032419b934b0f42032c00e806d074e00b4128910b280e2db425742518192032c1218b6d2bb6183490c8f9123da3f2c861896b2409090e96583dd00f501b61068325163e0c6422a804b276e004c15684752606060a000c20d064a2c7c18c845500964edc0e894c7237246dc06483372696383c3d09481000200740368073058e2404a0192cb04b601ea039cc4b19122b846468b9b18d653cc10082e480db00741068325163e0c6422a804b276e0744a6391b9236e032419b92290bea442c0398b6d110a2b82000c20d064a2c7c18c845500964edc0e894c7237246dc0648337269652040008afb245217d4885855d0b4201b476a8a710b223c5c12884ca8003012c9db81d1000208341928b1f0632115402593b703a2531c8dc91b701920cdc3d080cb29024fac19e82c725b2090c48081b7061615f4a0191fd214627f47d9433da20a31f219bd48100960cfc82095d922b6487c34691ff07125792192c04900ee3b6a18cc1c304da042a186c5cf03f631e4100813505cb1e2c30e9294803f1c4c475801e83e72b6c5718aed15ba2aec56f8529059a07cc55642c98c3a1e2c35282e511b2197c3b582c885cb1a943b8876d1bf6515a164d2110e6d0ab602588a107024a7c92d92f8854f228494f429595d20a2664484e919710a166188b27086509ae00e8267a76e429212ac5a10b7a0412129c6610fae03b2123c59b02090916059933684831b0c91d8e10847b0bcc1788e108377020496841b3836606ec0fe409d8a66027201fd11b007e37dc571421d8b0a15fc082420b80923eaa0f2cd671496332c6ca8d911626030c8c487d7072d078e774810483bb4bcc98f4037884600da0e6c0f3058d072665b8cac838b2f5c09b8b18837f2c94643412b8da23552082c5f30e4a17b2067d15108762da421e89e88157080c74540818c8a1c9404085a100a64edc88640538c8a1e5c05587250bbe17940298105205e033c36e8ef51b2e269c30792af237e26cc19b41058156177c39286451daa476419d91f50c1e02ac2ef85e50c8a3b544788625079a0a9c3cb823b06b1014e32287970156012c0828ed50bbe1c940df91f50c1e265434986f91b2e53542f288f102561bfc02491d924ee152c1e7808508da029c0e280131f32408c9798052838b31bc6528c57174259146314199833209120dfc33b020b02ac2f283cd0f2e191406786dd00b63bd44d3868d0d8d033e05585e50bbe1c9432291f512de0be4142927481571e5c3229293020a1e5c949847b01561e5c94986fd068902ae3cb92930b0a1b6423e8793015619146cf81db0096033c83991d911ee0cfc2a682970a0243ba055c797009616142be92930f26076c3228d9f019e41cc8ec88f725c6246c19f829525de0a5c0f685c9226e06fc13d80ab163506fe8239327190e272c49a41058c52033c6cf87970c5e04120dad34123423d8c3118b211b1e05720d8d3b72061062e04790d082ef562c9fd414f8d8638140428e1082871aa4708412981520072081d47d0039033e24b8be4802701cc12480131a824cec4af836f0285004e03982c70026092406782ad251d033e00980cf0c9601cc163824922e61e6c05592130722482c0f784650865033e055824900e60b1c009824123c21e6c067921324161192067c24900e6004c16382ad048102ae05580730f36004c32186790536257a055c0730f36004c3218679058e09241488d6b251d00a637a8609005101ce039801304921e6c05581ef041208440678465028a17942ef8671017a040c19d86f9070e535476a8d9711e23cec2a68129083648841274129886a437c88182a08207033c03980ab0422119433885df0bca0514009824900921e6c081814f21b2493c12186dd002a05da081c24900924edc09440cf815607bc00982490f363d442ae85a11fae17c2055c07300260924024879b23c602ac8f08f5104920c042d0922106d502ae3cd83930df20e44009935106f630ac05584532986190c2f280bd1daa23c42a693b72166093c007810c81571e6c1c9839106f630ac1b7935100e60924232856b01562bec76a40ab84921574885801d0e5214cc280926326ca021491a8fdc80e7004c1248049019e083491a81028027004c3cd824900e6530c05582c70cf24a4c120863f1a824cec2d589ab0ace) (ReplayFast.packedGroup 6 0x3f34032822284ff1c94618827e83ef42cc007800d0e4a48d41d085a12442271495c81e30df21e5c2ef83cd05420d141458995072e07dc33686432932243c1c881eb03da5794269883714b1078e1d081e30b421c941828985079a23120f1c6bb0b760874859800f0e4a48d402a85a10ce219d415081e305160d541c8838f06810e863228053070219d42d0905324450e669358725060a1e4431890b30b4248d4007898503c6414c150871d03724baa1cbc6f91b2d0e061e6895c86ff16f44c0437d93ce112c5c342fb9c724d1c797878485934aa411842b1817600720d9c1b31bf1091e2de82468463012c9ad41718562003481a4115a5520b2419d8211266a012460d832324260dbc1b087a1206e3c5c8cb8515086e06544ff8115014e05c40ba8df504620b0409a8c1f0c3a43147ce4115893a124c17d81c50c3a1cf44748863082602a45ca811505823e5c7c78a471f3d0bee09e813915862b0456b8b3b059a239441682fa8593306c954832324260dbc1b082110f4240dc8cb8437032a27fc1bf837d027a04e45618ad715aa47541648ac10ba20ce455d437f8646029c0b88231026a551460f8be9059247542e88bdd067237d2118cbcf1aa208c46c4437d853e07142738abf160e0d6e1018231815208c21a9d3d30159072687c8481220102ee1a4920f0a2a3c5c1a48515017607220c6c33501b902ee0c68209286202ec1bc89288697000474b434986a60d6c48a8349175a14741a58ba486930d4c1ad85290a3e0d24658435386b6149c5d0852919490d261ad891506920d2e55d84f306a60d2a1a4c35b122a14a457684f30692137c646435b86b6542428a8b810a4a327c57395630e360dec424436d89d203721adc35b15762e842728b9a86b756ec5d3435389be2e6a1a5cba3013a2e921a4ccb1013a32aa188c6d70b7616e404940bb81760d5a186c6f101b90b9633b826685c71e3c17242af85c60aba14ac3d508b1011e21b804684ff1c9413f41f78eee0d2a0fac43d052907060fa81f68037006ca3840cd894a070205cc04b017102b605680cc83bf161c0ef416d82da1e1a157c2af202d0a5628f83e084d716745bc424ba71a06f211cc29b071507f67598c8683f707b40fc8c9c839735ac6f98296836b08042948135003d06ae4e880a91575037614f8cb501ba065451140dd81ba06ac0da930917562bac65e8cb50422322c9f681cb197252ec64c8323088e077629480ea839732d43298096836b383c65a41aba06e32d20b5d0ef052d039e3ac86b506b5025e90992a900e70e1c1c48001010601cc1bc81cb29ea06ac0b580e7012e14540da856b15cd06ae57595b31755039e03981fb06f253d40e5882906f60dbc1b0800101060c8c0b58097036a27445768abb15be038c0739507035506d609a85e682d713a456d40738002077403981b502d507ee1c3838906c217d40008083064604b450190e70ada23748e2843710524a2c0e586ef15d62bb41648ada839720a470181fb026a07f2039ca031e2e15b41bc837b06de0d040008083070e0e242fa90e70a6645fc22f823900e6092c76481cb04f5092e00085f507120e1c1b7837b06f215b478b824b0682077400e807319460f4c299904904723b240e5424b810600e422f92690d020d4c039801c83bb000404183870bea07747bf8f9b140600e42b68379012e117c34080d91999077614a81b583fa00041b7837b06f2380c35781fb029e08040da81dd144507f657585cf15c107760fd82031c0606d4645830d13f906d60fd8e030b9e54c486e824b013a32120b5cae914420194644412783ba4c6c625409786820e1c1c4800106f20dbc093809710ce20bc0da8f16824f17d42b68fcf2c0a280c9959159058e05ac76491a1086221d409381fc812f0d04000838706de09acb0284632656108c1de8c23262237fc0b58ec9056a11dc04b8fec84d710dc2fa83411f360e1c000832306f20dec1b783611e2e14cc00e845f04722ad40ea8ec90d4a0b247ec94f10dae25fc163423987120dec1b790df052e43846b587750b920c4468a9146833f2d64037c06f1681044643683a504f501be95480010f4204445aa806f16b60d245af878b26a2484c0a3836f1616479c4958b2e82231e8408891c5028d04469548211033e27741b6806f16b60d245af878b003a479c909826706de117c11c8ae3010600fc2e988bb02222bdc2fa93b7052e0cec8b9898084730d2499a83390471067e037826b08aa1e84000819e84d709ac1b6c06f16b6112c4ee81958f420004a6b40f188ca099a037c0f106f603c4585879f25de4bc40f5814700de0d8c597930f0e3a4ff42c78631242a1a442d5898516f2268a037d2f101e218c400e80c9212a488401e819528d601ba078c0f124262d62078cb5f16161e7c02589dd003a2d648ec821115ee030c1b6837d266a2b8c041803f06fe1aa45aa91c50ada4b944488147086e2d4c58e91e701e10dfe00e8f9e86fb0db45ac8b5f1616012c5ae86a506fa47741b7823886fb0074041803f1f3d0db65ac8211003a2d046c094bb0422012c2b692e506da1bfc599436d90da227448d86d729810dae1d7914083a700740d081d3028d0d7e39f909a86b3064c31492e1167a0cfc3c9407f883601fc22d42318c3a08c21a9c42303050d1e2318346869b4cac321854d0f3e0f7a1a3d15904cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1e407c810107620e74954904f0d02170203bd0b505ea0ba480d4031862e01b407c804900f20a3403b94810426487c34780310b561a2c13695d922b60c6c36b944101fa040413984cd09a231940504273915a185a018d48104261b0c25186d7009201dc03c826d0b56487c34592a9209e1534289932b006241a2109d34d0091055e7f98213079a09cc0ab421382ae084c139cbed22c201fc872421382ae084c8058f0f0536032a0abc34f20c218140ab85a72465055e164827302ad0b260d7834e84e73c5c23241438272050a0f2cd91075a079211dc1270fc907de47984bb0229049e000833b05c20b541648127237623cc25d8115242607da093c001067e0b8416a82c90f36484c1c881ed024e0c442d090b303ee2bec008910b022a08ec7f34127a4260004139833f0592049c7c7801318ad0c461758f1c85c327143f242d584161f92164c92d244106ae04281aa8567248c15942ad8ef257aa142d5d3026e04e45e8424182ea06c2105c6ff1426078c137911483fb16741888104839307248f78a6482e73eec0b9903c8173118405c41f58dba493a0d6c99d1da5016e338866d0f221c9402d805329aa4ae40b3d24f21b10456003843f24ee021408a8007014e059c06d8c191b0604d40d681b11d1e0c9c64f8dc318b6562471a8221015a145c032844b11ad06b609a833f035a327a08aca9b000f49dc0038115021d001e9549213067e021481b80db000e2a8450d801303e9001e19d833f0646021481b80a701b606b46528c5103ea0dbc00341f5805a409c30e810e835b004c0fe40db823e06b40fa81df01b62a740098b73183602140fec063025d07d60fa8ead206e3a920fac1f52b263a920fac72b035a12143618085183638420d6ce0f1d49047eaa08b7281b7000474b8b731c6e036c08f81df00d2000456885f50415047e000934d0591036e5b98d851d1e0cd40ef934d1d5502ee88b8d5320d500b601681db21d500b606d90eb0b4a18a431880bb0e4a0cfc3cf81f5069a06b401c80db21d602ec042814b023e0cfc3cf81f50c8600b42d284b883eb116c16c848b04cd036e0d68039017643ac392804b1d76476410880da835b06b487580bb03e2099c87580bb0e4a4b842b6908c83e31c941ac41ad81760cfc87e93b721d619cc318866b261a1702059c0b32512384205dc0bb1849036e6fc868101ca036a0d5cfdb0282384205dc0bb04220a6c97740bb984a06ac31881f1035a0c8c0ed81f5058e02ea0fac1f508b60a446b5928f02a20cecb0240bb8176321a0fac0f303e30f3487541ad835619dc1e682d9035619dc21b864325c106ae02590ea834307f40258bbc82ff1cac120417d86d2115a0b3c4832815048e274819e821f048c7309593021d048e6478e17024601a40cf4123821e01243cd801d26a2048c0428f7481e7059c33d862f25c21dec322817d02fe076c07941678cf618bc0b3885f001a0ab4970416782ce170c9704167858e01240aa867b0c5e18c44b3865302ce1e5c48484291d1a486449993bf00c1059e33d804902aa18bc314896706821e7c97081671362190ca4c95ff2b16003400a83d682ff06849db817f0c8a4b820bfc04902aa05fc0d583410ada58120d5c67b0c5e24249b993fe83430a7433d417fa7ae05f4024867b00964edc1e58c7d085e30ec50a82911fee10047dd82a501c63fa2079c64312ce012c61880f3001a37e442f83cb18fa10bc62594f3207905f633d862f12ce0b1c3cf8e0701e5013e8f0804e82f73ec41ee9106809f08fc027828482a7068456241318f36390a088c153215102e68ac80b881df0afc1a9409b83e210ac1e4406180c20b6c0a0406183be0b6c024805d00c20124643901d0aa2412c1ec8f7c80c3407402580bd0aa214f450f405d83be15b405e84371e2e145410892e505b605ec025808323b20cec191921306c20174077837b06de018464d819f18da31840a3964518990186909856d086e3c5c28a821103be4b948ec8061013503be2b680bd04224b9440381311b0221ba04dc1df009625cc1bd836f0356026c05482d48137077c0258a2513de2844b22876280c3077c02591d904224b9478b856d086e484c1b0805d010614cc0a0808502220dbc03089730356077c02584e5000e286a030cf6b07ba3f8202ec515142a2b846258b9b29ea25244a58c5f18fe30ec63e820101520e0c0ac80c503ea18f407581ad0136321402e80610fd21fbc3f8817f02fa14cc29a88650fa623a43d180851902323420c80ef11563f8435482950e7905ee0258083042217942ef83cd25ca15b49db80bd0cda3b544788dd321662714006940702f62b844428c7c804f0dec01340bb992a315c5d38fef143e2b9c05d933085b7076c0ef4289a44221b2111c79721c5077e0ef812599663c5c2a081251751077e6508c8909ca2ba2092d21315d20dec0ef8c59026a0dbc63b8cbb0422049451082031c161454b22933309b6319a0efcc59026a32ec0cd80dd029e0ff42708caf013a32a2092c89f06960a2205cc26721620072019c1f70702088c37f8797006619f41c3833b03be0dbc16d80b90249088e392830500961e7c1c38f5103be0dbc64e954b05c1077e39281df06821e7c1ae946083bf1c94024804b0dfe1be43cb85e50066466c33e82d9130a099c00e837b06f20cec00981df249e321c57380bb20e2) (ReplayFast.packedGroup 6 0x3f66ed91d51b49037e06f835101be1e7c3928b3d000a00b4a5d81ed01fa00b4314862f27f60c5438240fd81be1c94002802d04f20dbc01692a90201037e0a480df01fa040c090815124260de40b981891bca298481b813b09ce0ff46ed94f91bbd0626909837902e608049548323206e042c08981591b5e36b46d8878d12560ff46d294f91b5105ce0cb921282a303f4081812114fa36ac7278de102e6054207ec1030242564c0d48a7d1b5603f45fd8159064e044c6f040df8206052406f95931acd040eac483392552040a0a4d34b01fb4b8c08140df9ace048407e8d61148635a46a6829f02e634f40629037040a18e43c68bcb1ada060438980de8243582c5a5958925c6564c0908b08822704d41b180b681fb03f4117929b0226564c93b88fb14fa359c5a588791b5637845fd891702b20c9c05b411381fa35ac13b829704424a6c11781730292359c69e8b091a9a0a7c5e59037061235b40898832829335ac13b8149024105ce9078e0f24ad05260a48a7d1b5637847278151860e2fea0a4d213255240dc1b081970646042c09a81491b5e0c646f24149826a4aa4191921306c204ec00e8969015214a40eb8de2827736c41838de682432d2c09d903724a9044e41e81888203057c92b40fd81fa0cdc81b810281fb3f54b05872b0206564c7079213255204041b0836f06460ce409a80fd021602dc0ac8cd5057e36b2085ca531502290c53091d51505040e726964914f904064fc8bfd057e2ed207ecde314c20afc67240f98062003207ac5870b7e50ba079cb75021d03861f983f50afe4dca063d14f033d02ee1bb8bfe806308340ca803100da0a6458f40af923a067a051c6c108f20b72050c19f026a051a04fc5cf0ba60372038d3b71f4d0116669822d018d0106478850e801b4edc001c003008a010400685bd0b4217c4029810480d700e48904045801a011413790e8808b0034191826500060034020804504ce0a5c0478611295e028c10c82151f1a01ac3ca86c9051e0a3404f81a280d7028c0208611011e000c00685bd04ce24bc1478102808b0524a674041801a000c13392b91f760104874826f138a0544022903d20d605d41268ada8083000c00692b91f760284133832304ae0104618815502f22b62020c267001a4ae47dd82570146449c132906b008202bc03890f902f20a64146900123ee41e4071855f29be01aa057c00d04ca41ac39292b91f76028413380af05320a34800907901c6289a057c323015d028e001800d053608ec123400d801a010e0798193004700b40d7400d8006099c00680230cb60a443ca40238086003489282670046028c01681a304c2062a051c00d000644943ca8023051a43a4ac487e520c9010e14780030f2a0032011c00304ce4a340ef825b1f75003613380430cb6449c0068249224a0284011826d04c23eec83580a320f20a3c80080e3051a484c55740a3858a09f440c40238142099c87480a300463eec071900105320d5c87c817300e226a2011d0e90142099c4ad8023015f24b41c6838b055a3e22051d2a901422aba021c00d00864492038c2f305e244a4070903c80870a6c01690e90142099c0af8239125a0e340f68f890ef20c7411a95d9207a519c894400da24a000c133928d18623eec83582c70b66077c32d8041053a02ba001c267000600340388043224a03cc32d81df04b60a4c4ad8fba8087003400180a104ce02ec051890f0602010a05dc071216e36fc006800304ce40442b680491f76243c643824d0026048483540a3801a0122038c071079a01c4016800d02be4af2038c02d21d2003400180a104ce44941e580f304b2010e9748a14801b099c0f8800d008609b48744043801a000c0118323001a000c0508267125a0e341c58f890ef207b4a44402384ce256c14d827105320a348359127224a40043d59078801b0034137872521d23eec00180a104ce243c0bc960a801b3eec05082670796003401692a9053a40040718a7c801b099c8928fbb0492443c0509127044e0a5480088b106ae1efc038903c8007099c15180bb005a449c001826f04da098489283cb0cb63eec83585950ffd000e00180491f75000e05d802d04ce000c89280f30145000e8878043017600b41ca80a104ce480491a89c5041600340119001207a44a40718045141e23fc126906b02e21c3c86780f50226209c3d787cb011241e4146927d0b6a000a022c20b2252271481e9235200200b489382ef05ee433c87c8171051a011483c40bb8142099c87480bb01fa400407c8fbb04ae038c08090e9245205cc4e841018796285207cc0bb04ce00bc0809201283e03cc07c4101805e43a413382592402449207cc65b03bd02ee8ae82a3221e099c12480f904ca09c483586111f76504c401880f103a040414791e501750406133900101c60b0a07cc0f901fb0a3c14c90d281f3443c15183cb224a16c41248267200203f4131906b2826460445584b701f103f6892910f04ce3eec11380f99012449a07ac2ff06160b3c8674071a21e3eec021890f00e102865bf80a102160a642a980f5239d028e32d825b03bd028619280a10532154a050cb7f04ce4ae4892804904c641ac192912720021eac83c828d0aa5011683585fd011209dc05182670386038c1268045054a443c3ca8a0c80f310f497f403180624ae402490410e12)) (q (ReplayFast.packedGroup 6 0x11c4f34213808e278a106c04713ad07d602389ea83e3011c51241ed808e2ae20f4c047140d077602389f683af011c4e741cd808e27d20e1c047141106d60238a38832f011c5004173808e282a0b1c04708bd05760238460821f011c555410b808e279205cc047017102be3218830811b02bc08740838046540a03ec797134500be0239495011a00bc0788047292a4aa2017c02f008e01f4026808304e2025c085811fa76e0f2a085c047292a4aa40239495011a1192080d3b7236903b69db8fac8187030c000405f83ea017a073c653004e0b6c0428060816b1e5c0119417245e4a4c0b1404b82be009e013804b0046082c58681db06f64bbc81b81eb1ba24ca4150961d0c86190431f80e70b5602d42c888c90d1e3ffc2a44027804e0dec1cc815e8097446402540ab804637440e6404b808605cc02585650449012e90780230532428402593a5265203b4055802305321d7c3ae859d133a4dacac3910c81db008c14c875f2142082c99440ab80460a648508725265101be03792a9067608448ec800d08a64774022801d242608940ed836f06c20db419180ab0576137c07681dd01f33b245dd40ed89d234e2055c32301f202ac2748ab8815703e403c84e9141101e6294807909d229ba03cc201026a007c490933302b60b2c0ae8aa680df0114954833b20b1011600680ed0f3a114c9548211067601147168d61168613842738e271c4a471446e931117e638bc1fe8e28808b03b4954833b23b203e40618097008a01bc01f8e2114e633d410291d10f9e21942708cd32a723862022c0ed25520cec10880f9018601144ed8b09169e01e411292ef03b60dbc5a8836107fe2cd459686a50f1202a4055407981f2030c04180970201011607680c301f2020c04b804502024aa419d8a8114860844061822525de076c1b78a8306c20ffc0da8a60808b03b4954833b23b2003422980c3012e0bfc102810b01ba30ec02280c303b601e2022c7cf102a219427080448217030c07c8083012e018c080d3b71f1d03b607680c3190e359c1988b4a81db076c076833b01f2030c0418097190e29f49488b4a81db030c04b80f9190e29f472780831696018c2708e3f0dce21e47ba882f007211dc0a54079812e03e403c83ff23a22fca03cc09701da025c03c8b4300c631fa07ec10113b5030e08f819724260dbc0e181971e2e145490983610e4a010c8ee80231062190c21b8b0d06a2012c04b810b29fe2f6405480c31b0e06044358de71bca3534596853309ce03f20e1ce0f032d06be856872f215d065e02587250f3e008c22e411f8e4a008c0258791206e1172075c085048a09a2000ce4d2552047c07580db032e0de45fe800106f60dbc19d8a7f1ad2091472a8de32b3236b20cbc0eb114d065690792770d85047e9098e4c81d703ac08f40f18cee03c208fc11f00023a5c118411f81d6025c17280eb08c900c6018846481d703ac0ca811e81d70654724935d17fa3c5c29f8e1f01d639520cad4f91c99064e197832b065906269db90fe82e7008c446408d8096020c39281510046012c041872526c646a401792a9062e0234af7417185b2116c0064151a552008c1114035806a42ca0a4d2b90e4a0f6a09dc20b01021c949bc83da82674c042ad412584c205c2090c9850cfd01e60548078823f047c81b8e54823f39243d0811f26a22ff208fce53032a29fc6b4878906d21a9409980a91c3d02ce36180b281d74aa41918b4d0ada10dc294819514fe08446b4836907fa03ac7298063266a0492062c4171f8e0f447e740c38186031467b40df94b6112c6e64017802e43341e3406d85be27348314047808e01b204bc09700da025c023c0012552083407c8299008d025e04b865301be052408f8121190e017409d4121a426321a08fc097029200b43cf8013023e484c0f1845c823f047c0a8837b024205ca08fc013023e2a0415d8d0082e7047c8844151823e025c0ed8bb5057627e2090c78901be047c85c815106de05cc4ed8a6104020ff4495812082e71e2406f815106de047c85c82bb04062bd467283fd125633eca7c80ac82a3047c53e82bb19f9052608f809701be020c13c92a906de48840aa8c8718624a3c00986cd265504ee04b80df023e42e41bd836f06c2076c50a8c8d18d60374a7a8b9b0406007c1a4801c823f025c06f811f04f252ec146893c823f00b4586810380a60c140f186bb0b420a340f4409781be040c08f809706764aa4643411f81be040c08f8a15057e30ec9718c6b18be04ec93b8b9b15c2312c3108159022504ee06f8103012f025c643410381be004c09d83410276047c1608103148504ee08f82c1255229f208fc0df1912004c18085f525c60b1c6f1813b1ad6052472a811f2552393208fce530f1232242fa82c714fe05441bc8d6917fa47541018dad1256047c5a684e107fa39049888e4882a300b490982a108c6456401a835728de05c42a28d688293057c1bd920d005a0a840f782b5006a51bcb1c413b8276395481b8e4c827729fc06f8c8906024b8c6f1827702762ff44b4801c8277383c726410381be0cec50a830125c62984081836506c62a0c90789f88207037c50a830125c6298453f8a810f1a17442fa89db020629f481b8e0f150627e4352871307fa079c090ca7b29f229da081c18113f2383c1bc86770196441a080c4e114f1) (q (ReplayFast.packedGroup 6 0x194c01382bb059e2f0403784e105b5009e00f831700260a7c57784e100b6332200fc05303b6014c0258027003e0aec0098083178a2f0c1b78abd1766475427080f91761020e013801f0576004c041836f160233c4154811302b2056c6708ec91a4d020e00f802705760ccc1b78083160633cc183811319c6056c7648d2881070dbc0298203004e0aec1b080130d4a1e2402d8d231e2e145400e8867012e02a429984e9084a3a2c59b40798452492202dc36f1d920d045948149058d007e029801f00b6012c138405b8026014c00f834b009607b200fc02700b6014c01183610026007c1b781f5055209b41b992a90682007404b806900f101860fa872b010a1b0c0a1824c803f016c1b08061010604d410084e106de0ab400f85290039020e10984dd01f90186030836f054a4754764820c80c30dbc02d801300c201be9b492a880c31cac100813506c20b0c052801e80b7014c1b7804b02e6004c0e181dd23aa07340eb84e11d92065a029c02706c20de41bd836f03aa014c02d8295057a07a202dc013062a1e24352805b057a0b14389818105ca0ff40f38239021e138406d809d0489016e1708713030208943c486a507fa079c147829d09c202b404e822680a7004c18a878905820aec2c0820319de24ac06d8aff07fa13849b78d2d013a3492013c02700a6077c1bc806080a7009c009804b03b60dbc5cb8abb174e076c0118373173e0b2404b832f088201ba013c01301ba014c013804b25520dbc5738cd109c2272465340278026014c1a0832306c2009c1b7805b15da07c463d8135016e056c7648caa80b7014c1b780270336004c06e805b15be0ff409a84e118ea31cc0a7809d18e1016e00980dd0f121a9402d8361010604d411782b102523a2a041c01301ba016c1b082b1003d016e1008203045d014e00980dd06c20dec1b781d506560c7409a82010636542400f401380a6016c009808325520c6a041c05300b60c5c009831d010604d4191833b0642021c34f808f06c20dec1b781d51fe20caa047c05300b6004c04d408780a6016c0098087011e026e909831a811f014c02d9277010a00e40a590cd00260c7419d832102b20c8c0418201062e0e1c1b78b1706560304166811303021b54165408780a6016c009831d06760c840ac802d0646020c18b808706f60dbc0ea832b0226591428a8f170461021e029805b062e004c18e8083026a05f413481d506c602ec195408380a6016c00981df24ee01865c982bf0591016e910806100a649dc041820b0df2049c1c3805b0b72193c04381f7007203947da868129da026c078408780b6193c04185b900c2049c1c3820b00a64b8c93b9221265e021c073808f022a24943729406811f11cc9ba84be810f49dc997805b0c9e19240308083024e0e1c2dc927706764b8c0cc808f07f60dec1b080530026077c0249221005a021a073c05b0c9e03c202dc0610106049c1c386f904160cec3cd92e324ee48840298ed50c4a039c07b829701b2454c2df805b1d2606640fb8d79038103de030833b0106039c078d221009206fc029816281cf45cc2de82972391020e030833b0f360124910831922e606e4030879b0092488418c833b22e60a5c041861100a6004c0ef9277005a1e0490182e302820214826815d010a00b418c9173011e4b8c90990d106c2021e00e81f305322212041c7031b8a534c36d808680c3020c030879b072607bca7290731e45020e030804924420c62030c05300c21e6c1c981ef056e1e0407b93ac80c3014c2b0405b84a206cc8fd405380a603c400980610106008c33685e529863b54478813b00b6194c0ed80e700ba15348e040838cda04ec95c879705f2059a030c797004619e4a6992a50f2e020c01194c30f2e19e431f89ab0ace004c329806082cf3bd40b340f180260034011809701e200721aec00f21650d665a88c8d00c6098a175c2eb16ad0d5e3a9921285570aac119435580620c94001435383060d3e04b8046818b031404b434d8ca601140618340869713a404b4235888e111411a434582c60d1400143198306025a13ec4df012d02e678b80b8837f243c04b40f1837e0c6421c844706e609f2023c04701e101e6023807881fb011c07e4349808e2aca0fbc04703ed079602381e4800f011c0034347808e3b021a2c04715290456023811485f7011c17d4337808e0df2198c047068d037e02380de865f011c9fb40a5808e029207fc04701fd033e02380ce837f011c0df4145808e0512190c04706410cb602383568657011c61c4325808e19da18ec04715b1075602381d48637011c9414319808e48da01fc047007d0c5e0238ccc862b011c55a4311808e27fa185c04716710c2602391e6860b011c9d24301808e587a17fc047292d0bbe023935285d3011c4f042e5808e27a2170c04714550b7e0238a5085bb011c52142db808e292216ac04714950b3e02389d48597011c50e42c9808e27ba162c04714d90b0e0238a6a855b011c53342a5808e276214ec04714690a5602389f08527011c5144291808e28f2147c047146d09f60238a1884e7011c4ef4271808e27b2136c0471561098e0238a8284af011c4ed424d808e2a7a122c047154908e60238aae846b011c5264231808e287a117c04713a108b60238a5a844f011c5194225808e274a111c047147508860238a44842b) (ReplayFast.packedGroup 6 0x1ec0c340819a2a228c90f407b9a860f2200bc09500ee021425880391bf216ac020814b01ca15bc010802d002e487c8ad868d07f23c5c0c783870162093c051835e80434a942d5803900ee00b403d84b10d6a0204119802113220394a10814b023621cc049897d0175024e2c285c50516024c150402180ee37e403d803900ee029c1e280e50041029e00292a500f61ad42d58081046612c42598095007200b41e48e9d0b8a024c1509085287602e2040c07b0d6a4a940f7816080f7021403bc19509623c5c002819509660d52036d0bf0e5e062202ec657004501567cf872d1f31009601288f480234edc02382f7204100260048047211e0bd481040099ff20154859801104de00b42d08009032200141378afb1daa17d202ac04720420bdc1469094809b011c02692b900ba015403b405d800a013495c80551f7e0a342d0806f14e2297c8a789810b7a09542f882f9275a017441b80a680bb17a4036861308360c7a02ac0050b4209bc1bf85f0809b00bc4364047a76e42ba022c005276e0a649098354808700140234035800a0cc2019c005002617d2013c0050ac1008e9db90ac800b00d402280430066009c00280232442428c00a80970206090a022c01d000a00fc05e8f8e8087010c019803500aa436400292a902e243bc0a293b7003a01140c2804c808b001402a805d006a436401992a902e243bc0218437008a4edc0d3405d806a436402b8005019101560198055004e008c9db952280ab01742e68151000a015402e825d0619017601993b7004e0014011807b01d6428a02ac027006600d401193b72595010e01980050086035c9548170808700d486c403380aa00cc0218035000a020400a805d04fe493c6188437276e2604022405d806a00cc86c4055815e010a026c437018500ce02180af004e0014011820b006619d49db80550d7642cc4e281031dd2003c84e8d79002a151c282804c80ab00cc33a85df0df217941ae80aa8067010c1cd80328087001402181b70182001402181b701ee465402a87df01a20c4c3cf86088087001407b80e10086003caed83f70e460784060404381ee0014900818b002a03e491082c702e2010c21b80050ca621b402e834c81f3510c2bf92b081ef02f401a800502aa06dc0608081029102f60029220816b526c205823e804f009c01ac0050091009e0138035015e0a64909817080bf1e5400a4027804e02f43cb9131004e02f402f92a302a9017e3cb8005041e02d42f2924f00be1b7438386910241009e9db8155004e001494040c390da0112013c043086e4edc002802710da01140c9908e804f00140138014800b4edc002802f0e4a194c43680c2800b1c941a8800481e7060c06140f1809201c2075c081002903a600e908e81cf4aa4018845b0e4a02ba071c437064a128416c40c9a76e06ea043c01d010a04ba03cc7890ba201e43b8876d235a1bca03cc7890cca230445f88d5117a01e203ec03d0e11013624a80f2809700f4037919f0476371201ec6b7007a23ec10f403d807200f4026804b02220864009404d8d621adc03e808701ce1d0c3a986b9241e1e3c2138163132e1e1c76986db01d6038c8da804d16ad021e07387430ea6012c35c920f0f1e03243c38ed3010a03ac134808702f64ad408040c981ce1d3c3a986b10d6e1ae49078991010a09a4074853501920e8c0e440e98096483c14240e78096039c1ab80e909ca359a074c0e706ae2c4a073c6b10d6e039c3c187530d72483c11d90c9067e03a41ab8ba70d621adc0738753047641cc4c687830d72432419f8b27058d03a63a9921306c6039c3a9823b20e61ac435b898d0f061ae4864833f164e03a44e680f1058e31d2078c9c7111221ca074c0e70ea608ec83986b10d6e26343c186b921920cfc59380e881cf1d4c3a191f10f1e0e32025c6b90095038e9f191b480fb26140d6807c8097012c08a40dda05a0a3a03ec02300f90316246817e806f07e401b400580460012057c023015d03060118830817701bcb0e409181220052055c10d24b102960b283708137082c38040518402543201bc051006d00a637d8028811f20941cf82f7129d021e569844b0621020e9df935d1bf101d69db831880df43f4015c02b005a0a6c3f24053837a025a015c5a700a6025c03a802b004600b4037805b02be00c49b38ab7023d01d601180470092008c2fa802b005a025c00a815f064a00c490d8303049603148f095d7135900ae2d39605010e020c011802d063e00ac02d8f8b046e10b4964807523564ea40bb869b0c0a00c4937916c80570124015891e810f008c1a74083848e5812037c21d004600b40af890280b700bc13a40538046011a015c0230061009e0118b0c803f038c7fa4015803e009c016801500a6484c08b401580b6007c909831b00b6007c909802b0029016e013801f0026078a029c01f2426005418d802b857a0aec11c4027802a007c01382bf057609e40ef4027803e009c90982790635009e00a82bd003e484c13c8238802b014c013801f0026005401582c6802b014c00f8013002a00ae0f18278802b014c0118027003e37443cf81db25de09e441880ab03d600ac31f8015060a5792029c027003e484c9b7828e804f310c909801f80a6009c00f836f1891014e1a180270026007c56d8c5700de09f46294027803e004c1b78317053e)))) (q (q (ReplayFast.packedGroup 6 0x94a044c6e90285020617a83aa80f300fc154818c80ab085410887a1232e3dec21b903704e2001c0fa819f018618743c5808100aa042c03c81d7199e26f413988e71186095c2e7865f0c760234112408180aa042c03c81d70a42026202ac21500f20224138805505d20c4404280070189015602a84370a664d5202ac03f042a022413880550422001c3d081f507220e4c1b78339054a47541064055811209c410a8081045e005403c81d706d2030c00381f50666542402a4081810202661388089a06e0852040c08125c60a92040c25700f2075c0cf85290186187404c82150f160a8c27991cb04ee022404e853304260ae46b5827301020daa044c07903ae0d9c29480c3155a23a4431878b0c3a472c12b82e92ab2104404485ff119e20443d883eb082a4edc090409980f2075c061819f019e1874294808d8c9e0364061878b00f2075c6b58d4904ee472c1524079842a001c92982e903ea138c12b40558d4a01e201fc03f00aa001c14f8111016100fe01f8055000e0a7c0468d731ac5023602a94f9011a0074050408d8132187402a806f000e0a7c3c4808d2426008c707836106de025c051820306b602a409540a380aa001c14f84e9157d028602a903700de0264003829f00461874091810e813301540038099053d00fe02a9037007e0284003848d0d8602149db8a708143383c02a403f80aa3c5c9098007206e12343618e0f299200fa04cd03700a213a458c408d80aa001c167829f09d20b72043c281029101ee010826680ab0154191807b02be365203dc07b17a235d405782d50bee0d6c66592e31aad01ee23f805580aa02640244055810e023404c8d67015e315c2e982d5058201ec0158f9d04ce00d47cd80c9041603ec025833b0476047c6ca816b070e193c3128f6500a902666b38087067e41645894087810e01c4046c2d51ace01945894087a63a021c1a382fb17bd021e01781b100e205d4589407b80f6088409382dc80f7112c93d404b86f6012a01fd037000e003c24692a924260d841b7803f010e01ec18880c505bd01ee81b8007001e4aa4909848d06de0d8401f808706460b040d5833900f648ec58c8bd71aba352c0ac8137016d01ee81b800f0f1a0d84191848d1c2201ec04686cf0de6234446988bd014202640e240a1960e04dc5e440998e2602fc32a8736811b56f45824087891a1a9c7088311027a03bc09c82c115762b0c56b95890cc501ee2469037001e173c059403f8646003c2468145018a07b47098b9118660b0405b81ab02b20ce46eb400f891a028a003c2110f420e4c19f8013009200fc03d8007242600b414c80e1276e003c300407ba76e15b4108912301a2382c9ae803f005a054400987a1206e01ec07e80fb0df208ec14c814f061e0264052841d02d23ef40b6407b842203440e891231c1601240168151002640dc03d802310da0b1c08b407b8ada1e84877933d0af20ad405a403f8092054400982110f4240dc01f9213010e4d7470580d1224615b41b781cb086e0e147c0947f00f604bc58b92690846260203dc14706120234050807b044234fc8c88cc4811b4a2c9ae8ebe810f1ecc046808682a308448f1414fa76e428a0a5c26f0191052602282a0828b1fe414f41438baa04a207fd1af056502ee1f6845a817302bc05d83270171017615f80ff05aa0174193822c80bb0c2c0eb827126660a9202cc0030cb642ac32e805c80a32d4472885890286394413180011e2e15b428a8437028a32341ac8149067635b46d88159126e340c70792e31802379c02887e300b105260a18e511e2e14540a28359191a000404b8e57027f032409f41459ca20ce419f8e0f1b6235b472b8c0124260dbc6f38059059a110c3f64143a55239420a0cd6b006904ee04b8042822313a400040e1a76e2dd2051c1111c22031405180e1006103be0778310809f008402741338c3a008a094c09f023500160028da0824f001411a4121800a0d12000c0050001047e00281e4800f00140034115800a045206dc00501b5046e00281de8233001419b4117800a0cf2065c0050195037e00280de80e700140394113800a0a9a088c0051835043e00293ea819f0014067410d800a2282081c00506e9040600289fc81fb00142ae40fb800a442a07cc0052579026e002809a81ef001432840eb800a565a072c0052a790386002945a81af001417f40d1800a0bba064c0050be9030e00282e48183001457f40bd800a2e3205dc0051b9902e60028b868163001458a40af800a3642055c0051a69029e00281b4814700146cc4093800a34ba045c005185d0206002816280f700146bb4077800a2e3a01ec0051a6d00c60028eca80430014018400f805a0b5c851802d001e00f43a9874b05424cf4a6885390265003e0168023002e082c436800f06f20082007c0770a9a06942b192e726ee1bdc007937080ef00141058077058e0cf203bc0050a0213ec28185c71eba0d4c2b18565055d008600282a127464cf40e78352802f0cb403b954f004200f400b80950b562fac105802d00f61b14259831913022dd4040808b01f502060028beb0416005c2d58021007a01ec36284b306a501ee03b80210d6a0212010c017254a00e403b808509620cfc78b921f02961a2c08c95ec802f00849528017067e1b5a00bc095004201dc0428039029604640408df9002e) (ReplayFast.packedGroup 6 0x11410d8005007a185a008c349057e0392007c007012e003c01f802f000a004412a90e5020e0bc41434011800e025c0378045005e09d402983190eca0072003c06f001e002410d8045005e0044105886d00ce074c00f80090436003c002915b2bd2001c3378e64800f00bc0078045043600240088261041621b403780052bd2456c0008059006e001c05192e70ac6010a008c02f000a453c008821d04aa03ac0898981241e09ac0a94011a29e21b4037805c801f002410d802f000a0a340fe801b001e025c18c80ab012200640088093206e185a008c75307124b9a007c03f000a00240fe806f005e21b4033800f000a00240fe802f10da42ac8a78b4f0de2423a007c37b06720dbc6d14009a76e00241378011012e003c01f802f0196023a004c011007e003c9db8097005e0014004825521ca08f41434009805e025c037800500e640ec5ab803100110046007803f00224edc84a400fa76e011c1378033012e0a3401f806f008a00bc029831901560dec1bc8041001d011e9db8033005e001401a825501ce06fa01ac28d005e09d418c92c9156e0dbc6e74033807e0dec9db804700de0014026806728a1004e81b800280130bdc0d84007814e20e40504005800a0024952800900aa00140098033041600bc8a78007169500ce002801300660b1c0039073009e00d202ec067033d01560048005002601549db80fd01f616742c885bd2572260202ac005002600bc1444009801200149148033058e534c6e2879b24ee37e4936400980de0154033800518fa001401f92210026002403182c7024a3fe2004c03f000a004c004870880ab0014009805500ba01244e2828880bb015401c800524021c2202ac03f000a004c910804c803f40dc0214005803e00144e292a900a9007e00f806f00ce001404b802f00c6031a002c33f0009015600f813a800b007c02d807d0e12539402a805d012a21c40028ffb1e1a1e6421f400580ba007c02d94e50e12086c04b86b3000a010c04180ae80bb007c0378067012e00bc0634005803e025c05880050165015604b92c91596010a025c02f0305007e19f801e808312fc01ec07f003b090c00e4029805e14aa00fc029005e011400f93b702ae03a200fc02f0052007c38488810a55007e014802f00e2011404683dd00aa007c8484029a66a24b40f78029051a02d404c802729c900a6496836f266a07fc02581a9007e564c017828d0436086401e93b70bc609946e080610dea00a409692311bf202145bb938108ee01049e2805d017100a601f892d06de00f41329593035200bc146821b1b82018404d93b70052042417381068053564c01f81a9125a00bc146821b007a09946e0829900c2178c9db806f01ce297c0d180ad0051018603b93b706de1e6c0378acf1c864eb417c8f3b0c2601846fc80a52709018604093b7020e4f7ca04403d805e00f48398ef70339003e00a833f001e02dc15f8e11060201840f6400f801e036a01ec05b007900ae043802a816f0a8c07740b581fe00aa059c14100550016002802a802b0a8c00a40b1855600aa057c2a303b102b6151810281571e5401540a981aa00aa053c2970055028e15180f681230a8c04840a1856e00aa04ec2830055026615a802a811702f409a808a812700840de406980d200ca03dd2a9004101ce5ab903b0e5e0532033c0970002010c01190370141019600981288017002c00e400d8042038c006406384164edc4e280a2807b0b1c019c033000e00f2019c04900c6019c04b803300ca08c2019c097002604a401981a10131019e0d0807a80c72b9c909903715da015408d837906de2aec56f835b033d00f69098073255100ae01e934b005500f601e80b100560dbc4968d312ac22bf2015c0630056024c01e80b1160602745808afd25520ce4033409d800e2bf2049d03715f9019e01f91d515e100ae0338093005634e427480508057019c0498063007a02c481b802b1a620b441bd8cdf241e00fc0a482cd177e09dc68983632692097a049c03d0162001c47d8d3280cf019c395803d0162024c104904f266a0272049c06701262efa04ec03d01620ce4a47409380c6019c049828f06b63422033c063013a001c055878900cd02760318007013a088c7078bc306b6343204ec78b00c6019e01e80b11c1e4aa401f833923aa0a4c5d8820507fa24ac2708cdd015a027466d406380c633c457984e919c9018e0038cec807b092401e8007015d00f601e8249002a02ac6989037016634042e98e0f00cd00f6059803d00c6092400a806f0046187405a903701b900f63748249002a04fc0498249002a00f43748049019200040448f9a807b0924059806f007a0054099403da06e00f42e886e90492005402480a880c7029c03180c0816b0a440318b02816734240038d0d05fa067a058cc43009240dc623811b002a30f430e93b7004603e44368c3a815f005402140a981923e6a052d3ad06f61e6c0988acf0b16184c05d94270a9a12d4485811480134edc00440a3801200fa050c61d00a102360bc824080f316ec0fd80f480ef046419380de806300fc018833306520cd402a815f28ba2cac03b9199057e2c0a018c15f007e00c40f68b91057e0c9c03c8d392332375a001c0970042035c001406784462f0c69c8067011901a6033806900a90236224808c813300847e7408d8c3a)) (q (ReplayFast.packedGroup 4 0x40378149000e00e403c820722d50026000803f00de052410d8045005e001c01c80050022220400b80952bb21b0c8ad805b0962002402580f306320144011861b211e00643998998803303b40c48feb004a425a008c011012e01bc0008051000e086c34a92ab035e4252008d3b700320984037802f000221b402980730022029c909845a80230014909801117150066000803f005e4edc007cb5720760bcc014400180020064017802700ea0064013800704364ed40178001001e2204847827b21561bc400292a91c9d00660008005005e0064007801b276e052c03d81be80370064007802f000201d200cc007000a005c0fe805a801f0a6c01f802f000200149db898100ce51448574001800e0014000800f04364ed41468255006a02ac01d8c36801f00140008097005e095400793b71e2e024a007c00504aa016c10d802f0002001c01c81c7019a4aac007805280270a340554001800e00e4000805725924c0c2e4804504364ed414680ab21ee2adc61b811d00d6373cac580d307e24b5a000c005005e095402d8013276e01bc436800100b23c5c0104013800a095410d802f00de001c01c81c7019a4aac436800100b2003e01b83870d01001e9db8006801330dc964809d07ad001e0038013000e00bc004800f04160c64029809700de) (q (ReplayFast.packedGroup 3 0x21b2003c005000203240038097001601bc011800d00da007c028400d80020014003806f0011002e0038097000a0004064922121560004003829b00ce0014080400980ce0402003c001000e00340229221005a00bc00280c910da0534403803f00122d5c81d82ed002a00ac25e800a801b00040039221005e002401f802d000a0324175822b009a049400a80a7005602a442986c88013001400080c9005e4884146818300be21b2003c005000203240178217002a00fc910800f0026012a000c001206e0032000c005000200bc01f8009276e09540a58113000e05bc04b90e522920a1a003c00504360024082814b021a) (ReplayFast.packedGroup 2 0x600040048097000a0324024806905a5000e00480012442001c9098002800f000401f9221000e16ac004809700ca096c12c80f1002e012400280c9058e022404f828d06f21d9c04592048013000400280c9001248848554009800201bc0028009000a0004910802f0192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34220 : (runProg 6 (evenMask 217) (s34220,get4 s34220 0) p34220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h34 h44 h48 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R Z6994 u34 34),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4762,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1928,(R Z5156 u100 100),Z1928,Z1928⟩,⟨(R u113 Z2727 113),Z5696,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3703,Z7471,(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),(R Z4866 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2125,(R Z5270 u100 100),Z2125,Z2125⟩,⟨(R Z2911 u88 88),(R Z5816 u102 102),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z397,(R Z3996 u90 90),(R Z7695 u34 34),Z397⟩,⟨Z1343,(R Z4964 u76 76),Z1343,Z1343⟩,⟨Z2329,(R Z5471 u100 100),Z2329,Z2329⟩,⟨Z3115,Z6135,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z621 15),Z4488,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5046 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z5566 u90 90),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R Z6765 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3551,(R (R Z7085 u34 34) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z917,Z4781,Z917,Z917⟩,⟨Z2009,(R Z5179 u48 48),Z2009,Z2009⟩,⟨(R Z2777 u22 22),(R (R Z5759 u100 100) u102 102),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z244,Z3765,(R (R Z7522 u34 34) u88 88),Z244⟩,⟨(R (R u86 Z1126 86) u88 88),Z4888,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2167,Z5295,Z2167,Z2167⟩,⟨Z2972,Z5845,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4088 u76 76) u102 102),(R Z7747 u34 34),(R u65 Z446 65)⟩,⟨(R Z1393 u95 95),(R Z4984 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,Z5493,Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z6411 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,(R (R Z4608 u48 48) u102 102),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5066,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5597,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6807,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R Z7133 u34 34),(R u1 Z91 1)⟩,⟨(R Z965 u81 81),(R Z4814 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2037,Z5216,Z2037,Z2037⟩,⟨(R u127 Z2837 127),(R Z5776 u100 100),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3828,(R Z7566 u88 88),Z300⟩,⟨Z1201,(R Z4908 u76 76),Z1201,Z1201⟩,⟨Z2189,(R Z5419 u90 90),Z2189,Z2189⟩,⟨(R Z3013 u90 90),(R Z5864 u48 48),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z481,Z4168,Z7778,Z481⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5012 u76 76) u100 100) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2387,(R Z5514 u90 90),Z2387,Z2387⟩,⟨Z3208,(R Z6556 u34 34),Z3208,Z3208⟩⟩,⟨⟨Z713,(R Z4696 u48 48),Z713,Z713⟩,⟨(R Z1812 u100 100),Z5099,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z5631,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,(R Z6845 u34 34),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3670,Z7330,Z152⟩,⟨(R u82 Z998 82),(R Z4839 u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2080 u102 102),(R Z5238 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2882,(R (R Z5798 u48 48) u102 102),Z2882,Z2882⟩⟩,⟨⟨Z359,Z3874,Z7630,Z359⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z4927 u76 76) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2252 44),Z5441,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3057 127),(R Z6064 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4396 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5029 u76 76),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5543 u90 90) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3229,Z6671,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z732 15),(R Z4744 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1873,Z5124,Z1873,Z1873⟩,⟨Z2680,(R (R Z5668 u48 48) u100 100),Z2680,Z2680⟩,⟨Z3432,Z6898,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3510,(R Z6999 u34 34),(R u1 Z12 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4766,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1938,(R Z5160 u102 102),Z1938,Z1938⟩,⟨(R u113 Z2738 113),(R Z5702 u48 48),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3727,(R Z7497 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1058 86),(R (R Z4872 u48 48) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2134,(R Z5274 u100 100),Z2134,Z2134⟩,⟨(R u49 Z2932 49),Z5822,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z404 u88 88),Z4020,Z7717,(R Z404 u88 88)⟩,⟨Z1366,(R (R (R Z4969 u76 76) u90 90) u100 100),Z1366,Z1366⟩,⟨Z2340,(R (R Z5477 u48 48) u102 102),Z2340,Z2340⟩,⟨(R Z3121 u108 108),Z6155,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4512,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1645 96),(R (R Z5052 u48 48) u76 76),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2532 113),(R Z5571 u90 90),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z6793 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R Z7094 u88 88),(R u1 Z40 1)⟩,⟨Z938,Z4800,Z938,Z938⟩,⟨Z2019,(R Z5187 u48 48),Z2019,Z2019⟩,⟨(R u86 Z2783 86),(R Z5763 u100 100),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z262,Z3774,(R (R Z7527 u34 34) u88 88),Z262⟩,⟨Z1155,(R Z4894 u48 48),Z1155,Z1155⟩,⟨Z2171,Z5300,Z2171,Z2171⟩,⟨Z2984,(R Z5849 u48 48),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z452 65),(R Z4096 u76 76),(R Z7753 u34 34),(R u65 Z452 65)⟩,⟨Z1398,(R Z4989 u76 76),Z1398,Z1398⟩,⟨Z2368,Z5498,Z2368,Z2368⟩,⟨Z3175,(R Z6455 u34 34),Z3175,Z3175⟩⟩,⟨⟨Z694,(R Z4636 u48 48),Z694,Z694⟩,⟨(R Z1762 u100 100),Z5070,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2575 113),(R Z5612 u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,Z6822,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z7142,(R u65 Z116 65)⟩,⟨Z970,(R Z4820 u90 90),Z970,Z970⟩,⟨Z2046,(R Z5223 u90 90),Z2046,Z2046⟩,⟨(R u127 Z2847 127),(R Z5780 u100 100),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3832,Z7586,(R u79 Z328 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4913 u76 76),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2231,(R Z5425 u90 90),Z2231,Z2231⟩,⟨(R Z3017 u90 90),(R Z5871 u48 48),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z503,(R Z4213 u100 100),Z7831,Z503⟩,⟨Z1469,(R (R Z5016 u76 76) u100 100),Z1469,Z1469⟩,⟨(R Z2396 u102 102),(R Z5519 u90 90),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3214,(R Z6564 u34 34),Z3214,Z3214⟩⟩,⟨⟨Z717,(R Z4720 u48 48),Z717,Z717⟩,⟨Z1817,(R Z5103 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R Z5643 u48 48),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,Z6852,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z161,Z3684,(R Z7354 u34 34),Z161⟩,⟨Z1005,Z4844,Z1005,Z1005⟩,⟨Z2104,Z5245,Z2104,Z2104⟩,⟨Z2886,(R (R Z5803 u48 48) u102 102),Z2886,Z2886⟩⟩,⟨⟨Z372,Z3878,(R Z7645 u34 34),Z372⟩,⟨Z1292,(R Z4934 u76 76),Z1292,Z1292⟩,⟨(R u44 Z2262 44),Z5447,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3071,Z6075,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),Z4424,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,(R Z5033 u76 76),Z1519,Z1519⟩,⟨(R Z2502 u108 108),(R (R Z5548 u90 90) u100 100),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3235 63),Z6711,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4748 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1896,Z5131,Z1896,Z1896⟩,⟨Z2688,(R Z5675 u102 102),Z2688,Z2688⟩,⟨Z3451,Z6939,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7009,(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4771,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1945 u34 34),(R Z5164 u102 102),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2745 113),Z5706,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,(R Z7509 u88 88),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4876,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u44 Z2139 44),(R Z5279 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2947 113),(R Z5832 u48 48),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4040,(R Z7738 u34 34),(R u1 Z411 1)⟩,⟨Z1375,(R (R Z4974 u76 76) u90 90),Z1375,Z1375⟩,⟨Z2345,Z5481,Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z6255 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4568 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z5056 u76 76),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5581 u48 48) u90 90),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3292 127),(R Z6797 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7108 u34 34),(R u65 Z65 65)⟩,⟨Z949,Z4806,Z949,Z949⟩,⟨Z2027,Z5191,Z2027,Z2027⟩,⟨(R u86 Z2794 86),(R Z5768 u100 100),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z273 u22 22),Z3799,(R Z7536 u88 88),(R Z273 u22 22)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4899 u48 48),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2181,Z5306,Z2181,Z2181⟩,⟨Z2992,(R Z5853 u48 48),Z2992,Z2992⟩⟩,⟨⟨Z462,(R Z4112 u76 76),(R Z7758 u34 34),Z462⟩,⟨Z1408,(R Z4994 u76 76),Z1408,Z1408⟩,⟨(R Z2372 u48 48),(R Z5504 u48 48),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3196,Z6527,Z3196,Z3196⟩⟩,⟨⟨Z702,(R Z4660 u48 48),Z702,Z702⟩,⟨Z1786,Z5089,Z1786,Z1786⟩,⟨(R u49 Z2597 49),(R Z5616 u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,Z6832,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,Z7157,(R u65 Z127 65)⟩,⟨Z978,(R Z4825 u90 90),Z978,Z978⟩,⟨(R Z2055 u48 48),(R Z5228 u90 90),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2855,(R (R Z5785 u48 48) u100 100),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R Z7591 u34 34),(R u79 Z340 79)⟩,⟨Z1260,(R (R Z4917 u48 48) u76 76),Z1260,Z1260⟩,⟨(R Z2238 u108 108),(R Z5430 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3031 63),(R Z5991 u34 34),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4332 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1479,(R (R Z5020 u76 76) u100 100),Z1479,Z1479⟩,⟨(R Z2400 u102 102),(R Z5525 u90 90),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3221,Z6604,Z3221,Z3221⟩⟩,⟨⟨Z721,(R Z4734 u76 76),Z721,Z721⟩,⟨(R u44 Z1826 44),(R (R Z5111 u48 48) u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2665,(R Z5649 u48 48),Z2665,Z2665⟩,⟨Z3393,Z6867,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z165,Z3690,Z7379,Z165⟩,⟨(R u82 Z1012 82),Z4848,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2109,Z5252,Z2109,Z2109⟩,⟨Z2897,(R (R Z5807 u48 48) u102 102),Z2897,Z2897⟩⟩,⟨⟨Z378,Z3882,Z7670,Z378⟩,⟨Z1300,(R Z4953 u76 76),Z1300,Z1300⟩,⟨(R (R u44 Z2267 44) u48 48),Z5452,(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,⟨(R u44 Z3091 44),Z6091,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z578 44),Z4444,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u96 Z1529 96),(R (R Z5038 u48 48) u76 76),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2514 49),(R (R Z5552 u90 90) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z6722,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4753,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1913,(R (R Z5148 u100 100) u102 102),Z1913,Z1913⟩,⟨(R Z2696 u100 100),(R Z5679 u102 102),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3456,Z6968,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R Z7058 u34 34),(R u65 Z27 65)⟩,⟨(R u86 (R u82 Z902 82) 86),Z4776,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2002,(R Z5174 u48 48),Z2002,Z2002⟩,⟨Z2761,(R (R Z5755 u100 100) u102 102),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z233 65),Z3746,(R Z7515 u88 88),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4883,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u44 Z2148 44),(R Z5283 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2956 113),Z5838,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4068 u76 76) u90 90),(R Z7742 u34 34),(R u65 Z434 65)⟩,⟨(R Z1388 u95 95),(R (R Z4978 u76 76) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2354,Z5489,Z2354,Z2354⟩,⟨(R u127 Z3152 127),(R (R Z6363 u34 34) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,(R Z4584 u100 100),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5061,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z5585 u90 90),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),(R Z6802 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3579,(R Z7128 u34 34),(R u82 (R u65 Z69 65) 82)⟩,⟨Z960,Z4810,Z960,Z960⟩,⟨Z2031,Z5210,Z2031,Z2031⟩,⟨(R u63 Z2814 63),(R Z5772 u100 100),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3814,(R Z7551 u88 88),(R u86 Z285 86)⟩,⟨(R Z1181 u95 95),Z4903,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2185 u108 108),Z5310,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3003,(R Z5859 u48 48),Z3003,Z3003⟩⟩,⟨⟨Z475,Z4140,(R Z7766 u34 34),Z475⟩,⟨(R u96 Z1425 96),(R (R Z4998 u48 48) u76 76),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2380,Z5508,Z2380,Z2380⟩,⟨Z3200,(R Z6543 u34 34),Z3200,Z3200⟩⟩,⟨⟨Z708,Z4684,Z708,Z708⟩,⟨Z1791,Z5095,Z1791,Z1791⟩,⟨(R u113 Z2621 113),(R Z5623 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R Z6840 u34 34),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3663,Z7170,Z139⟩,⟨Z988,Z4833,Z988,Z988⟩,⟨Z2076,(R Z5232 u90 90),Z2076,Z2076⟩,⟨Z2872,(R Z5789 u102 102),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z346 79),Z3862,(R Z7596 u34 34),(R u79 Z346 79)⟩,⟨Z1280,(R Z4922 u76 76),Z1280,Z1280⟩,⟨(R u44 Z2245 44),Z5436,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3049 127),Z6019,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4375 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u95 95),(R (R (R Z5025 u48 48) u76 76) u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,Z6639,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z727 15),(R Z4739 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u44 Z1836 44),(R Z5117 u100 100),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2670,(R (R Z5663 u100 100) u102 102),Z2670,Z2670⟩,⟨Z3412,Z6882,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z179,Z3696,(R Z7446 u34 34),Z179⟩,⟨Z1037,(R Z4862 u100 100),Z1037,Z1037⟩,⟨Z2115,Z5256,Z2115,Z2115⟩,⟨(R Z2907 u88 88),(R (R Z5812 u48 48) u102 102),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z386,Z3886,(R Z7690 u34 34),Z386⟩,⟨(R Z1309 u18 18),(R Z4959 u76 76),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2319,(R Z5466 u100 100),Z2319,Z2319⟩,⟨Z3106,Z6107,Z3106,Z3106⟩⟩,⟨⟨(R u44 Z585 44),Z4468,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R Z5042 u76 76),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R u49 Z2522 49),(R (R Z5557 u90 90) u102 102),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3249 127),(R Z6738 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4758 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),(R Z5152 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,(R Z5689 u48 48),Z2700,Z2700⟩,⟨Z3463,(R Z6982 u34 34),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z6995 u34 34),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),Z4763,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1932,(R Z5157 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2731 113),(R Z5698 u48 48),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3706,(R Z7489 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R Z4867 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2128,(R Z5271 u100 100),Z2128,Z2128⟩,⟨Z2912,Z5818,Z2912,Z2912⟩⟩,⟨⟨(R Z400 u88 88),Z4004,(R Z7696 u34 34),(R Z400 u88 88)⟩,⟨Z1362,(R Z4965 u76 76),Z1362,Z1362⟩,⟨Z2330,(R Z5472 u100 100),Z2330,Z2330⟩,⟨(R Z3118 u108 108),Z6139,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4492,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5047 u48 48) u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z5568 u48 48) u90 90),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6767,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,(R Z7091 u88 88),Z35⟩,⟨Z922,Z4782,Z922,Z922⟩,⟨Z2010,Z5181,Z2010,Z2010⟩,⟨(R Z2778 u22 22),(R (R Z5760 u100 100) u102 102),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z247,Z3767,(R (R Z7523 u34 34) u88 88),Z247⟩,⟨Z1129,(R Z4890 u48 48),Z1129,Z1129⟩,⟨Z2168,Z5296,Z2168,Z2168⟩,⟨Z2977,Z5846,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),(R Z4092 u76 76),(R Z7750 u34 34),(R u65 Z447 65)⟩,⟨Z1394,(R Z4985 u76 76),Z1394,Z1394⟩,⟨Z2365,(R Z5495 u48 48),Z2365,Z2365⟩,⟨(R u127 Z3164 127),(R Z6412 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R Z4612 u102 102),Z691,Z691⟩,⟨(R (R Z1759 u100 100) u102 102),Z5067,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2572 113),(R (R Z5608 u100 100) u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,(R Z6808 u34 34),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R Z7134 u34 34),(R u1 Z92 1)⟩,⟨(R Z966 u81 81),(R (R Z4816 u90 90) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2040,(R Z5218 u48 48),Z2040,Z2040⟩,⟨(R u127 Z2840 127),(R Z5777 u100 100),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R Z7568 u34 34),(R u15 Z308 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4909 u76 76),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u44 Z2191 44),(R (R Z5421 u90 90) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3014 u90 90),(R Z5865 u48 48),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z483,(R Z4176 u48 48),Z7779,Z483⟩,⟨Z1447,(R (R Z5013 u76 76) u100 100),Z1447,Z1447⟩,⟨Z2390,(R Z5515 u90 90),Z2390,Z2390⟩,⟨Z3209,(R Z6557 u34 34),Z3209,Z3209⟩⟩,⟨⟨Z714,Z4708,Z714,Z714⟩,⟨(R Z1813 u100 100),Z5100,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),(R Z5634 u48 48),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R Z6846 u34 34),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3677,(R Z7333 u34 34),Z158⟩,⟨(R u82 Z999 82),(R Z4840 u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2081 u100 100),Z5240,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2883,(R Z5799 u102 102),Z2883,Z2883⟩⟩,⟨⟨Z365,Z3875,Z7640,Z365⟩,⟨(R Z1287 u81 81),(R (R Z4928 u76 76) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2256 44),Z5442,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u127 Z3061 127),Z6067,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4404 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1506,(R Z5030 u76 76),Z1506,Z1506⟩,⟨Z2494,(R (R Z5544 u90 90) u100 100),Z2494,Z2494⟩,⟨(R u63 Z3232 63),Z6695,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4745 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1892,Z5125,Z1892,Z1892⟩,⟨Z2682,(R Z5669 u100 100),Z2682,Z2682⟩,⟨Z3433,Z6900,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R Z7000 u34 34),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z4767,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1939,(R (R Z5161 u48 48) u102 102),Z1939,Z1939⟩,⟨(R u113 Z2739 113),(R Z5703 u48 48),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3729,(R Z7498 u88 88),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),(R Z4873 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2135,(R Z5275 u100 100),Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z5824 u48 48),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4024,Z7727,(R Z405 u88 88)⟩,⟨Z1369,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1369,Z1369⟩,⟨Z2342,(R Z5478 u102 102),Z2342,Z2342⟩,⟨(R Z3122 u108 108),Z6159,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4556 u100 100) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5053 u48 48) u76 76),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2534 113),(R (R Z5573 u48 48) u90 90),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z6794 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R Z7097 u34 34),(R u65 Z62 65)⟩,⟨Z940,Z4801,Z940,Z940⟩,⟨Z2022,(R Z5188 u48 48),Z2022,Z2022⟩,⟨(R u86 Z2788 86),(R (R Z5764 u48 48) u100 100),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3793,(R (R Z7528 u34 34) u88 88),(R Z268 u22 22)⟩,⟨Z1167,Z4895,Z1167,Z1167⟩,⟨Z2172,Z5302,Z2172,Z2172⟩,⟨Z2986,Z5850,Z2986,Z2986⟩⟩,⟨⟨Z455,(R Z4100 u76 76),(R Z7755 u34 34),Z455⟩,⟨Z1402,(R Z4990 u76 76),Z1402,Z1402⟩,⟨(R Z2369 u48 48),(R Z5499 u48 48),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3177,Z6491,Z3177,Z3177⟩⟩,⟨⟨Z695,Z4648,Z695,Z695⟩,⟨(R Z1763 u102 102),Z5071,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z5613 u48 48) u100 100),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3323,Z6826,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,Z7154,(R u65 Z117 65)⟩,⟨Z975,(R (R Z4822 u48 48) u90 90),Z975,Z975⟩,⟨Z2049,(R (R Z5225 u90 90) u100 100),Z2049,Z2049⟩,⟨(R u127 Z2849 127),(R Z5781 u100 100),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3842,(R Z7588 u34 34),(R u79 Z331 79)⟩,⟨Z1235,(R Z4914 u76 76),Z1235,Z1235⟩,⟨Z2235,(R (R Z5427 u48 48) u90 90),Z2235,Z2235⟩,⟨Z3018,Z5872,Z3018,Z3018⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4215 u100 100),Z7832,(R (R Z506 u76 76) u90 90)⟩,⟨Z1470,(R (R (R Z5017 u48 48) u76 76) u100 100),Z1470,Z1470⟩,⟨Z2397,(R Z5520 u90 90),Z2397,Z2397⟩,⟨Z3215,(R Z6567 u34 34),Z3215,Z3215⟩⟩,⟨⟨Z718,Z4728,Z718,Z718⟩,⟨(R u44 Z1823 44),(R (R Z5105 u90 90) u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2645,Z5644,Z2645,Z2645⟩,⟨Z3378,Z6854,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z162,Z3686,(R Z7355 u34 34),Z162⟩,⟨Z1006,(R Z4845 u48 48),Z1006,Z1006⟩,⟨Z2105,(R Z5248 u100 100),Z2105,Z2105⟩,⟨Z2888,(R Z5804 u102 102),Z2888,Z2888⟩⟩,⟨⟨Z375,Z3879,(R Z7648 u34 34),Z375⟩,⟨Z1294,(R Z4935 u76 76),Z1294,Z1294⟩,⟨(R (R u44 Z2263 44) u48 48),Z5449,(R (R u44 Z2263 44) u48 48),(R (R u44 Z2263 44) u48 48)⟩,⟨(R u44 Z3085 44),Z6076,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4432 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z5034 u76 76),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R Z2503 u108 108),(R (R Z5549 u90 90) u100 100),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3237 63),Z6713,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4749 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R Z5134 u48 48),Z1897,Z1897⟩,⟨Z2691,(R (R Z5676 u48 48) u102 102),Z2691,Z2691⟩,⟨Z3452,(R Z6948 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,Z7010,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4772,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1950 u34 34),Z5165,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2750,Z5707,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3742,(R Z7511 u88 88),(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),(R Z4879 u48 48),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2140 44),(R Z5280 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2952 113),(R Z5833 u48 48),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4048,(R Z7739 u34 34),(R u1 Z414 1)⟩,⟨Z1376,(R (R (R Z4975 u48 48) u76 76) u90 90),Z1376,Z1376⟩,⟨Z2347,(R Z5484 u48 48),Z2347,Z2347⟩,⟨(R u63 Z3128 63),Z6291,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4572 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5058,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2541,(R (R Z5582 u48 48) u90 90),Z2541,Z2541⟩,⟨(R u127 Z3293 127),(R Z6798 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R Z7118 u34 34),(R u65 Z66 65)⟩,⟨Z950,Z4807,Z950,Z950⟩,⟨Z2028,Z5192,Z2028,Z2028⟩,⟨(R u86 Z2797 86),(R Z5769 u100 100),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z275,Z3800,(R Z7548 u88 88),Z275⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4900 u48 48),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2182,(R Z5307 u48 48),Z2182,Z2182⟩,⟨Z2994,Z5855,Z2994,Z2994⟩⟩,⟨⟨Z465,(R Z4116 u76 76),(R Z7763 u34 34),Z465⟩,⟨Z1409,(R Z4995 u76 76),Z1409,Z1409⟩,⟨Z2375,(R Z5505 u48 48),Z2375,Z2375⟩,⟨Z3197,(R Z6535 u34 34),Z3197,Z3197⟩⟩,⟨⟨Z703,Z4668,Z703,Z703⟩,⟨Z1787,Z5090,Z1787,Z1787⟩,⟨(R u49 Z2598 49),(R Z5620 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z6835,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z7159,(R u65 Z128 65)⟩,⟨Z979,(R Z4828 u100 100),Z979,Z979⟩,⟨Z2064,(R Z5229 u90 90),Z2064,Z2064⟩,⟨Z2859,(R Z5786 u100 100),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3859,(R Z7593 u34 34),(R u79 Z341 79)⟩,⟨Z1273,(R Z4918 u76 76),Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z5431,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3036 63),Z5995,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4348,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1480,(R (R Z5021 u76 76) u102 102),Z1480,Z1480⟩,⟨Z2401,(R Z5526 u90 90),Z2401,Z2401⟩,⟨Z3222,Z6624,Z3222,Z3222⟩⟩,⟨⟨Z722,(R Z4736 u76 76),Z722,Z722⟩,⟨(R u44 Z1827 44),(R Z5112 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2666,Z5650,Z2666,Z2666⟩,⟨Z3395,Z6878,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z166,Z3691,(R Z7413 u34 34),Z166⟩,⟨Z1016,(R (R Z4859 u100 100) u102 102),Z1016,Z1016⟩,⟨Z2110,Z5253,Z2110,Z2110⟩,⟨Z2899,(R Z5808 u102 102),Z2899,Z2899⟩⟩,⟨⟨Z379,Z3883,Z7672,Z379⟩,⟨Z1301,(R Z4954 u76 76),Z1301,Z1301⟩,⟨Z2295,Z5453,Z2295,Z2295⟩,⟨Z3093,Z6095,Z3093,Z3093⟩⟩,⟨⟨Z579,Z4448,Z579,Z579⟩,⟨(R u96 Z1530 96),(R Z5039 u76 76),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2515 49),(R (R Z5553 u90 90) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z6728,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4754 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R Z5149 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2697 u100 100),(R Z5683 u48 48),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3458,(R Z6972 u34 34),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R Z7082 u88 88),(R u65 Z28 65)⟩,⟨(R u86 (R u82 Z903 82) 86),Z4777,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2004,Z5175,Z2004,Z2004⟩,⟨Z2764,(R (R Z5756 u100 100) u102 102),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3747,(R Z7518 u88 88),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4885 u48 48),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u44 Z2149 44),(R Z5284 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2958 113),(R Z5839 u48 48),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4072 u76 76),(R Z7744 u34 34),(R u65 Z437 65)⟩,⟨(R Z1389 u95 95),(R (R Z4981 u76 76) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2355,(R Z5490 u48 48),Z2355,Z2355⟩,⟨(R u127 Z3153 127),(R Z6391 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,(R Z4588 u100 100),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5063 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),(R Z5586 u90 90),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6803 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z7129 u34 34),(R u65 Z70 65)⟩,⟨Z961,Z4811,Z961,Z961⟩,⟨Z2033,(R Z5212 u100 100),Z2033,Z2033⟩,⟨(R u63 Z2815 63),(R Z5773 u100 100),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3817,(R Z7562 u88 88),(R u86 Z287 86)⟩,⟨Z1188,(R Z4904 u76 76),Z1188,Z1188⟩,⟨(R Z2186 u108 108),Z5311,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3005,Z5860,Z3005,Z3005⟩⟩,⟨⟨Z476,(R Z4152 u100 100),(R Z7767 u34 34),Z476⟩,⟨(R u96 Z1427 96),(R Z4999 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2381,(R Z5509 u90 90),Z2381,Z2381⟩,⟨Z3201,(R Z6544 u34 34),Z3201,Z3201⟩⟩,⟨⟨Z709,Z4688,Z709,Z709⟩,⟨Z1808,Z5096,Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R Z5624 u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3353,(R Z6841 u34 34),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R Z7308 u88 88),Z141⟩,⟨Z989,(R Z4834 u48 48),Z989,Z989⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5233 u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2875,(R (R Z5792 u48 48) u102 102),Z2875,Z2875⟩⟩,⟨⟨Z349,Z3866,Z7611,Z349⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z4923 u76 76) u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2246 44),Z5437,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3050 127),Z6027,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4376 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u95 95),(R (R Z5026 u76 76) u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5530 u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3226,Z6647,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4741 u76 76) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1837,(R Z5118 u102 102),Z1837,Z1837⟩,⟨Z2671,(R Z5665 u100 100),Z2671,Z2671⟩,⟨Z3417,(R Z6887 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3697,(R Z7450 u34 34),(R Z188 u76 76)⟩,⟨Z1038,(R Z4863 u100 100),Z1038,Z1038⟩,⟨Z2116,Z5257,Z2116,Z2116⟩,⟨(R Z2908 u88 88),(R (R Z5813 u48 48) u102 102),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z390,(R Z3976 u76 76),(R Z7691 u34 34),Z390⟩,⟨(R Z1310 u18 18),(R Z4960 u76 76),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2326,(R Z5468 u100 100),Z2326,Z2326⟩,⟨Z3108,Z6119,Z3108,Z3108⟩⟩,⟨⟨Z586,(R Z4476 u100 100),Z586,Z586⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5043 u48 48) u76 76),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u49 Z2524 49),(R (R Z5558 u90 90) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z6741,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4759 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,(R (R Z5153 u48 48) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z5690,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,Z6991,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z6997 u34 34),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R Z4764 u48 48),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1933,(R Z5158 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2732 113),Z5699,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3725,(R Z7490 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R Z4869 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2130,(R Z5272 u100 100),Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R Z5819 u48 48),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z401,(R Z4012 u100 100),Z7702,Z401⟩,⟨Z1363,(R (R Z4966 u76 76) u90 90),Z1363,Z1363⟩,⟨Z2338,(R Z5474 u102 102),Z2338,Z2338⟩,⟨Z3119,Z6143,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),(R Z4500 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5049 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5569 u90 90),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z6769 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R Z7092 u88 88),(R u1 Z36 1)⟩,⟨Z925,Z4783,Z925,Z925⟩,⟨Z2015,(R Z5183 u48 48),Z2015,Z2015⟩,⟨(R Z2779 u22 22),(R Z5761 u100 100),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z249,Z3771,(R (R Z7524 u34 34) u88 88),Z249⟩,⟨Z1130,Z4891,Z1130,Z1130⟩,⟨Z2169,Z5297,Z2169,Z2169⟩,⟨Z2978,(R Z5847 u48 48),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),(R Z4093 u76 76),(R Z7751 u34 34),(R u65 Z449 65)⟩,⟨Z1396,(R (R Z4987 u48 48) u76 76),Z1396,Z1396⟩,⟨Z2366,Z5496,Z2366,Z2366⟩,⟨(R u127 Z3165 127),Z6423,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,(R Z4616 u102 102),Z692,Z692⟩,⟨(R (R Z1760 u100 100) u102 102),Z5068,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2573 113),(R Z5610 u100 100),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,Z6818,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3598,(R Z7135 u34 34),(R u1 Z104 1)⟩,⟨(R Z967 u81 81),(R (R Z4817 u90 90) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2042,Z5220,Z2042,Z2042⟩,⟨(R u127 Z2841 127),(R Z5778 u100 100),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,Z7581,(R u15 Z309 15)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z4911 u76 76) u100 100),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2229,(R (R Z5422 u90 90) u102 102),Z2229,Z2229⟩,⟨(R Z3015 u90 90),(R Z5869 u48 48),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z484,Z4184,Z7806,Z484⟩,⟨Z1452,(R (R Z5014 u76 76) u100 100),Z1452,Z1452⟩,⟨Z2393,(R (R Z5517 u48 48) u90 90),Z2393,Z2393⟩,⟨Z3210,(R Z6559 u34 34),Z3210,Z3210⟩⟩,⟨⟨Z715,(R Z4712 u48 48),Z715,Z715⟩,⟨(R Z1814 u100 100),Z5101,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z5635,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3373,(R Z6847 u34 34),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z159,Z3680,Z7340,Z159⟩,⟨(R u82 Z1000 82),Z4842,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5243 u48 48),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2884,(R Z5800 u102 102),Z2884,Z2884⟩⟩,⟨⟨Z369,Z3876,(R Z7643 u34 34),Z369⟩,⟨Z1289,(R Z4930 u76 76),Z1289,Z1289⟩,⟨(R u44 Z2257 44),(R Z5444 u100 100),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u127 Z3062 127),Z6071,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4408 u48 48) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1507,(R Z5031 u76 76),Z1507,Z1507⟩,⟨Z2495,(R (R Z5546 u90 90) u100 100),Z2495,Z2495⟩,⟨(R u63 Z3233 63),Z6699,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4746 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1893,(R Z5128 u100 100),Z1893,Z1893⟩,⟨Z2684,(R Z5670 u100 100),Z2684,Z2684⟩,⟨Z3434,Z6919,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7001,(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4769,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1940,(R Z5162 u102 102),Z1940,Z1940⟩,⟨(R u113 Z2743 113),(R Z5704 u48 48),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R Z7501 u88 88),(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4874 u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2136,(R Z5276 u100 100),Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z5826,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z4032,(R Z7733 u34 34),Z406⟩,⟨Z1370,(R (R Z4971 u76 76) u90 90),Z1370,Z1370⟩,⟨Z2343,(R Z5479 u102 102),Z2343,Z2343⟩,⟨(R Z3123 u108 108),Z6163,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4560 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5054 u76 76),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2535 113),(R (R Z5577 u48 48) u90 90),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z6795 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z7100,(R u65 Z63 65)⟩,⟨Z941,(R Z4803 u100 100),Z941,Z941⟩,⟨Z2024,(R Z5189 u48 48),Z2024,Z2024⟩,⟨Z2790,(R Z5766 u100 100),Z2790,Z2790⟩⟩,⟨⟨(R Z270 u22 22),Z3794,(R (R Z7529 u34 34) u88 88),(R Z270 u22 22)⟩,⟨Z1168,Z4897,Z1168,Z1168⟩,⟨Z2179,(R Z5303 u48 48),Z2179,Z2179⟩,⟨Z2989,Z5851,Z2989,Z2989⟩⟩,⟨⟨Z459,(R Z4104 u76 76),(R Z7756 u34 34),Z459⟩,⟨Z1403,(R (R Z4992 u76 76) u100 100),Z1403,Z1403⟩,⟨(R Z2370 u48 48),Z5500,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3194,(R Z6495 u34 34),Z3194,Z3194⟩⟩,⟨⟨Z696,Z4652,Z696,Z696⟩,⟨Z1765,Z5072,Z1765,Z1765⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5614 u100 100),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3324,(R Z6829 u34 34),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,Z7155,(R u65 Z118 65)⟩,⟨Z976,(R Z4823 u90 90),Z976,Z976⟩,⟨(R Z2051 u48 48),(R (R Z5226 u90 90) u102 102),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z2850 127),(R (R Z5783 u48 48) u100 100),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,(R Z7589 u34 34),(R u79 Z334 79)⟩,⟨Z1236,(R Z4915 u76 76),Z1236,Z1236⟩,⟨(R Z2236 u108 108),(R Z5428 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3024 63),Z5955,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4240 u48 48),Z7839,(R Z507 u76 76)⟩,⟨Z1471,(R (R Z5018 u76 76) u100 100),Z1471,Z1471⟩,⟨(R Z2398 u102 102),(R (R Z5522 u90 90) u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3216,Z6599,Z3216,Z3216⟩⟩,⟨⟨Z719,Z4732,Z719,Z719⟩,⟨Z1824,(R (R Z5106 u90 90) u102 102),Z1824,Z1824⟩,⟨Z2647,(R Z5647 u48 48),Z2647,Z2647⟩,⟨Z3380,Z6865,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z163,Z3688,(R Z7359 u34 34),Z163⟩,⟨(R u82 Z1010 82),Z4846,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2107,(R Z5249 u102 102),Z2107,Z2107⟩,⟨Z2891,(R Z5805 u102 102),Z2891,Z2891⟩⟩,⟨⟨Z376,Z3880,(R Z7649 u34 34),Z376⟩,⟨Z1295,(R Z4936 u76 76),Z1295,Z1295⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z5450 u48 48),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,⟨Z3086,Z6079,Z3086,Z3086⟩⟩,⟨⟨(R Z562 u76 76),(R Z4436 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1525 u22 22),(R Z5036 u76 76),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2505 u108 108),(R (R Z5550 u90 90) u100 100),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3238 63),(R Z6717 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4750 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z5135,Z1911,Z1911⟩,⟨(R Z2694 u100 100),(R Z5677 u102 102),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3454,(R (R Z6949 u34 34) u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7033,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4774 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z5168 u48 48),Z1977,Z1977⟩,⟨Z2753,(R (R Z5753 u100 100) u102 102),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3743,(R (R Z7512 u34 34) u88 88),(R u65 Z227 65)⟩,⟨(R u86 Z1111 86),Z4880,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2142,(R (R Z5281 u48 48) u102 102),Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R Z5834 u48 48),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4052 u76 76),(R Z7740 u34 34),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z4976 u76 76) u90 90),Z1382,Z1382⟩,⟨Z2348,Z5486,Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R Z6311 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4576 u48 48) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5059 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z5583 u48 48) u90 90),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6799 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3575,Z7121,(R u82 (R u65 Z67 65) 82)⟩,⟨Z951,Z4808,Z951,Z951⟩,⟨Z2029,(R Z5208 u90 90),Z2029,Z2029⟩,⟨(R Z2800 u102 102),(R (R Z5770 u48 48) u100 100),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u86 Z276 86),Z3810,(R Z7549 u88 88),(R u86 Z276 86)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4901,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2183 u108 108),(R Z5308 u48 48),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,(R Z5857 u48 48),Z2997,Z2997⟩⟩,⟨⟨Z471,(R Z4120 u76 76),(R Z7764 u34 34),Z471⟩,⟨Z1410,(R Z4996 u76 76),Z1410,Z1410⟩,⟨Z2377,Z5506,Z2377,Z2377⟩,⟨Z3198,(R Z6539 u34 34),Z3198,Z3198⟩⟩,⟨⟨Z704,Z4672,Z704,Z704⟩,⟨Z1788,(R Z5092 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2609 49),(R (R Z5621 u48 48) u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,Z6836,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z7167,(R u65 Z129 65)⟩,⟨Z980,(R Z4829 u102 102),Z980,Z980⟩,⟨Z2065,(R Z5230 u90 90),Z2065,Z2065⟩,⟨Z2863,(R Z5787 u100 100),Z2863,Z2863⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R Z7594 u34 34),(R u79 Z343 79)⟩,⟨Z1274,(R Z4919 u76 76),Z1274,Z1274⟩,⟨Z2241,(R Z5433 u100 100),Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6003,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4356 u48 48),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1491,(R (R Z5022 u76 76) u102 102),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5527 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3223,Z6627,Z3223,Z3223⟩⟩,⟨⟨Z723,(R (R Z4737 u76 76) u90 90),Z723,Z723⟩,⟨Z1828,(R Z5113 u90 90),Z1828,Z1828⟩,⟨Z2667,Z5651,Z2667,Z2667⟩,⟨Z3397,Z6880,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z167,Z3692,(R Z7434 u34 34),Z167⟩,⟨(R Z1021 u88 88),(R Z4860 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2112,(R Z5254 u48 48),Z2112,Z2112⟩,⟨Z2902,(R Z5809 u102 102),Z2902,Z2902⟩⟩,⟨⟨Z380,Z3884,(R Z7688 u34 34),Z380⟩,⟨Z1304,(R (R Z4956 u76 76) u100 100),Z1304,Z1304⟩,⟨Z2300,(R (R Z5464 u100 100) u102 102),Z2300,Z2300⟩,⟨Z3099,Z6096,Z3099,Z3099⟩⟩,⟨⟨(R u44 Z580 44),(R Z4456 u48 48),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u86 Z1534 86),(R Z5040 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2518 49),(R (R (R Z5555 u48 48) u90 90) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z6734 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4755,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R Z5150 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2698 u100 100),Z5685,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3460,Z6979,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3547,(R Z7083 u88 88),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z909 82) 86),Z4778,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2006,Z5176,Z2006,Z2006⟩,⟨Z2767,(R (R (R Z5757 u48 48) u100 100) u102 102),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3756,(R Z7520 u88 88),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4886,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u44 Z2152 44),Z5292,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2961,Z5841,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),(R Z4076 u76 76),(R Z7745 u34 34),(R u65 Z440 65)⟩,⟨(R Z1390 u95 95),(R (R Z4982 u76 76) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2356,Z5491,Z2356,Z2356⟩,⟨(R u127 Z3154 127),(R Z6399 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,(R Z4592 u102 102),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5064 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R Z5589 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),(R Z6804 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3591,(R Z7130 u34 34),(R u82 (R u65 Z71 65) 82)⟩,⟨Z963,Z4812,Z963,Z963⟩,⟨Z2034,(R Z5213 u102 102),Z2034,Z2034⟩,⟨(R u63 Z2826 63),(R Z5774 u100 100),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3823,(R Z7563 u88 88),(R u86 Z290 86)⟩,⟨Z1189,(R Z4906 u76 76),Z1189,Z1189⟩,⟨Z2187,Z5312,Z2187,Z2187⟩,⟨Z3008,Z5862,Z3008,Z3008⟩⟩,⟨⟨Z478,(R Z4156 u102 102),(R Z7768 u34 34),Z478⟩,⟨Z1429,(R Z5000 u76 76),Z1429,Z1429⟩,⟨Z2384,(R (R Z5511 u90 90) u100 100),Z2384,Z2384⟩,⟨Z3202,(R Z6547 u34 34),Z3202,Z3202⟩⟩,⟨⟨Z710,Z4692,Z710,Z710⟩,⟨Z1809,Z5097,Z1809,Z1809⟩,⟨(R u113 Z2623 113),(R Z5628 u48 48),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3355,(R Z6842 u34 34),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z146,Z3666,(R (R Z7310 u34 34) u88 88),Z146⟩,⟨Z990,Z4836,Z990,Z990⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5234 u90 90),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2878,(R Z5794 u102 102),Z2878,Z2878⟩⟩,⟨⟨Z353,Z3868,Z7615,Z353⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z4924 u76 76),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2250 44),Z5438,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3051 127),Z6031,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4388 u90 90) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1497 u95 95),(R (R Z5027 u76 76) u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5531 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3227,Z6648,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4742 u76 76) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1838 44),Z5120,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2673,(R Z5666 u100 100),Z2673,Z2673⟩,⟨Z3418,(R Z6891 u34 34),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3699,(R Z7451 u34 34),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R (R Z4864 u48 48) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,(R (R Z5268 u100 100) u102 102),Z2121,Z2121⟩,⟨(R Z2909 u88 88),(R Z5814 u102 102),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z392,Z3980,(R Z7693 u34 34),Z392⟩,⟨Z1311,(R (R Z4962 u48 48) u76 76),Z1311,Z1311⟩,⟨Z2327,(R (R Z5469 u48 48) u100 100),Z2327,Z2327⟩,⟨Z3110,Z6123,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z619 15),(R Z4480 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 Z1542 96),(R Z5044 u76 76),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2525 113),(R (R Z5562 u48 48) u90 90),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z6744,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4760,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1926,(R Z5154 u100 100),Z1926,Z1926⟩,⟨(R u49 Z2707 49),Z5691,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R Z6992 u34 34),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R Z6998 u34 34),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z4765,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,(R Z5159 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2733 113),Z5700,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z194,Z3726,(R (R Z7491 u34 34) u88 88),Z194⟩,⟨(R u86 Z1057 86),(R Z4871 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2133,(R (R Z5273 u48 48) u100 100),Z2133,Z2133⟩,⟨(R u49 Z2921 49),Z5820,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4016 u102 102),Z7715,(R Z403 u88 88)⟩,⟨Z1364,(R (R Z4967 u76 76) u90 90),Z1364,Z1364⟩,⟨Z2339,(R Z5476 u102 102),Z2339,Z2339⟩,⟨(R Z3120 u108 108),Z6147,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4508,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1644 96),(R (R Z5051 u48 48) u76 76),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2531 113),(R Z5570 u90 90),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6783 u34 34),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R Z7093 u88 88),(R u1 Z37 1)⟩,⟨Z926,(R Z4799 u90 90),Z926,Z926⟩,⟨Z2016,Z5185,Z2016,Z2016⟩,⟨Z2781,(R Z5762 u100 100),Z2781,Z2781⟩⟩,⟨⟨Z258,Z3773,(R (R Z7525 u34 34) u88 88),Z258⟩,⟨Z1154,Z4892,Z1154,Z1154⟩,⟨Z2170,(R Z5299 u48 48),Z2170,Z2170⟩,⟨Z2981,(R Z5848 u48 48),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z450 65),(R Z4095 u76 76),(R Z7752 u34 34),(R u65 Z450 65)⟩,⟨Z1397,(R Z4988 u76 76),Z1397,Z1397⟩,⟨Z2367,Z5497,Z2367,Z2367⟩,⟨(R u127 Z3166 127),Z6435,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R Z4620 u102 102),Z693,Z693⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5069 u48 48),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z5611 u100 100),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3319,(R Z6819 u34 34),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7136 u34 34),(R u65 Z115 65)⟩,⟨(R Z969 u81 81),(R Z4819 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2043,Z5221,Z2043,Z2043⟩,⟨(R u127 Z2846 127),(R (R Z5779 u48 48) u100 100),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,Z7585,(R u15 Z320 15)⟩,⟨(R Z1205 u22 22),(R (R Z4912 u76 76) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2230,(R Z5424 u90 90),Z2230,Z2230⟩,⟨(R Z3016 u90 90),(R Z5870 u48 48),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z492,Z4188,Z7830,Z492⟩,⟨Z1468,(R (R Z5015 u76 76) u100 100),Z1468,Z1468⟩,⟨(R Z2395 u102 102),(R Z5518 u90 90),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3211,(R Z6563 u34 34),Z3211,Z3211⟩⟩,⟨⟨Z716,(R Z4716 u48 48),Z716,Z716⟩,⟨(R Z1815 u100 100),(R Z5102 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),(R Z5639 u48 48),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,Z6849,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,Z3682,(R Z7343 u34 34),Z160⟩,⟨Z1004,Z4843,Z1004,Z1004⟩,⟨Z2083,Z5244,Z2083,Z2083⟩,⟨Z2885,(R Z5801 u102 102),Z2885,Z2885⟩⟩,⟨⟨Z370,Z3877,(R Z7644 u34 34),Z370⟩,⟨Z1291,(R (R Z4933 u48 48) u76 76),Z1291,Z1291⟩,⟨(R u44 Z2258 44),(R Z5445 u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3063 127),Z6072,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4420 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R (R Z5032 u48 48) u76 76),Z1510,Z1510⟩,⟨(R Z2501 u108 108),(R (R (R Z5547 u48 48) u90 90) u100 100),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3234 63),Z6707,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4747 u48 48) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1894,(R Z5129 u102 102),Z1894,Z1894⟩,⟨Z2686,(R Z5671 u100 100),Z2686,Z2686⟩,⟨Z3437,(R Z6922 u34 34),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,Z7006,(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R Z4770 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1944,(R Z5163 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2744 113),Z5705,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R (R Z7502 u34 34) u88 88),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4875 u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u44 Z2137 44),(R Z5278 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2946 113),(R Z5828 u48 48),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4036 u48 48),(R Z7734 u34 34),(R u1 Z408 1)⟩,⟨Z1371,(R (R Z4972 u76 76) u90 90),Z1371,Z1371⟩,⟨Z2344,(R Z5480 u102 102),Z2344,Z2344⟩,⟨Z3124,Z6167,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),(R Z4564 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5055 u76 76),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2537 113),(R Z5579 u90 90),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R (R Z6796 u34 34) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3569,Z7106,(R u82 (R u65 Z64 65) 82)⟩,⟨Z948,(R Z4804 u102 102),Z948,Z948⟩,⟨Z2025,Z5190,Z2025,Z2025⟩,⟨(R u86 Z2792 86),(R Z5767 u100 100),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z271 u22 22),Z3797,(R (R Z7530 u34 34) u88 88),(R Z271 u22 22)⟩,⟨Z1174,(R Z4898 u48 48),Z1174,Z1174⟩,⟨Z2180,Z5304,Z2180,Z2180⟩,⟨Z2990,Z5852,Z2990,Z2990⟩⟩,⟨⟨Z460,(R (R Z4108 u48 48) u76 76),(R Z7757 u34 34),Z460⟩,⟨Z1404,(R (R Z4993 u76 76) u102 102),Z1404,Z1404⟩,⟨(R Z2371 u48 48),(R Z5503 u48 48),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3195,Z6519,Z3195,Z3195⟩⟩,⟨⟨Z697,(R Z4657 u48 48),Z697,Z697⟩,⟨Z1770,(R Z5088 u90 90),Z1770,Z1770⟩,⟨Z2594,(R Z5615 u100 100),Z2594,Z2594⟩,⟨Z3325,Z6830,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,Z7156,(R u65 Z126 65)⟩,⟨Z977,(R Z4824 u90 90),Z977,Z977⟩,⟨(R Z2052 u48 48),(R Z5227 u90 90),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z2852 127),(R (R Z5784 u48 48) u100 100),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R Z7590 u34 34),(R u79 Z335 79)⟩,⟨Z1259,(R Z4916 u76 76),Z1259,Z1259⟩,⟨(R Z2237 u108 108),(R Z5429 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3025 63),Z5959,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4316 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1478,(R (R Z5019 u76 76) u100 100),Z1478,Z1478⟩,⟨(R Z2399 u102 102),(R (R Z5523 u90 90) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3220,Z6603,Z3220,Z3220⟩⟩,⟨⟨Z720,(R Z4733 u76 76),Z720,Z720⟩,⟨Z1825,(R Z5108 u90 90),Z1825,Z1825⟩,⟨Z2664,(R Z5648 u48 48),Z2664,Z2664⟩,⟨Z3392,Z6866,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z164,Z3689,(R Z7360 u34 34),Z164⟩,⟨(R u82 Z1011 82),Z4847,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2108,Z5251,Z2108,Z2108⟩,⟨Z2896,(R Z5806 u102 102),Z2896,Z2896⟩⟩,⟨⟨Z377,Z3881,(R Z7650 u34 34),Z377⟩,⟨Z1298,(R (R Z4952 u76 76) u90 90),Z1298,Z1298⟩,⟨(R (R u44 Z2265 44) u48 48),Z5451,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u44 Z3087 44),Z6087,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z574 44),Z4440,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5037 u76 76),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u49 Z2510 49),(R (R Z5551 u90 90) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),(R Z6721 u34 34),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4751,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z5136,Z1912,Z1912⟩,⟨Z2695,(R Z5678 u102 102),Z2695,Z2695⟩,⟨Z3455,(R Z6955 u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,Z7035,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4775 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,Z5172,Z2001,Z2001⟩,⟨Z2755,(R (R Z5754 u100 100) u102 102),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3745,(R Z7513 u88 88),(R u65 Z232 65)⟩,⟨(R u86 Z1112 86),Z4881,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2146,(R Z5282 u102 102),Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z5837,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4064 u76 76),(R Z7741 u34 34),(R u1 Z426 1)⟩,⟨Z1387,(R (R Z4977 u76 76) u90 90),Z1387,Z1387⟩,⟨Z2353,Z5488,Z2353,Z2353⟩,⟨(R u127 Z3151 127),(R Z6360 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4580 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5060,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),(R Z5584 u90 90),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),(R Z6800 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,Z7127,(R u65 Z68 65)⟩,⟨Z952,(R Z4809 u48 48),Z952,Z952⟩,⟨Z2030,Z5209,Z2030,Z2030⟩,⟨Z2806,(R Z5771 u100 100),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),Z3811,(R Z7550 u88 88),(R u86 Z281 86)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4902,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2184 u108 108),(R Z5309 u48 48),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3002,(R Z5858 u48 48),Z3002,Z3002⟩⟩,⟨⟨Z472,(R Z4136 u90 90),(R Z7765 u34 34),Z472⟩,⟨Z1414,(R Z4997 u76 76),Z1414,Z1414⟩,⟨Z2378,Z5507,Z2378,Z2378⟩,⟨Z3199,(R Z6540 u34 34),Z3199,Z3199⟩⟩,⟨⟨Z706,(R Z4680 u48 48),Z706,Z706⟩,⟨Z1789,(R Z5093 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2610 49),(R Z5622 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,(R Z6839 u34 34),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,Z7169,(R u65 Z130 65)⟩,⟨Z987,Z4831,Z987,Z987⟩,⟨Z2066,(R (R Z5231 u48 48) u90 90),Z2066,Z2066⟩,⟨Z2871,(R Z5788 u100 100),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R Z7595 u34 34),(R u79 Z344 79)⟩,⟨Z1277,(R Z4920 u76 76),Z1277,Z1277⟩,⟨(R u44 Z2244 44),(R Z5434 u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u127 Z3045 127),Z6015,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,(R Z4372 u90 90),Z512,Z512⟩,⟨(R Z1494 u95 95),(R (R Z5023 u76 76) u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5528 u48 48) u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,Z6631,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),(R Z4738 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z1835 44),(R Z5114 u90 90),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2669,Z5652,Z2669,Z2669⟩,⟨Z3399,Z6881,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z173,Z3694,(R Z7444 u34 34),Z173⟩,⟨Z1023,(R Z4861 u100 100),Z1023,Z1023⟩,⟨Z2113,Z5255,Z2113,Z2113⟩,⟨Z2906,(R (R Z5811 u48 48) u102 102),Z2906,Z2906⟩⟩,⟨⟨Z383,Z3885,(R Z7689 u34 34),Z383⟩,⟨Z1307,(R (R Z4957 u76 76) u102 102),Z1307,Z1307⟩,⟨Z2318,(R Z5465 u100 100),Z2318,Z2318⟩,⟨Z3101,Z6099,Z3101,Z3101⟩⟩,⟨⟨(R u44 Z581 44),Z4464,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u86 Z1535 86),(R Z5041 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2519 49),(R (R Z5556 u90 90) u102 102),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3248 127),Z6736,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4756,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),(R Z5151 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2699 u100 100),Z5686,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3462,Z6981,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3548,(R Z7084 u88 88),(R u65 Z32 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4780 u48 48),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2007,Z5177,Z2007,Z2007⟩,⟨(R Z2776 u22 22),(R (R Z5758 u100 100) u102 102),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R Z7521 u88 88),(R u65 Z239 65)⟩,⟨(R u86 Z1122 86),Z4887,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2155,(R Z5294 u48 48),Z2155,Z2155⟩,⟨Z2965,(R Z5843 u48 48),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4084 u76 76) u100 100),(R Z7746 u34 34),(R u65 Z441 65)⟩,⟨(R Z1392 u95 95),(R Z4983 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2357,Z5492,Z2357,Z2357⟩,⟨(R u127 Z3162 127),Z6403,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,(R Z4600 u102 102),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5065,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R Z5594 u48 48),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6805 u88 88),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z7131 u34 34),Z88⟩,⟨(R Z964 u81 81),(R Z4813 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2036,Z5215,Z2036,Z2036⟩,⟨(R u127 Z2834 127),(R (R Z5775 u48 48) u100 100),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3827,(R Z7565 u88 88),(R Z295 u102 102)⟩,⟨Z1192,(R (R Z4907 u76 76) u90 90),Z1192,Z1192⟩,⟨(R Z2188 u108 108),(R Z5418 u90 90),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3012,(R Z5863 u48 48),Z3012,Z3012⟩⟩,⟨⟨Z480,Z4164,Z7774,Z480⟩,⟨(R u96 Z1438 96),(R Z5001 u76 76),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2386,(R (R Z5512 u90 90) u102 102),Z2386,Z2386⟩,⟨Z3203,(R Z6555 u34 34),Z3203,Z3203⟩⟩,⟨⟨Z712,(R Z4693 u48 48),Z712,Z712⟩,⟨Z1811,(R Z5098 u48 48),Z1811,Z1811⟩,⟨(R u113 Z2624 113),Z5630,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,(R Z6844 u34 34),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z149,Z3668,(R Z7322 u34 34),Z149⟩,⟨(R Z992 u18 18),Z4837,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5237 u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2880,(R Z5796 u102 102),Z2880,Z2880⟩⟩,⟨⟨Z356,Z3873,Z7617,Z356⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z4925 u76 76),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2251 44),(R Z5439 u48 48),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3056 127),(R Z6063 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4392 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1499 u95 95),(R (R Z5028 u76 76) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5542 u90 90) u100 100) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3228,Z6659,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z731 15),(R Z4743 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R Z5123 u48 48),Z1871,Z1871⟩,⟨Z2678,(R Z5667 u100 100),Z2678,Z2678⟩,⟨Z3420,Z6897,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3701,Z7470,(R Z190 u100 100)⟩,⟨(R Z1048 u22 22),(R Z4865 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2122,(R Z5269 u100 100),Z2122,Z2122⟩,⟨(R Z2910 u88 88),(R Z5815 u102 102),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z394,(R Z3993 u90 90),(R Z7694 u34 34),Z394⟩,⟨Z1341,(R Z4963 u76 76),Z1341,Z1341⟩,⟨Z2328,(R Z5470 u100 100),Z2328,Z2328⟩,⟨Z3112,(R Z6131 u34 34),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z620 15),Z4484,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u86 Z1546 86),(R Z5045 u76 76),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2526 113),(R Z5564 u90 90),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z6745,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z758,Z4761,Z758,Z758⟩,⟨Z1927,(R Z5155 u100 100),Z1927,Z1927⟩,⟨(R u49 Z2719 49),(R Z5694 u48 48),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z6993 u34 34),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34220 ok34220)
