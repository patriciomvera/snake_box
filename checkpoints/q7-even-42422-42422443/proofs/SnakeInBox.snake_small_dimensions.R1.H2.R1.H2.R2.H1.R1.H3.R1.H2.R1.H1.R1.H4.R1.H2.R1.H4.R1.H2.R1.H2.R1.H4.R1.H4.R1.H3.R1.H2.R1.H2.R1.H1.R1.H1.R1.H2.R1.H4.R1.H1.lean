import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s35325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326231) (lf 14496235568) (lf 57349)) (node (lf 1269903) (lf 878304193461829676) (lf 1269903) (lf 1269903)) (node (lf 1941707) (lf 1116988373152940056) (lf 1941707) (lf 1941707)) (node (lf 1117020816129425576) (lf 9150566947541339553850) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 92368641532036) (lf 3342667) (lf 1098971775351783466) (lf 92368641532036)) (node (lf 102815948431499) (lf 15033983072) (lf 102815948431499) (lf 102815948431499)) (node (lf 8043744303020015894674) (lf 100066027552796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991730552880) (lf 1044916484390510612) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 9002920943954426413126) (lf 82209907429036952849072136)) (node (lf 3825623061) (lf 1008885487810838544) (lf 3825623061) (lf 3825623061)) (node (lf 66526963769429) (lf 8265096200508301541416) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 1062924286098276360) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846089) (lf 107214866432024) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091067) (lf 119856431841296) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 9150404811357684154414) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 7969759133148945661972) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335435) (lf 3490079) (lf 13556596792) (lf 1335435)) (node (lf 319523) (lf 1135014320024813612) (lf 319523) (lf 319523)) (node (lf 61028331806795) (lf 14362001432) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 136353669906516) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3359063) (lf 1044938474622779440) (lf 15944059559947)) (node (lf 59927477755949) (lf 1008919577168183374) (lf 59927477755949) (lf 59927477755949)) (node (lf 12544308436063486623764) (lf 8043708243428550230044) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8255348851) (lf 936856481008582724) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570224147) (lf 92369916026920) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 6346436645261274316816) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 9297942734051098345516) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 93467883945996) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 878294296783290396) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 9298140877041540218896) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 8265069182209072152622) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 9002857866071852417044) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3326257) (lf 114362363281476) (lf 13221601413)) (node (lf 100617059360903) (lf 963877534855512118) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 1117024657037197336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 138555109113976) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537279629) (lf 3514795) (lf 1098997064119550000) (lf 10537279629)) (node (lf 96218744414351) (lf 1080981571400237142) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307415701) (lf 7600833269868454576168) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 76974940848136) (lf 2007157) (lf 2007157))) (node (node (lf 1677893637) (lf 837759150552727568) (lf 1677893637) (lf 1677893637)) (node (lf 3825541145) (lf 7822194185559232315408) (lf 3825541145) (lf 3825541145)) (node (lf 1843413) (lf 119858310889516) (lf 1843413) (lf 1843413)) (node (lf 8255135803) (lf 972854491231944716) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478020867438799912972) (lf 981874339434151964) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1026937276495052932) (lf 1116978477548142616) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798663) (lf 102266795671606) (lf 7986798663) (lf 7986798663)) (node (lf 2105597) (lf 9002947938064399990804) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 134154378182736) (lf 11208417415)) (node (lf 57728185999369) (lf 981886984287633466) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948497) (lf 7822194192156302082076) (lf 16174948497) (lf 16174948497)) (node (lf 16175194319) (lf 9150593984532266614870) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3285391) (lf 1099008059235991608) (lf 13892706439)) (node (lf 62125695639569) (lf 1117024662070427760) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 8855256902879259574312) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117027414004498644) (lf 103363220307976) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5838675991) (lf 1135014318145765392) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450858) (lf 100065222246416) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827023) (lf 8265123224305089069100) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227619388) (lf 93468420816916) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270363) (lf 11274616867) (lf 270363) (lf 270363)) (node (lf 12175328519692063694914) (lf 927836086473162776) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642341) (lf 113262180548666) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 103365502009386) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3473689) (lf 11945836594) (lf 155659)) (node (lf 2214830105) (lf 13087637548) (lf 2214830105) (lf 2214830105)) (node (lf 15906513093) (lf 1008906378532012056) (lf 15906513093) (lf 15906513093)) (node (lf 8255283307) (lf 9298239979323086733370) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885902347) (lf 3490127) (lf 1098971775351849002) (lf 2885902347)) (node (lf 6862972516324592599178) (lf 16107724912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 102265050841116) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 13154115652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059465) (lf 3441021) (lf 7969939310119389642832) (lf 114908697059465)) (node (lf 7852154901) (lf 6198808649475800924176) (lf 7852154901) (lf 7852154901)) (node (lf 12691900407449987498068) (lf 8855401018067335692328) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306077753) (lf 1044909887320424456) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252196339615170568) (lf 116561319460888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980091053) (lf 138548129792016) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 8043618181331607306286) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 945837291111579668) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 15570108472) (lf 7158066364012550996100)) (node (lf 1400995) (lf 927848737299611694) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 16643981336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478765) (lf 131955757547606) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887652990688889487364) (lf 3211609) (lf 1098986069003108400) (lf 9887652990688889487364)) (node (lf 130304812884139) (lf 1117005970372755534) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704738771155) (lf 9298113862040845713436) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896947) (lf 1062958370959122502) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013707411) (lf 123156241842243) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 92368640737296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844703002650) (lf 8043600165833586163756) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153058410315284712) (lf 103363488743436) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 878297595318222876) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 9150666003643397701648) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 9150539919346505515054) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 7969876226739257507860) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 129755526299716) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 1080963977066709046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434513) (lf 6715371533333206204444) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484325) (lf 8265123242996786741326) (lf 16980484325) (lf 16980484325))) (node (node (lf 6346382602072256233604) (lf 3228003) (lf 7969840214434912895026) (lf 6346382602072256233604)) (node (lf 130853629149350) (lf 1008926176385433690) (lf 130853629149350) (lf 130853629149350)) (node (lf 16443416725) (lf 9150359772062875484200) (lf 16443416725) (lf 16443416725)) (node (lf 8121131093) (lf 7969624018563054534664) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108525670547) (lf 927848735286345744) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 8855211853688846254096) (lf 1531963) (lf 1531963)) (node (lf 2072789) (lf 138550008840236) (lf 2072789) (lf 2072789)) (node (lf 16980598971) (lf 936825693676175372) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 1080953531236483100) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027664488512300269574) (lf 837761893560287256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 131953610063926) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 9002983966861419020308) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 129756868477016) (lf 13745036271623)) (node (lf 127554691580040) (lf 1080966176089964602) (lf 127554691580040) (lf 127554691580040)) (node (lf 63227757748243) (lf 9150359765465805717532) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040911055) (lf 9150666047623862812768) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 3482023) (lf 9002902928456405270596) (lf 9346855575561)) (node (lf 63225878437907) (lf 1135043458626453624) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061571270) (lf 8264979106917989695528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 114358336749576) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 107212852920344) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 8855256889685120040976) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450662432) (lf 9150593961442522431532) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980599029) (lf 103364025614356) (lf 16980599029) (lf 16980599029))) (node (node (lf 221207) (lf 927848736896958504) (lf 221207) (lf 221207)) (node (lf 14698537163) (lf 1008900880973791256) (lf 14698537163) (lf 14698537163)) (node (lf 13282196226605860044840) (lf 123157785346106) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293449) (lf 118758665027626) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 114361155321906) (lf 1204357)) (node (lf 6509830169) (lf 981891932693938220) (lf 6509830169) (lf 6509830169)) (node (lf 15906513037) (lf 12482723864) (lf 15906513037) (lf 15906513037)) (node (lf 16040960235) (lf 123159127523406) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3244369) (lf 108856349229104) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 16644595832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 113260167282716) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419314385) (lf 14093639762) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114909770817673) (lf 3383707) (lf 9002983999846767853648) (lf 114909770817673)) (node (lf 7852236821) (lf 6862891436130552741904) (lf 7852236821) (lf 7852236821)) (node (lf 136904298930391) (lf 9150666016837537234984) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950943288) (lf 9002956938666584981512) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378259) (lf 123156241842200) (lf 1946378259) (lf 1946378259)) (node (lf 516151) (lf 9150539902853831098384) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 9297996778346138517550) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 1098959680723877908) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 108864268189756) (lf 4630585349)) (node (lf 56628540203047) (lf 1008901984982138926) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858267791) (lf 1008923970718318616) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144620) (lf 131956025983066) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720907) (lf 3490139) (lf 1062960569982206000) (lf 86321394720907)) (node (lf 129754989961386) (lf 981901280086278228) (lf 129754989961386) (lf 129754989961386)) (node (lf 14295916693) (lf 9298167905236374257692) (lf 14295916693) (lf 14295916693)) (node (lf 16443662547) (lf 972888576562495562) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 12013756563) (lf 12013756563)) (node (lf 135252212596902) (lf 8855193839290336739344) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101288661) (lf 9297978762848117375020) (lf 15101288661) (lf 15101288661)) (node (lf 1153058410180968664) (lf 114358605185036) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 774704900767711256) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 8265123225404600696878) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 9002902902068126203924) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 134153707094086) (lf 4764917767)) (node (lf 26940786663433) (lf 1135014320695902262) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513271052884099088) (lf 8855193845887406506012) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1957999) (lf 9298122900026426048596) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3506535) (lf 936859778536783928) (lf 5301985295)) (node (lf 26941189365777) (lf 1135026963804553306) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106587207) (lf 8264925063722461151272) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 7674512142180183867400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558702747794) (lf 981874338628845584) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550665754) (lf 6862972500923845558288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 9298086849239174463532) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 7969876222341210996748) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813397) (lf 1134996726765027356) (lf 10805813397) (lf 10805813397)) (node (lf 1035945575865442498) (lf 1008898681950502936) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 7896161326730020814902) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 11140530214) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061028098481635332) (lf 3162439) (lf 134156257230956) (lf 9740061028098481635332)) (node (lf 1400875) (lf 1135014320964337722) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 95667980976156) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 9127583752) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 3309941) (lf 7969939303522319876164) (lf 26939175837705)) (node (lf 133602945163411) (lf 783705503086870544) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 116559507521576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 134149546344456) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14429905047) (lf 107213926793240) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860077) (lf 7822257235954015617040) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101206689) (lf 9298276000423524368428) (lf 15101206689) (lf 15101206689)) (node (lf 16980598973) (lf 114359142055956) (lf 16980598973) (lf 16980598973))) (node (node (lf 516119) (lf 1008913530189774888) (lf 516119) (lf 516119)) (node (lf 8634058124478159274122) (lf 819750793317302296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915945) (lf 8265069188806141919290) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293453) (lf 11945787440) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 134152364916786) (lf 1204359)) (node (lf 1319057) (lf 1080971124496269356) (lf 1319057) (lf 1319057)) (node (lf 1941645) (lf 1080966172666970136) (lf 1941645) (lf 1941645)) (node (lf 16040943819) (lf 117661971955796) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3293523) (lf 118753161838640) (lf 11476885643)) (node (lf 59926672416811) (lf 16913031292) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933972254741) (lf 123155772080156) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731837136) (lf 16375513183) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 936836693155233928) (lf 3506559) (lf 9003056061838852423768) (lf 936836693155233928)) (node (lf 31339772796951) (lf 8264843985735028801552) (lf 31339772796951) (lf 31339772796951)) (node (lf 1117015867454570708) (lf 95669054717996) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 113643749955257345633878072) (lf 7231790286609372577804) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959644179) (lf 136352529055768) (lf 3959644179) (lf 3959644179)) (node (lf 2097340) (lf 9150548910053085855760) (lf 2097340) (lf 2097340)) (node (lf 1990851) (lf 123156980039726) (lf 1990851) (lf 1990851)) (node (lf 974943) (lf 945837291111645204) (lf 974943) (lf 974943)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 127555966140476) (lf 9463472261)) (node (lf 96218610196615) (lf 878304194132918326) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297862) (lf 1080983764853276696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 136354475212896) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321394720901) (lf 3408225) (lf 1098992666072973360) (lf 86321394720901)) (node (lf 26941189349415) (lf 1135023667417153620) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564368581) (lf 6420241649148895789096) (lf 14564368581) (lf 14564368581)) (node (lf 16846315731) (lf 1062964968028889170) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 774708755769425936) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 6715389541134645952528) (lf 3825655849) (lf 3825655849)) (node (lf 16980336853) (lf 9150422824656682041388) (lf 16980336853) (lf 16980336853)) (node (lf 8389615707) (lf 134149814779916) (lf 8389615707) (lf 8389615707))) (node (node (lf 10477894764999764770828) (lf 927848736091652124) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1459221259480481796) (lf 963856087935844376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1099008067021611204) (lf 9298167915131978907694) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034785) (lf 7748569341049868779540) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 134153975529546) (lf 11208302727)) (node (lf 57727112241161) (lf 927848738104918074) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353743) (lf 6715389547731715719196) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449927727) (lf 9150666041026793046100) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892722831) (lf 3178861) (lf 1062963868517138488) (lf 13892722831)) (node (lf 62125695688721) (lf 1117015865977405536) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215052822) (lf 6863008542915004121128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641205973) (lf 93467615510536) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 1080953530431176720) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 8855220860888101011472) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 9298113870836938735660) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 9002956940865608237068) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312397) (lf 819747502097350696) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 783720896249823256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 8855446061760190873654) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 127554489745446) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79174032212100) (lf 3162443) (lf 936839987327336486) (lf 79174032212100)) (node (lf 90068884532266470469812234) (lf 14228676692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 8264925057125391384604) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722499121) (lf 1062926485121916940) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509529617) (lf 3424633) (lf 9002983993249698086980) (lf 44533509529617)) (node (lf 1089971177395601554) (lf 927820693310210064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106603545) (lf 131952670539816) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130743) (lf 846751500763267080) (lf 16712130743) (lf 16712130743))) (node (node (lf 48932092846103) (lf 100066497314840) (lf 48932092846103) (lf 48932092846103)) (node (lf 8389107741) (lf 9150422809263519252496) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 7822239238048180518958) (lf 876647) (lf 876647)) (node (lf 17249050861) (lf 129752305074196) (lf 17249050861) (lf 17249050861))) (node (node (lf 1319063) (lf 1134999476013858856) (lf 1319063) (lf 1319063)) (node (lf 14027415693) (lf 954858784151683096) (lf 14027415693) (lf 14027415693)) (node (lf 136905372803241) (lf 8265105217603160948794) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440913) (lf 13288128560) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 15570108464) (lf 90117)) (node (lf 1237135) (lf 11543085091) (lf 1237135) (lf 1237135)) (node (lf 1663117) (lf 1135002771930857496) (lf 1663117) (lf 1663117)) (node (lf 1117024664621465768) (lf 8855446063959214129210) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1138699) (lf 3359055) (lf 801734195918815274) (lf 1138699)) (node (lf 129205167038635) (lf 16107044899) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929188018558074372242) (lf 8264961085922410414108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279994892218925104) (lf 1062930883168428052) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 3375485) (lf 9002956972751445442630) (lf 82209907429036952849055752)) (node (lf 7852204083) (lf 1080943082922508304) (lf 7852204083) (lf 7852204083)) (node (lf 53332287332377) (lf 9150539916047970631720) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577650871) (lf 846751500763332616) (lf 16577650871) (lf 16577650871))) (node (node (lf 84626873552489231146975240) (lf 1335320) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399599773) (lf 123154966773776) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925349) (lf 9297978763947629002798) (lf 1925349) (lf 1925349)) (node (lf 16980549821) (lf 801722100888240148) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597579) (lf 3522847) (lf 13959299128) (lf 1597579)) (node (lf 352291) (lf 878301994572759086) (lf 352291) (lf 352291)) (node (lf 61028331806791) (lf 14630469656) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 138552693194836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559941) (lf 3408215) (lf 1098981670956531760) (lf 15944059559941)) (node (lf 59926672416781) (lf 1008919579315667022) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308436063486509076) (lf 9298086840443081441308) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852679251) (lf 1062957271447494724) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 107213926793251) (lf 5570453523) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 6420223621556246741008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072694859) (lf 100067101294636) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283609) (lf 9395634188) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550643867) (lf 774708756574732316) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 8855446040869469945872) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 9150512897748741242926) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 7305793440084505690132) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 115461874925636) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 981891933365026870) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 1135039055815114776) (lf 1712209) (lf 1712209)) (node (lf 16980517101) (lf 8043735292514105196622) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611021453) (lf 3539297) (lf 1099005860212703280) (lf 11611021453)) (node (lf 131403384971431) (lf 1135024764781297750) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771093) (lf 7822194198753371848744) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566579) (lf 630578717843881992) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704458261) (lf 10939924496) (lf 5704458261) (lf 5704458261)) (node (lf 8120639529) (lf 7895981161854204739600) (lf 8120639529) (lf 8120639529)) (node (lf 15101239453) (lf 123156845821996) (lf 15101239453) (lf 15101239453)) (node (lf 16980599027) (lf 1062926485121531916) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 981891931620196380) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1134992876326060056) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 7822257256844736544822) (lf 7986798631) (lf 7986798631)) (node (lf 17249018097) (lf 7969939277134040809492) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 118761349382226) (lf 13355901063)) (node (lf 128104447402121) (lf 981891933633462330) (lf 128104447402121) (lf 128104447402121)) (node (lf 1080987069898670224) (lf 8043555121041219354652) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194287) (lf 9298167937122211463254) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 3375473) (lf 9002893916859104002108) (lf 13892968591)) (node (lf 11216124826914660876304) (lf 1135039058432458864) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415255) (lf 9150404808059149271080) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980628) (lf 107761266884616) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691175955) (lf 85764256006168) (lf 3691175955) (lf 3691175955)) (node (lf 1126003273486450842) (lf 7822239221555506102288) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 8855419034664868462636) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227553852) (lf 9932505108) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270359) (lf 11275624488) (lf 270359) (lf 270359)) (node (lf 12175256455500754599946) (lf 954857684640038936) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642281) (lf 116560715481146) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 107763548586026) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 103366038880306) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 927836092177694764) (lf 2214830097) (lf 2214830097)) (node (lf 14027366541) (lf 1080963973643681816) (lf 14027366541) (lf 14027366541)) (node (lf 7315742795) (lf 116562057658446) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033385995) (lf 3539279) (lf 97860293378096) (lf 5033385995)) (node (lf 8633913991695816810658) (lf 16643981347) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48933972369477) (lf 8264979100320919928860) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419347177) (lf 13288333382) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88520417976457) (lf 3506557) (lf 9002956978249003581520) (lf 88520417976457)) (node (lf 4094107669) (lf 6346382602065745772560) (lf 4094107669) (lf 4094107669)) (node (lf 12691900407449987481624) (lf 8855446054063609479208) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 66528305946681) (lf 7748515291257270468616) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210760) (lf 117658683621400) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 8265069165716397735952) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 8264979110216524578862) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 972858889278455828) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3326247) (lf 15838576696) (lf 1089541)) (node (lf 1466531) (lf 954870335063883822) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 16912449560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 136353804124246) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652997286160605194) (lf 3277145) (lf 1062958370958917680) (lf 9887652997286160605194)) (node (lf 130303739125901) (lf 1135020366734786638) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530389) (lf 8265105201110486532124) (lf 119311307530389) (lf 119311307530389)) (node (lf 7718199347) (lf 1098987168514752575) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 138549404860483) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 7600815242275805528080) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844702937114) (lf 8264961094718503436332) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153058410315284696) (lf 107761535320076) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627467) (lf 819744752848519196) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 9298239956233342550032) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 9298113871936450363438) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 9002893894868871446548) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 134153572876356) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1080971125167358006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192721) (lf 6862945485923151052828) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 9298140911126400680014) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 3260771) (lf 9002983983354093436978) (lf 1171471)) (node (lf 130853629149326) (lf 1080983768276009050) (lf 130853629149326) (lf 130853629149326)) (node (lf 134704470204565) (lf 9297933724652820332584) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566565) (lf 81372987424776) (lf 8389566565) (lf 8389566565))) (node (node (lf 117108525670533) (lf 954870333050617872) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064487979) (lf 9150359758868735950864) (lf 33539064487979) (lf 33539064487979)) (node (lf 1745053) (lf 8265069181109560524844) (lf 1745053) (lf 1745053)) (node (lf 16846315739) (lf 972854491232010252) (lf 16846315739) (lf 16846315739))) (node (node (lf 12684861595) (lf 1080971123422527516) (lf 12684861595) (lf 12684861595)) (node (lf 12027736546106338197510) (lf 11274616856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 136351656640566) (lf 16577798375) (lf 16577798375)) (node (lf 2105585) (lf 8707908119275567382548) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13745036271621) (lf 3260741) (lf 134154915053656) (lf 13745036271621)) (node (lf 127554691580040) (lf 1116994973108994106) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222141603906) (lf 9297933718055750565916) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 9298240000213807661152) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854093) (lf 3506545) (lf 9002920942854914785348) (lf 26939175854093)) (node (lf 92487031319406406267060242) (lf 702640708586242064) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191327264458147414166) (lf 9150422822457658785832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 118756383326216) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 92369915805720) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 9150404794865009737744) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450596896) (lf 9298167914032467279916) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139105067245757) (lf 107762072190996) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221199) (lf 954870334661230632) (lf 221199) (lf 221199)) (node (lf 15772278987) (lf 1080958476085461016) (lf 15772278987) (lf 15772278987)) (node (lf 13282196226605860028456) (lf 131953878499386) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326217) (lf 127554758180906) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 118759201898546) (lf 1335429)) (node (lf 6509830161) (lf 1008900885470511148) (lf 6509830161) (lf 6509830161)) (node (lf 1941701) (lf 927843783054671896) (lf 1941701) (lf 1941701)) (node (lf 16846266603) (lf 131955220676686) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3342673) (lf 111055640920112) (lf 11476770955)) (node (lf 1417261) (lf 16912449571) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 116558702215196) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107210014928) (lf 14496292952) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 720655664502898824) (lf 3408255) (lf 9003056057440805912656) (lf 720655664502898824)) (node (lf 1387141674337452052) (lf 85771570872336) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 136904298930389) (lf 9298239969427482083368) (lf 136904298930389) (lf 136904298930389)) (node (lf 113643749955258445950812216) (lf 81373255860236) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946378251) (lf 123158389325848) (lf 1946378251) (lf 1946378251)) (node (lf 516143) (lf 9298113855443775946768) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 113261375242286) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 7969795161945964691476) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 111063291478076) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1008913530592428078) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 1080981565829988376) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788191944845590572) (lf 136354072559706) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731940491) (lf 3539291) (lf 1098989367538040880) (lf 9731940491)) (node (lf 129753983303820) (lf 1008922877850550356) (lf 129753983303820) (lf 129753983303820)) (node (lf 134704470319301) (lf 9150666010240467468316) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 1062960569982378058) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 878287698908119056) (lf 14161240211) (lf 14161240211)) (node (lf 135252212596886) (lf 9150341744470226436112) (lf 135252212596886) (lf 135252212596886)) (node (lf 1843419) (lf 102266124582956) (lf 1843419) (lf 1843419)) (node (lf 2056315) (lf 118756651761676) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 10940022812) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 783712100156669976) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 9150566940944269787182) (lf 16443613413) (lf 16443613413)) (node (lf 8658067569) (lf 7748542319452104507412) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 114362765934666) (lf 4765048839)) (node (lf 57727649128487) (lf 12483584058) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101206735) (lf 9150341751067296202780) (lf 15101206735) (lf 15101206735)) (node (lf 7584211023) (lf 8265123246295321624660) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3178857) (lf 945870276460675128) (lf 9731956875)) (node (lf 62125695688749) (lf 1135026965952036954) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587159) (lf 8855220874082240544808) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641320661) (lf 7748299118475156291592) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 116558232961156) (lf 981891930814890000) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558541550600218) (lf 95667175669776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 8265096202707324796972) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 9002893890470824935436) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 1135014318951071772) (lf 103914654638221) (lf 103914654638221)) (node (lf 963883583311200390) (lf 1080956277062172696) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 8265105215404137693238) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 103365233573926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454791) (lf 3211591) (lf 91263223595046) (lf 92918464454791)) (node (lf 32438747504683) (lf 13825761358) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092925651) (lf 7600842270470639566876) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946257) (lf 9396019212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361882121) (lf 3252619) (lf 9002956971651933814852) (lf 44531361882121)) (node (lf 133603213598867) (lf 819734300642705424) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 117659019165736) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 747672308692598792) (lf 16712130803) (lf 16712130803))) (node (node (lf 963870385950048390) (lf 95668450738200) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860061) (lf 8043618164838932889616) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397715736690848) (lf 6863008546213539004462) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141304224719085) (lf 115458653700116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778263) (lf 1080956280485314600) (lf 778263) (lf 778263)) (node (lf 14027415749) (lf 837765192095219736) (lf 14027415749) (lf 14027415749)) (node (lf 136905372803301) (lf 8265096210403906191418) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 458800) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 12616958008) (lf 1335431)) (node (lf 15100813457) (lf 1116987276527599660) (lf 15100813457) (lf 15100813457)) (node (lf 1062963874826322060) (lf 1116994970222805016) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943787) (lf 119860995244116) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3342675) (lf 127550328602672) (lf 13624500363)) (node (lf 59927477723179) (lf 954876383787122766) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610133) (lf 131951865233436) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731804368) (lf 129749620613168) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155217544) (lf 3539327) (lf 9003074076237361938520) (lf 936836693155217544)) (node (lf 65424767508531) (lf 8855139796094808195088) (lf 65424767508531) (lf 65424767508531)) (node (lf 136354006221012) (lf 8264925065921484406828) (lf 136354006221012) (lf 136354006221012)) (node (lf 136905775554793) (lf 7748299120674179547148) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 138549404860440) (lf 6107389979) (lf 6107389979)) (node (lf 17181409440) (lf 8265123208911926280208) (lf 17181409440) (lf 17181409440)) (node (lf 1990819) (lf 131953073193006) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 972858889278521364) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 129754989428796) (lf 10000343173)) (node (lf 127005338443943) (lf 13087719478) (lf 127005338443943) (lf 127005338443943)) (node (lf 8191291231262545068174) (lf 1080987063388209176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726061) (lf 138553498501216) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743109) (lf 3440993) (lf 1062964968028782640) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 981902379597906006) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16443449557) (lf 6715389554328785485864) (lf 16443449557) (lf 16443449557)) (node (lf 16846315699) (lf 1098993765584617535) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946329107) (lf 878297594512916496) (lf 1946329107) (lf 1946329107)) (node (lf 3825655833) (lf 6862963493724590800912) (lf 3825655833) (lf 3825655833)) (node (lf 14698586269) (lf 113261241024556) (lf 14698586269) (lf 14698586269)) (node (lf 8389615675) (lf 76969572433932) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478020867438799962132) (lf 954870333855924252) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940565910645915652) (lf 981870486713761816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 9150666020136072118318) (lf 1892455) (lf 1892455)) (node (lf 8657969249) (lf 7969930269934786052116) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 118761215164496) (lf 13355786375)) (node (lf 31339370061833) (lf 954865386523361338) (lf 31339370061833) (lf 31339370061833)) (node (lf 132505178595473) (lf 6862963500321660567580) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449731119) (lf 9298239993616737894484) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 3244397) (lf 1098992666072973368) (lf 11745222795)) (node (lf 26941055115281) (lf 1135030262339436640) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441748167) (lf 100066832859176) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040563618513108) (lf 9127198728) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1677910035) (lf 1116982327450206224) (lf 1677910035) (lf 1677910035)) (node (lf 103916399583387) (lf 9150368766067990708240) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 8265105209906579554348) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 8560262104693537964044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684861589) (lf 878301994170105896) (lf 12684861589) (lf 12684861589)) (node (lf 1663051) (lf 819749693805658136) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 9298167919530025418806) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 129753513033766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 756683911430455428) (lf 3195211) (lf 972868784883171366) (lf 756683911430455428)) (node (lf 102816082665643) (lf 14362894422) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953375891) (lf 8855220867485170778140) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129454063665) (lf 9932890132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82208726765350394861289480) (lf 3449251) (lf 8707908145663846449220) (lf 82208726765350394861289480)) (node (lf 1089973376418857106) (lf 954842291477086224) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769431) (lf 136350717116456) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 909801896485978120) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 100060054863896) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570745373) (lf 9297996761853464100880) (lf 68723570745373) (lf 68723570745373)) (node (lf 942183) (lf 8043600166933097791534) (lf 942183) (lf 942183)) (node (lf 141304224653501) (lf 134150351650836) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319055) (lf 1135014319756378152) (lf 1319055) (lf 1319055)) (node (lf 1663173) (lf 981880382318559256) (lf 1663173) (lf 1663173)) (node (lf 1117024664621465828) (lf 9150548933142830039098) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457297) (lf 13556596784) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 15838576688) (lf 155653)) (node (lf 999887088542466190) (lf 11544059948) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15906463885) (lf 837769590141796376) (lf 15906463885) (lf 15906463885)) (node (lf 1117024664621449384) (lf 9298167921729048674362) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 2885787659) (lf 3408207) (lf 936842186350592042) (lf 2885787659)) (node (lf 129204227498123) (lf 16107462768) (lf 129204227498123) (lf 129204227498123)) (node (lf 8929206032956583854226) (lf 8855256896282189807644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192107241) (lf 1098959680724262932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 3391869) (lf 9002956974950468698186) (lf 79724190736521)) (node (lf 4094058517) (lf 1116971880478343184) (lf 4094058517) (lf 4094058517)) (node (lf 66526426865689) (lf 9298113868637915480104) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 936823494652919816) (lf 2039929) (lf 2039929))) (node (node (lf 84628054144109948558278664) (lf 1597464) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 139100906021037) (lf 131951059927056) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990885) (lf 102266258800686) (lf 1990885) (lf 1990885)) (node (lf 16980484285) (lf 81367618945044) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1335443) (lf 3162407) (lf 14093533240) (lf 1335443)) (node (lf 417827) (lf 11678277678) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 15033171992) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 119861129461846) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 3424599) (lf 945863679390810160) (lf 24740957921293)) (node (lf 59927477723149) (lf 1080977171206242382) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564368595) (lf 8855392004271011168284) (lf 14564368595) (lf 14564368595)) (node (lf 7852679219) (lf 909835982755938374) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 94568939282476) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 6715371526736136437776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 7600878308063751618604) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238745) (lf 97865930522636) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698127515) (lf 878296495806578716) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 9150593946049359642640) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 9298086850338686091310) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 7674728321559367811092) (lf 2056439) (lf 2056439)))) (node (node (node (lf 882786900221427845) (lf 3375413) (lf 118760409858116) (lf 882786900221427845)) (node (lf 8486322024707362447522) (lf 1008906383028650038) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192783) (lf 1135043453861691416) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 8265096221399022469198) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 3162467) (lf 1099008059235991600) (lf 11610988677)) (node (lf 131403384971407) (lf 1135024766928781398) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416773) (lf 8264916056523206393896) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867093) (lf 630578718380752904) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946329093) (lf 13087408144) (lf 1946329093) (lf 1946329093)) (node (lf 8120639513) (lf 8043555114444149587984) (lf 8120639513) (lf 8120639513)) (node (lf 2072801) (lf 131952938975276) (lf 2072801) (lf 2072801)) (node (lf 16980599019) (lf 1098955282677366796) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 1008895937198424092) (lf 103914386186389) (lf 103914386186389)) (node (lf 47834057990151) (lf 774711497837576216) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 113261912113206) (lf 6912794663) (lf 6912794663)) (node (lf 17249018081) (lf 9002956945263654748180) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 134154512400466) (lf 13356032135)) (node (lf 11342758024) (lf 1008908582051905594) (lf 11342758024) (lf 11342758024)) (node (lf 1728595) (lf 8264916049926136627228) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 9150666042126304673878) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 9002956967253887303740) (lf 7600842263877932630150)) (node (lf 1466419) (lf 1135039060579942512) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 9297978760649094119464) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982748884) (lf 108860778528776) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5838921751) (lf 89620666875928) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486385306) (lf 8043600150440423374864) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450662480) (lf 9150566939844758159404) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 14020102025498824900668) (lf 97866467393556) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 270351) (lf 11274838056) (lf 270351) (lf 270351)) (node (lf 12175328513094792527882) (lf 963864884028997656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282160193960349040680) (lf 117660227125306) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211529) (lf 108863060230186) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 107764085456946) (lf 1106053)) (node (lf 6509830173) (lf 927848737165393964) (lf 6509830173) (lf 6509830173)) (node (lf 1941713) (lf 1116992771199516696) (lf 1941713) (lf 1941713)) (node (lf 7315742763) (lf 117661569302606) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3178833) (lf 103358120001584) (lf 5033517067)) (node (lf 8633859947400709554314) (lf 16644333688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610195) (lf 8855274910680699322396) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507057856721) (lf 13556768842) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697043081) (lf 3539325) (lf 8560262142076933308496) (lf 114908697043081)) (node (lf 7852236857) (lf 6420169578360718196752) (lf 7852236857) (lf 7852236857)) (node (lf 123709622509781) (lf 9150593959243499175976) (lf 123709622509781) (lf 123709622509781)) (node (lf 66527500640313) (lf 9002893888271801679880) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107194376) (lf 117660831105048) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1135011022429847708) (lf 9150512881256066826256) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990887) (lf 8855274920576303972398) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 1044916484390125588) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3162411) (lf 16375513144) (lf 872488965)) (node (lf 1368103) (lf 963877534318641198) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 1008919572671741976) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 138552827412566) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 1098987168514752560) (lf 9887652997285959254020)) (node (lf 130304812884109) (lf 1135020368882270286) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916741) (lf 9298140883638609985564) (lf 14295916741) (lf 14295916741)) (node (lf 16577896691) (lf 936859779543466058) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 89619861536784) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 7895963147455695224848) (lf 135801968418983) (lf 135801968418983)) (node (lf 14698569931) (lf 8855256905078282829868) (lf 14698569931) (lf 14698569931)) (node (lf 1121531563521933528) (lf 108861046964236) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 9298275985030361579536) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 8265105211006091182126) (lf 15906709733) (lf 15906709733)) (node (lf 1153058960071049438) (lf 7748524305053594992660) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 114362497499206) (lf 4764803079)) (node (lf 1384489) (lf 1116999922186387510) (lf 1384489) (lf 1384489)) (node (lf 1513271053890756686) (lf 92369446043676) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484269) (lf 9298167932724164952142) (lf 16980484269) (lf 16980484269))) (node (node (lf 3154255887) (lf 3309923) (lf 972885277557686328) (lf 3154255887)) (node (lf 130853629116558) (lf 1080983770423492698) (lf 130853629116558) (lf 130853629116558)) (node (lf 9002984002601856041108) (lf 95668786282536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566549) (lf 666607514862911496) (lf 8389566549) (lf 8389566549))) (node (node (lf 85771907383428) (lf 963859940119330832) (lf 85771907383428) (lf 85771907383428)) (node (lf 94902964506261946789871642) (lf 9297933711458680799248) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2072733) (lf 8855364991469339918380) (lf 2072733) (lf 2072733)) (node (lf 16846315707) (lf 1098955282677432332) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 1116982328255512604) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 954855485616750616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 138550679928886) (lf 15638257863) (lf 15638257863)) (node (lf 2105569) (lf 11140464678) (lf 2105569) (lf 2105569)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 129757942218856) (lf 22541666230281)) (node (lf 127554691580040) (lf 1116999922454822970) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438002440724053245970) (lf 6715398554930970476572) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 9298276029010826690656) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361898509) (lf 3539313) (lf 7969930296323065118788) (lf 44531361898509)) (node (lf 102816619585683) (lf 756683904919994384) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 9297996775047603634216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896951) (lf 127552476479496) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 94560953065496) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 9297978747454954586128) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471083827036192) (lf 9150666019036560490540) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16980599021) (lf 108861583835156) (lf 16980599021) (lf 16980599021))) (node (node (lf 778267) (lf 963877533915988008) (lf 778267) (lf 778267)) (node (lf 13893197963) (lf 1116987273641295896) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 136351925076026) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 129753781469226) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 127555295051826) (lf 1597573)) (node (lf 10805813393) (lf 1008913530458210348) (lf 10805813393) (lf 10805813393)) (node (lf 1613965) (lf 981886979388424216) (lf 1613965) (lf 1613965)) (node (lf 15906726091) (lf 136353267253326) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3162451) (lf 114354578456624) (lf 13624254603)) (node (lf 33538393350187) (lf 16912769148) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158293) (lf 117658213859356) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 15570108511) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7674566190327676371080) (lf 3441023) (lf 9002984000946279481426) (lf 7674566190327676371080)) (node (lf 11363716799950966112276) (lf 7822122127965194256400) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1117015867454570708) (lf 9298275998224501112872) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 113643491687329514818043960) (lf 666609713886167052) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959660571) (lf 131952334995480) (lf 3959660571) (lf 3959660571)) (node (lf 17248526497) (lf 8265105194513416765456) (lf 17248526497) (lf 17248526497)) (node (lf 1925315) (lf 116559910174766) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 9002812830075578630164) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 114361826410556) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1080971124630487086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 1117010363385823256) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 138553095848026) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246859) (lf 3318163) (lf 972891874627551280) (lf 10537246859)) (node (lf 129754989961356) (lf 1080980471888609364) (lf 129754989961356) (lf 129754989961356)) (node (lf 117112149942421) (lf 9298239962830412316700) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 1098989367538040895) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 756694357259911184) (lf 14161436819) (lf 14161436819)) (node (lf 135252212498582) (lf 9297915697060171284496) (lf 135252212498582) (lf 135252212498582)) (node (lf 16980386011) (lf 8264979109117012951084) (lf 16980386011) (lf 16980386011)) (node (lf 8389615731) (lf 127552744914956) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537050976269) (lf 13087506460) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221260487139394) (lf 819740897712504856) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906676933) (lf 8855446057362144362542) (lf 15906676933) (lf 15906676933)) (node (lf 8658067553) (lf 7969903248337021779988) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 118760812511306) (lf 9597689991)) (node (lf 31338833174537) (lf 13087752250) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174948559) (lf 9297915703657241051164) (lf 16174948559) (lf 16174948559)) (node (lf 7584210991) (lf 9150593983432754987092) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3211625) (lf 972891874627551288) (lf 9731956871)) (node (lf 26941189333009) (lf 1080987068958376032) (lf 26941189333009) (lf 26941189333009)) (node (lf 65426781003799) (lf 9150368779262130241576) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028069) (lf 9002677715489687502856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 954848892909928580) (lf 1008895936393117712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648939) (lf 8043564121643404345360) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 8855392013067104190508) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 7969930265536739541004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12684894365) (lf 774711505823563816) (lf 12684894365) (lf 12684894365)) (node (lf 1035941177349128326) (lf 1116985074618007576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 8265123229802647207990) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 114360350015526) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454789) (lf 3227975) (lf 972868784883105830) (lf 92918464454789)) (node (lf 32438747488267) (lf 13826023502) (lf 32438747488267) (lf 32438747488267)) (node (lf 118211795902611) (lf 7822203199355556839452) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695761) (lf 936825694683004940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398541) (lf 3309943) (lf 8560262135479863541828) (lf 44533509398541)) (node (lf 837769598262853778) (lf 837748699420622864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 119858042454056) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 8560036922513145774088) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346069) (lf 107214061027352) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 8264979093723850162192) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 100067235512366) (lf 843877) (lf 843877)) (node (lf 17249050869) (lf 118757188632596) (lf 17249050869) (lf 17249050869))) (node (node (lf 86441664369572614215221262) (lf 1080971124227833896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1712331) (lf 11677319192) (lf 1712331) (lf 1712331)) (node (lf 132506789388457) (lf 8855392020763685584954) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375377) (lf 12616958000) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 13153894456) (lf 1597575)) (node (lf 1843361) (lf 1116999921515298860) (lf 1843361) (lf 1843361)) (node (lf 1695823) (lf 13825064984) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 123159530176596) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 129749620293680) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 963883583041880142) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 136349911810076) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011597586640) (lf 129749620613176) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1812111379) (lf 89619861889040) (lf 9003074085033454960744) (lf 1812111379)) (node (lf 65424767508503) (lf 9150287701274697891856) (lf 65424767508503) (lf 65424767508503)) (node (lf 136354476007638) (lf 8855220876281263800364) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554777) (lf 7969660049559096819724) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85232590957988797898440714) (lf 138551552344088) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 17181409440) (lf 8855419019271705673744) (lf 17181409440) (lf 17181409440)) (node (lf 8929278100447367282850) (lf 136351119769646) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 1098959680723943444) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221568645) (lf 3522863) (lf 134153036005436) (lf 13221568645)) (node (lf 100616656707719) (lf 927848737836482614) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297806) (lf 1117015860944044056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 136355548954736) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940485) (lf 3473761) (lf 1098993765584617520) (lf 9731940485)) (node (lf 91277957943850287122169870) (lf 1008923975214694486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564368533) (lf 6862963506918730334248) (lf 14564368533) (lf 14564368533)) (node (lf 16309182643) (lf 1062968266563772504) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946361877) (lf 819744752043212816) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 94567664025616) (lf 8120639543) (lf 8120639543)) (node (lf 2072795) (lf 116559775957036) (lf 2072795) (lf 2072795)) (node (lf 8255332443) (lf 882782497342357516) (lf 8255332443) (lf 8255332443))) (node (node (lf 10478020867438799962124) (lf 963859940924637212) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940565910645915652) (lf 1008892084880637976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 9298239972726016966702) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 8560226080294565445652) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 127557308317776) (lf 11208351879)) (node (lf 57728186064937) (lf 954870335869190202) (lf 57728186064937) (lf 57728186064937)) (node (lf 16175079633) (lf 94568469331996) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 8265123247394833252438) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 3309933) (lf 1044953867785797688) (lf 13892706443)) (node (lf 62125695672361) (lf 1135030264486920288) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 7822239234749645635624) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863588) (lf 97865662087176) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910023) (lf 1116999919636250640) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393259) (lf 9297942718657935556624) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 8855401020266358947884) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227619436) (lf 8707836057283482812428) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12684861581) (lf 837761900606865448) (lf 12684861581) (lf 12684861581)) (node (lf 58829979639883) (lf 837764092583575576) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 9150666024534118629430) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 11408900138) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92368171745412) (lf 3244363) (lf 1044926379994841126) (lf 92368171745412)) (node (lf 96218878664843) (lf 14631329882) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092909203) (lf 9150368772665060474908) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225344864161882050265136) (lf 81370236256276) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429028706310520840) (lf 3506553) (lf 9003056050843736145988) (lf 82209907429028706310520840)) (node (lf 8929061901273685835922) (lf 963849490866044944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348761) (lf 138549740404776) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 972852292208689160) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945329673) (lf 107214597963800) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 113259361976336) (lf 12685107373) (lf 12685107373)) (node (lf 942187) (lf 8264961095818015064110) (lf 942187) (lf 942187)) (node (lf 17249050813) (lf 7969741118750436147220) (lf 17249050813) (lf 17249050813))) (node (node (lf 1826977) (lf 878301994438541356) (lf 1826977) (lf 1826977)) (node (lf 15906463941) (lf 1008901980485435416) (lf 15906463941) (lf 15906463941)) (node (lf 9150666052579048063144) (lf 8265123232001670463546) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490065) (lf 13959299120) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286727) (lf 3424537) (lf 16375513136) (lf 286727)) (node (lf 1318945) (lf 11543273516) (lf 1318945) (lf 1318945)) (node (lf 1712325) (lf 12214255640) (lf 1712325) (lf 1712325)) (node (lf 1925227) (lf 9150666026733141884986) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3457359) (lf 972870983906426922) (lf 5033271307)) (node (lf 129205167055019) (lf 16107044931) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 9297978754052024352796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107217) (lf 778288) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059469) (lf 3416479) (lf 9002983996548232970314) (lf 114908697059469)) (node (lf 7852236851) (lf 1134986279256260624) (lf 7852236851) (lf 7852236851)) (node (lf 66526963769369) (lf 8265105207707556298792) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077785) (lf 972852292208754696) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210772) (lf 113262784528408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 136349106503696) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 7822257252446690033710) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 882786895388868628) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3227943) (lf 14496235576) (lf 1597587)) (node (lf 1368227) (lf 13087653934) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 16107044888) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930667) (lf 123159664394326) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 972885277557686320) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 1080977173353726030) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530437) (lf 9150539909450900865052) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896979) (lf 945864779774967878) (lf 7986896979) (lf 7986896979))) (node (node (lf 10403094675) (lf 102265520676922) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 6862945479326081286160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072629275) (lf 7896026213243641315372) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956185305) (lf 9395699724) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627475) (lf 783715955829489692) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 9298167898639304491024) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 8265096203806836424750) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 7748515297854340235284) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3391797) (lf 127556503011396) (lf 1105927)) (node (lf 8486285992611741450374) (lf 1008913531129298998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412305) (lf 6346436651858344083484) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177901) (lf 8265105228598277226574) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611119757) (lf 3195235) (lf 936846584397103154) (lf 11611119757)) (node (lf 96218677297294) (lf 1008926174237950042) (lf 96218677297294) (lf 96218677297294)) (node (lf 14295802005) (lf 8855211866882985787432) (lf 14295802005) (lf 14295802005)) (node (lf 8389599349) (lf 6936606350433440595976) (lf 8389599349) (lf 8389599349))) (node (node (lf 5704491029) (lf 927831143100301328) (lf 5704491029) (lf 5704491029)) (node (lf 66524279021593) (lf 8264916043329066860560) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843357) (lf 136350985551916) (lf 1843357) (lf 1843357)) (node (lf 16980599003) (lf 846753699786588172) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361557) (lf 1008913529384468508) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504854511682) (lf 783718697226534936) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108203214782563847118569510) (lf 123157516910646) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 2105593) (lf 8707836061681529323540) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1122313) (lf 3195205) (lf 127557845188696) (lf 1122313)) (node (lf 15570641062) (lf 1008913531397734458) (lf 15570641062) (lf 15570641062)) (node (lf 50033618231379) (lf 8855211860285916020764) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 9150593986731289870426) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 3457393) (lf 9002983988851651575868) (lf 1187857)) (node (lf 3959873587) (lf 1135043456478969976) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 102265856147496) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 111059801817096) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 85766403489816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126002723126591642) (lf 8264961079325340647440) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738332016672) (lf 8855446056262632734764) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 139105067245805) (lf 9932570644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778273) (lf 13087604776) (lf 778273) (lf 778273)) (node (lf 12175328519691862294538) (lf 981879282806915096) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196222757368004648) (lf 119859250413626) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227913) (lf 114360618450986) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 108863597101106) (lf 1138821)) (node (lf 2214797329) (lf 981879287706239020) (lf 2214797329) (lf 2214797329)) (node (lf 1712269) (lf 1135007169977434136) (lf 1712269) (lf 1712269)) (node (lf 7181262891) (lf 119860592590926) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3211601) (lf 107756703383600) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 16643981379) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933972369429) (lf 9297996768450533867548) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419347153) (lf 13959422032) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114909770817677) (lf 3359103) (lf 8707836094666878156880) (lf 114909770817677)) (node (lf 7852204053) (lf 6715317483540607893520) (lf 7852204053) (lf 7852204053)) (node (lf 136903762043093) (lf 9298167911833444024360) (lf 136903762043093) (lf 136903762043093)) (node (lf 113643749955258445950943320) (lf 7969930263337716285448) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269787) (lf 119859854393368) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 8265096187314162008080) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 9150422825756193669166) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 1062930883168043028) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 107764756545596) (lf 1409359877)) (node (lf 30239724216359) (lf 981891932828155950) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967751) (lf 1135023662652096536) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792429613) (lf 123159932829786) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9887652997286160605188) (lf 3391835) (lf 972888576092618800) (lf 9887652997286160605188)) (node (lf 103365704237196) (lf 963886881576763476) (lf 103365704237196) (lf 103365704237196)) (node (lf 16443416787) (lf 8855446047466539712540) (lf 16443416787) (lf 16443416787)) (node (lf 16846332147) (lf 945866978798223434) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 107212047581200) (lf 14161207443) (lf 14161207443)) (node (lf 100617260679318) (lf 8264898028930557345808) (lf 100617260679318) (lf 100617260679318)) (node (lf 9224371956382669815962) (lf 9150404810258172526636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186392) (lf 111060070252556) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14698373275) (lf 837759151358033948) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 756690501989793816) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 9150548926545760272430) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 7969885233938512265236) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 118760544075846) (lf 2617434119)) (node (lf 31339370061863) (lf 1135007172595253302) (lf 31339370061863) (lf 31339370061863)) (node (lf 1513262256791076880) (lf 7822176177757792567324) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9298240007368016167084) (lf 8265105231896812109908) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301739535) (lf 3342691) (lf 936857579513495608) (lf 5301739535)) (node (lf 26941189365801) (lf 1117012567442522202) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 7600842277067709333544) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 7231790284410349322248) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 954848892909928580) (lf 963877532305375248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 6715398548333900709904) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266031145116) (lf 9150512896649229615148) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 16846250203) (lf 7748515293456293724172) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 1116999920441557020) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023109831) (lf 963862685005709336) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 8265069186607118663734) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 97867675353126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3342661) (lf 134155988795496) (lf 9740061023700435124228)) (node (lf 15570641032) (lf 1135009371618508858) (lf 15570641032) (lf 15570641032)) (node (lf 102158438020455122562727954) (lf 6862972507520915324956) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 9298276037806919712880) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175854089) (lf 3277173) (lf 9002947964452679057476) (lf 26939175854089)) (node (lf 133603213631667) (lf 774698303697911824) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061472918) (lf 113260972589096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 129751499767816) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 94568939094040) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 102264245534736) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101272273) (lf 9298239971626505338924) (lf 15101272273) (lf 15101272273)) (node (lf 139105067180221) (lf 111060607123476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 188431) (lf 1008898686447255592) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 1135001672419213336) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404841) (lf 138550948364346) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244301) (lf 134151828045866) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 129754318340146) (lf 1138823)) (node (lf 1319069) (lf 1080958479508570156) (lf 1319069) (lf 1319069)) (node (lf 15906414733) (lf 1008908577555300376) (lf 15906414733) (lf 15906414733)) (node (lf 15906726059) (lf 138552290541646) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3277139) (lf 115454224302128) (lf 11476787339)) (node (lf 26941055131661) (lf 16912449603) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327403610181) (lf 119857237147676) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587536) (lf 15838576735) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 936836693155233932) (lf 3473791) (lf 8707908156658962727000) (lf 936836693155233932)) (node (lf 1499191) (lf 8043483056850111528976) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 6862972516317008347180) (lf 123159866687700) (lf 123159866687700)) (node (lf 113643749955258445145505848) (lf 6936642381429482881036) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107144219) (lf 131954482479128) (lf 6107144219) (lf 6107144219)) (node (lf 1540256) (lf 8855401004873196158992) (lf 1540256) (lf 1540256)) (node (lf 1925283) (lf 117659421818926) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 936830091722686484) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 118759872987196) (lf 4630683653)) (node (lf 100617059377319) (lf 1135014320159031342) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532684431) (lf 1135024762163740696) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177963) (lf 131956428636256) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988683) (lf 3375457) (lf 1062963868517138480) (lf 11610988683)) (node (lf 1433647) (lf 1117009268907638868) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 9298275991627431346204) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 972892974609006674) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 878294295977984016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 6420241635954756255760) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794261) (lf 8855274919476792344620) (lf 1794261) (lf 1794261)) (node (lf 8389615723) (lf 129751768203276) (lf 8389615723) (lf 8389615723))) (node (node (lf 85835946946058649289785356) (lf 927831143905607708) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463387459588) (lf 10469212184) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443547845) (lf 9150593962542034059310) (lf 16443547845) (lf 16443547845)) (node (lf 8658034801) (lf 9002920916466635718676) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 129755928952906) (lf 10134560903)) (node (lf 57728185999399) (lf 927843788759089210) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027448465) (lf 6420241642551826022428) (lf 14027448465) (lf 14027448465)) (node (lf 7449960495) (lf 9298167936022699835476) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745239183) (lf 3309929) (lf 1044949469739221048) (lf 11745239183)) (node (lf 62125695688745) (lf 1117015863829921888) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 9297942731852075089960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028053) (lf 91268592222216) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116558702747780) (lf 1008913528579162128) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399648923) (lf 8264925050528321617936) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 9150539918246993887276) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 8707800028486463782924) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 878296496611885096) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 1134999473395925016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 8855419040162426601526) (lf 16577781927) (lf 16577781927)) (node (lf 3227907) (lf 118758396592166) (lf 3227907) (lf 3227907)))) (node (node (node (lf 756683911430455428) (lf 3293511) (lf 801731996895559718) (lf 756683911430455428)) (node (lf 58827831894059) (lf 14228414548) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361361107) (lf 8043564128240474112028) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129722695729) (lf 1044912086343999500) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44533509398537) (lf 3375481) (lf 8707836088069808390212) (lf 44533509398537)) (node (lf 1089973376620322978) (lf 9663873040) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882133) (lf 123156577386536) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 74770549178376) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346057) (lf 100059182293016) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107757) (lf 8855274904083629555728) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 7600878309163263246382) (lf 876645) (lf 876645)) (node (lf 141304224719037) (lf 127553281785876) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319067) (lf 1116999921246863400) (lf 1319067) (lf 1319067)) (node (lf 15906513099) (lf 927837185984806936) (lf 15906513099) (lf 15906513099)) (node (lf 136904835899561) (lf 9150539925943575281722) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408145) (lf 13153894448) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 13288128568) (lf 1204363)) (node (lf 1335331) (lf 1135001675037114412) (lf 1335331) (lf 1335331)) (node (lf 44535523139655) (lf 14227767320) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 131955623329876) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3424597) (lf 134148203675696) (lf 1155085)) (node (lf 33538393350157) (lf 981897981551394894) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308436063486623812) (lf 138548935098396) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1990771) (lf 972880879981101116) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 89620667195420) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 9297861653864642740240) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354476007636) (lf 9150368781461153497132) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905775456473) (lf 9002677717688710758412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537361555) (lf 756694358065217564) (lf 10537361555) (lf 10537361555)) (node (lf 2097312) (lf 9150566924451595370512) (lf 2097312) (lf 2097312)) (node (lf 1876069) (lf 138550143057966) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 7969840197942238478356) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 111063828348996) (lf 10000375941)) (node (lf 127005875314855) (lf 954870335600754742) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125265038) (lf 1135030259721961496) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 138554572243056) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 3490145) (lf 1044953867785797680) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 1008923977362178134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 94569274638376) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 1098997064119550015) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 878301992559493136) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 7600833256674315042832) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794205) (lf 117659287601196) (lf 1794205) (lf 1794205)) (node (lf 8255332411) (lf 945832893065068556) (lf 8255332411) (lf 8255332411))) (node (node (lf 10478020865789331144716) (lf 963877533110681628) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369674949) (lf 1080949679992307736) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 9298276001523035996206) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 8707800032884510294036) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 129756331606096) (lf 13355835527)) (node (lf 57727649128457) (lf 963877535123947578) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206673) (lf 7600833263271384809500) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 8855446079352376918102) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 3342701) (lf 1062977062656868408) (lf 11745222791)) (node (lf 62125695672337) (lf 1117024659922944112) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 8264961092519480180776) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863572) (lf 9127264264) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3691192343) (lf 1134996725959720976) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 6863008529720864587792) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 9150548925446248644652) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 9002983962463372509196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 878304193193394216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033081278475) (lf 11543085080) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642343) (lf 9298239977124063477814) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326211) (lf 11408965674) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92368641532038) (lf 3293515) (lf 93462246850602) (lf 92368641532038)) (node (lf 129204361732267) (lf 15033720928) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206034056162730178) (lf 9297942725255005323292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991998988336) (lf 909808494965243924) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 9003074065242245660740) (lf 82209907429036952849072140)) (node (lf 4094107699) (lf 981863889643962384) (lf 4094107699) (lf 4094107699)) (node (lf 66526426882073) (lf 7896161319033439420456) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 1044909887320358920) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846101) (lf 102265520603160) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107357) (lf 116557896908816) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 8855256906177794457646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980549869) (lf 765693304271880212) (lf 16980549869) (lf 16980549869))) (node (node (lf 1269911) (lf 837764099630121004) (lf 1269911) (lf 1269911)) (node (lf 13624713357) (lf 1080959575597105176) (lf 13624713357) (lf 13624713357)) (node (lf 1080992019110461608) (lf 8855419042361449857082) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522833) (lf 14093533232) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p35325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa421eac3ad07a90f461d683d087a70eb41e9448587621212274c55f09d113ae2af84eaa273198489c452f8aba14ba1ecc3ad07b148261149208a3bf085c8ef51758abe45d28cfc22b233d49462d786dca49f198c34d524d81824782925c187249322ec403c8fb100d491e10580a501f607ac0db5245848609242e982ca903b20740fa52438b1a1b72453c8c1114d214647d8850a483198c34a523f80da3bda91ec1a303bd23c643688f0a47718d431e859c87b301942ec83d8a473037c06d8028a1e3470c90f43bb87460eea7d4c58f003a091a7d3cfa9091a126c24b8fa69f5343c424a84911f5143c67e1849d21e1120e1d88482a46f06540dd52358f72155c9158467115a22bc4888907116e228c37681e309ad48ce2d68600a4631ee4280921f245f0834916c8c3037620664318818a457066c3a084670a510d863a48360a36b46d40dc456d8aa615b21e0c03d078148a62e78600a44f141428084f71861489632f865d0b39488e2a987b90dda1c3c910c8bb11f323ec47c521f8aa608342b4521d8b9e17f2247cfab21f2123c87944838d7a120a872c3b107561332871cfa121ca124c87150bda1523e4424990bc890704d424149f793ee2664036895ca43730a40368b86a4331efc8a8920d0b39485e1d786210b3920d64308834a42b04ac2425213802a007403b5211803201da907c059049148362eb85d30f590a9615082a51e45482e1d8812b090546963a48362a2a31efc8d250b98762120a3f4c8b50fd142ce1d685cd07a942b685690b3083e42e2874d0e921d6107c8774837844e173c12247e1a2a220da354c0cd057d0c7e2e186a9063e15fc11a87e1119d4826310809b051d481e3d886c70ec1481610a80bf022d480e10b8396a40316942f351ff859247f633586670b390ede1d183b6a3f7088c0428278a3f313fc27e8e38a3ef1f341cf4ec59d8a3bdc0798f3a9d8b03d407b8ec49f0b3e1477b817d213147d63d2879d0e5d47ce3d98760a3e31abc3598366a29b0e9c307914d23d947be01a83bca3db088c0468278877b16a41de486d916a21b28f5c5b30f021b728f4c78323cf12ec36f513b8b1616343aa48c98b0616143aa48318bb244ea413c14703751fee2d685cf23791bb6280856882c7112c10987bb0aa619541c980cd069222dc45e891111d2206c41b890f0ff6239c8f182bf01fe040433f868104e216fc0258085005a18342d08279106620c445a88f30fb62324413800b0afe08d40b186ed03ea1e6c0c7873306c947963e6821d0739478e32a839305b2033415e48e5920a241c47251e181ae045a8efc38b23bb1f041ce51db8caa18b433f51d98aa61eec225856aa3af08641ce51d5874616a41dc518f810a463a8e9d1bd0f7a1eb22b9c7cd0ae5210e47f88428ae7156c10e8572a3a341242d3904aa39f04d4243432787220c9a8e6c7e510cd472e01883b885e300a489f82f1066547262af91410052067c10251c7922220da8e2c5530ad606e48e1c8b92383241c40851bf8a0e055a8dec7450e8616728ddc2192373035c08c4247844e091a89dc227227546de3e3839ea36b07ac07f411b8432046a8d9c1970a5546c632a82d70d0110f62b080e3087922fe46088bea35f086408c51ad87121e1a8d5c03f22ae00a28d4c74103360d428d3c751234b19743d651a38aba1d4c3d651a1843a0e7a8cfc6bd026a0be28cec0d70432044a8c5c57f231618ca8cdc5c500a60f323f2c9010fc946663318698a32f00fc8cac1d702991cc63a487ac8e5b1cc43cf872ca32706cc0a6519191422444401518f805a03cc054518d8afe462e46c88ff1189462633b8630a30f182c31851858192070c0e68204a3070ee4319918190d2236e47988daa2ff074c08580c8a2fb1c0c0b8833290f321e447f8864a2f7005c0078078a2f316ac01b849d077945de34586850f5945d6381817109d945ce10681f50ad2206c48888b6a2e321e447f87eca2df1c6c39087aca2db0584374818b0e2e45ae40588c111f945a622a91678cc21a628b2c1fb03f20b343d48334a2c7198c16641578722057c37583290e2e213448888f682a3055c0088150a2c33b041518eee8103024c064407f8102003403f515f8ab615ca8aec5fb22b71c7c39387ac8d3b455c0a646978d2e1e8434e51598c1618ca8abc127024a081221ec66d087945562b0866d088120ae2b0843c8fc31f844155153905221de45a8876a2a32444471487191fe21e23e8c7d110e120b647f882c91ab032444bc01f02991f663ec88968fab1f5446a514f8bce15ec36748738faa21ca8a6c3e50fba20ca8a5c63310ff21e447f88d88fbb1f7443f44c189824522412c8ff104945261d583c0a28f23cc4185145917a450e47487faa28305ac0b78028a27f05b40b48028a27b1a642d6869aa277019412451398aba11541f4843ca26f0dfc89ac217073944ce42b8911120544c609482f88dcb01cc03a802881f7029407d46df8dca161436f512f9e46401414e8fdca25b41a480082a31e65449e838900705463ce261ac5030a0213d461a50df8cf619e486f5125844e1634177824aa2470bfc892912720790bfe891830d05fe4062895cff3061a401a894c79d03460d8a893c3032015449680d9123a05a0c1c804512180ba0184102511f807e0552017c02f223e00b4789511f9d9600be01780331d81) (ReplayFast.packedGroup 6 0x9ec1ce81f703f64b52450c8a1116e15b2981c2ed00514c063e591d6817302e48e452d1832a4b420cfc19f034200a297fc22d04d94b461b992d0a5fb030c15a51dd8432477297dc22d06694be64578884a5ef238c33f52f58ada4926924818ca5c71954066888b11061ffc41e88e325c54bce32a80cd116e22f48e3914311ce4b8e8f192e301fd4bc63f988dea5df1bec3d652ed8cb610a2975c74d06c61ade35b87aca5d3085c973c7cb07394b9632d82bca5c70a7433f52e18f420b3296fc8bf0ad94b7602d8078a5b71d441b252d98f6a0f9296bc27b0f3a1e841b28201255d46c645e88e7228622dc8e382e1019a19548d886a904b204020b1c2d902c54b5695787a706c94b4e0ca92d18e760d4a967c61705154b362db9148a5971f2c34d52c984e60d4a93cd2790cfd4b1e2b69249031549563dd925523b14b0605292c0a58b0b1c1668667051d4a762af929ca58745142b652c185be033413980ff23c64afe8e387f4817701d405d811aa57b44fc19a52bb81a210aa95cc7530a5d4ade0c881baa513083422582df014a476494488bd03d6450c07f52b58c821672959c6470d2d4a163299284a5631d340d382f306cd4abe13d82caa55b470440e52ab87e2106a954c763121b206448652a783361d041a952a5837a498407f52a385220aca950c059048d4a7e92a83e4a53b1c0c3d6529b8b9e091a94cc16103154a5e3298428a52b1ce42955289841a4a22949c3ed013949de39d88ff0caa09cc47191c710ae49dc15e529191d61a02947c13f03751e363d484ee8d07030c08b467d8d061e3433e528d841a0f92945c0d705954a268ec9287a38606f2942c0cf08514a0e8a18100a50316bc300527f832a06f293ed1c307c949ee8e08804a4f349bc2b6527783d60d4a93ac03923b601ea939c1970e72119c294527187ca49be45f88eaa4db198c165526b8cda0b2a934c65b057d499e3239166a4cb16c42e68600a4c7040c930d1431029497e3ec886aa4bb1ce4294525b91ca1d8a92cc8e11199495e2b492558ec6494e47088b8a48b476441ad1450201207e41a881ea46b231445b522b897a0542911c7df116d486610b839ea3b7015402b820490371f6c40d51cb8b5a17f28e2c1f5119523b607f867f0ffe23b28dfc739116146ce0678100a3433fdc2d59006a31f1ed42b4518589223e1a8c1c8e70cfd45fe33182c8a2e7217c461516d826a1af417d5151801a00640aa514f813e046a8a6c7610b4e1d8a48dc2272431246601f9184922f154c8b949158746460a489c5a3229d24461139244921f1ba491a49078a02488a18fc221063d241610691c4920313fc8b6448f9f4e123a376c7b90dd923fe3d991da82af0cfc0ab48fb867e46fa07dc20b01f523d62aa922a91e71d148a848ef811a4532354c3930d511fee11387fa877b0e8c1de48e98746472a460c29d231d22d63e58698916315548d948638f9246822b5c03922fd0af61c982bc84f3088c13c43e58aa615aa1e3c3a5078d0f361d283cc86530e441944235844208d2119c22104650afe1c982be85770e4c15d434f874e0f92192c39106490c8e1c8832285d70e3c1a74225844a0baa1dcc3a307710ed61d183b488db0ea423643c9874a0f221e5c3a5079511ae1d4846a8a57155429544298ab210a2406c8631019217e431885e90ab218c42a483d90c620f23ffc8630ffd07d646081f4902f230440b488991822222430c8c111611ff646087fc90172304405416790c2059a005c8610015210643088408fe721843f947eb90c21faa3edc8b50fb51fc645a87f0913322d444c48e791d2239a443c8e9110d227e47d889e909323ec42448a591f62292470c907120922be48388ae913b241c44e4859920e2162423c907108d231648888c48fbf24443ef48ad922222b2450c9111141220e488888290af244442b484d92222132468c8e111dd22ae47088aa833b23cc0ce489191e6224243ec8f310f91fbe47987ee91532404454488f9202223a410c8ff10411f3e47f87ce912b23fc44a479b922e1e6a467c91b0f352336489879a919724643cd48c7922a1e6a462c90f0f351bc647a86f08b8f23442e3457f919615fa411c8c70afd2086462857e903f233c2bf481b919a15fa0fac82103e9203641181f49003207c0fa47df903607d20cec80d0339059e400816680171f7c00547db8fb6002a3ebc7d700151f4e3e9800a8f9f1f3c0054811841a154c2b588b9120e20440ca81bb120a1cec3b088b71222215c1848350869b0e3c1a64351871e0d421a9c38f06a514a62aa852889af155c26b44d98aae1362215c55908550f8e1d383e287cf0e9c1f343e1874e0f82237c3a908dd15a62a985688acb154c2b245678aa6159a1e0c3ab078147de10e91f6a41f089c90752178452485a90ac3b12429476610991d8a3db183c8f651e1843247828e7c6bd239d45e61d19178a3530e3c8d4519b874a466a260c5b1098111062b08440851308a4144428d84520a32145c22905150fc61d783f0a26308ac898443b8ac210ea21cc561087110fe2b0843e88ff0ec423f4249844e0922122c2270489092e113824a851f08a414742f584560bd217cc22b05f1121e1d8848689030ec42404243844e090a1ebc3ad07ad13c62af84f089df157c27744ed8abe13b217ec22b05f90bde11582f685f708ac17d42918452)) (q (ReplayFast.packedGroup 6 0x84c9618100a91b185c327548ba4de19faa44c12905f5521e38788f9118d521671384451c51520e02985c5079552063eb887d289551fe0b0821109fa1ed49258568a8fb157c2b09468a8f7129c1e05479813618841f854778d660bea9cad3951c7151d600b80c8a8e715242a68150a5cb034497248a99152219aa38c7bb08964764a37d26f0d0151b63a093c526c151ae02c807ca80b501446b51cf8762473aa34c05b07a5519e3da8764a8cb182ca20c5a92881518e9108568a8c3089c133545f8aa61b1437692210e254efe9df8c90a8bb1f0c39747318f7e1cc22f2d3190bc9516e5ca8b98a8b3014c11948558dd62152a2bc85906a13b7676e83091d9551560789453810e02a2a28c1a50a5d513e28f86f70a2d51361aa82faa897021c305834ea3f7183414e91faa8931d243c3537d8b7e4df290ac7032765452e043860b22960d3a355c52d242911be09186ab08dd511ea0e88caa88b183431954018b665002900d20111ae21b41da5443825612c40aa544187764604318543f810e0d3aa1ec5bd0bc950ee05692f122b150e641987f1281550de39285faa86b0ad415786170521207e307881f23d950661459419051150ce0ed814ea86305849d5942fa2d6061aa16c2d926e21f84354542b8b261b72a14c00d0032054aa13c0190495509604280a8a847162c12554218c42026c14848239046179aa0fc60f069d4b7e96f8852972b13fc2838b9497332e6458284fd174950762ac80d103e9506e2ec8065049550662c5801704950f1e2de83c6a82f016c1eb5415811a183c1f35413810e02b2a08c56f0a2d503e2b7851e8983010c26051898b424622a06c6b305ed502e04280ac8997010c26554098b624522a03c5af0dc1501643683b8a807076488f54018d621dfc37153ff81260a229fec5bd009a0f329fdc5bd2401482e26d920aa7f3136c9fbc5cd07ad4fd6355812308d94fce0958152899716dc26553f1808645229f7c5b107814fb602c8242a6e319549b853c789fe4f1a9f5c38f0e7623129f4d3e927d638442248b82a7d7112c2228b7ca7d32e1470984471c6d4f962c683d527c94f9e114822705914f9623e84f0a7c71f0c2fc86948d6f1aec35b43258dd60b9c19e8324a7c31cec3b15333805248e499953df85960b3413f823b0b394f760fd882aa7b707fc29752ed81a24bb29ecc79f0f521a529ebc7390f6a083496c837926a94d9610980cf26ca15b29abc7b526ad4f563e2872aa7a7034c06a8028a7a306549e7c73b06a14f361c3839ca60b084c2239304a7971bbc0b28328a79308648db52d386f609cc96953c782c21ba426b53c590b223329e1d2530ec94aa61b992a8a7833b7c814825f1fe546ae049822923554e569ca8e3ca77f111464d53bd841a065c943d2870ad104ce19f8132a7770cfc0af86eb06514ee679a82a320054ede79382a31fe547e661291f91c4d4e969d28c28a65b1ce499653b583c6135a9d9c17109e14b1e10892c6a7631ce494f53af8422062a9d6d3ad1c56141c61053ad89f613f461453ab8dd21c4a099c15f274104be099812f04094ea601e807ca74f140c71053a58a02307a9d1c00f002e01f29d0c7b90422141c963539f8e7247ca9cec1a304094e6e0d18364a7331f2c8b453978f3a1d343a8913d0b394c3e1468665261d4e562228e14a72319b4071843e91e32e1c9c88e3c8d9f16ac1dc88f10d9d4e4e0d080dd25254e462258e38a71f024c9c6531ba6360ee29c6c61705194e2e71c92f7970e111c70a4605918a4bda301c6030b0218129c4c0cf0416111c9c3d2d9270b451407f538381be090416653818426154c08087f522861f7c45e81750ad9498e01c80c8a44711c42764801a4c606da077c55309fa0584911856c81d706541c7820b01de06dc07580f11002201c0c140ef9026203c40387df01de060a9bfc5b30db94df60258234a69b19b49a6537b8c3e0a3a9bcc6cd21894dde0dd81e903054dd609e820903754dce39c8762a6e30b6433f536f85b231f29b6c80b10a54cee99d81baa6d700ec03c536982d20cba9b3d1db00f14d962149363910e22f29b0c2e723514d661089358a6a705949a9535f82520bd29aec17109dd4d6e17082df19914d6628193578ad24d569298760a6a7155c1c786ef05ce21561938855119d4d4606780cd1b454a7e3da929ea69f48e4166534d81c60b329a5c1ef02014d2621e920924d54d1e01d934580f24d0e00c814ca4f749ec0db48ed8f66082c31680a511d94d0616f8d46a67f06a4102532b873e1e7c3d0932aa67b24340de533b902e217299cc5411c714aa60ca873b255206f292ac8071001460e31682df08961ed48ec9255117a1e4c8c15337921a1d8299ac03f01914cce13e82caa65f0d4c997852aa6630e3c42b87df06a205641728332a65f218442e532d832e14a2411c7d510454cae11b82cd04060cd2994c47122e94c9e2ec806507ad4c960cc8350a5ab0df496a532384f649ae071926aa6431fcc437531f84f2012c3ed8832a56f04ec95b531d881a0ad298dc5e726331f54433531780ce08b42ee826c85071d441418364a62b00ec8ed8028a627494c2b4531184020462987c621105549261068503027e492490f530da38206f2265c4cb22914c2e0948152a6070a0498153098c8e0ad2983c8af11714c1606780fea5af198496552d5a5ae) (q (ReplayFast.packedGroup 6 0x51ac96255b3a0be0a8c79851af81b2115c8d755b1ab5e33e41678d9aab5f0b4c16e8cccab5b46ec207919cab57019412355a9984e569e71e85071c6d566607b959905863b62ad2d06905323fa2ad1d0670cee41a2ad0c13d1ee9567e7f682971e6d567616f8b28ab37211c427556781b6559aaccd50b01ee529c76cceef05323b62acbc2a305323c8276ecedd1de1565682f959305460b0ca538f30ab27417c14c8fe6ab23012ca9b55698d92050c2828fc89cb71b1c72d419d8dd6517a0a0c2012ad20b1a08ec5411c3d022e36387b1019e1564107871311fa23dc405888903ea4fac4628187031610a408e808b0e7204f40a08069033a1f5a669ccd316620b3c5ac4cd385a20b6c669558f96060b445ff558d80c613841eb558b970a0b446cd558986ae0bea9d2d3a72749561e6e4910f8422141c375815f0f72443aac2cb8505b633e25c9cb070a0a2e4a887c56d11763efe403885111f253d40c383090e253ef67df8fbc9cab535c72a4fcba21a19dc8874fbf8cf619e47e54fbd9f7e19dc7de5583aaa201faac0c7b10d8e1c4aabfc0f51e6555de2838d669faf419c1298fd6aaeb542cab9cf3101e23ba2ab8c7b90422141c2b65475801a51d2aa4d5491a8955be830830320215526ab785af0f4247dcaa895730bee55c4aa4866d08c655daaa4d549068a55d2abbc66d27d255dc6a35571a05619e4ab855738f4255faab7c7a123ee5544ab79572aaff5544ab64d5b8a0e13fc6ad4fcf86123f3aabecbed1ad213f46af4b4185c22d02abdc1c9019132e665c82d705c22cda46ac03f11a955e65ec82d7178955562c185812aa955de83086c70d9235242a48d3caa67103c8dd4877905221dc8cd52c580fa1eac00b91db258a54ca65ccb2105b232e2836d06d0cf255da836d06d0cf6417a94cc4ff25314b161ad92c4aae74fa423195732aef19dc82e557595de0b645ec5573a7d2118c82f5571a046118cab7c66d2a9555b665f82e1167955ae22f851eaad30d6c04c92c4aa97552c59e556781260b1aab2c1fb03a602041635563827a5586925856caabf050c0c3555d87020bea9add35b1695556e0c381e9036d55666aa85491add54fea9f95578406044aaaad1bb0232554e06c866eaaa308641cf554f8b7e4c6aaa6c04d2a6d438636390e0aa970b6468c55499696551e16c8d1e91ab075c46a5545803e0322aa1c171046e0cd2630c14318c155061708b0aaa7f160c2c0952d0226158406b866eaa7b12ec28f40af8dd61c5a055c0af000602aaa9bc0312a6d54ee02d90b2aa73111c6a6553780de47368e688e8aa6b48842b6553381ae0b1aa98c7a1073154be161866eaa5b07dc1008112aa5719ec6a2552980b60f52a93c0350bcb17941dc442f885e539aa92d52505420a7c79b55259e520a8c81d55218b061604a905523842a044aa90c2c3048e547e00b828caa3b0b0c145551ba0be0a8481a551984a63f52a8bc2d71a894c6e2d2931a903f0e9c40f543189fe50c2999d3e726654f7e8fe93dea5eb084497a53978f4e4e5a077c21101dd4b8e16f92e2a5e70b7c97942f18b320bc248ac5a912295376a6e8b82aa1300d41dc545f8f62517a9b2c44726c950b632a942ca7734ee483653598f6a4d6293bc37124ed243e27d890e90230db44085507aa12541aa74c49729f9489e2e494e8986b489c61a538584264e12450c4fb1141545601a83baa2b316a48ac541d872650729d3c507274d544e1bd92888ddb154c37648ff85a623fa47dc7b911f550062579400aa231f2c1cf54e382da538a4c6c70313194df612c937ca7a30dcc9e8520b8956482aa87c20d25b147be1d191eea71f0aac9c7550d83ee080408b550b81ea03dc760550985aa0b444ea5507926a0b3c49c55058026005491255038b4a23a2a80c677198d53fe9e0825d1dd953f62d583baa9f7455c0aa54f98076054a9aec70326b953de2e485cb0f594f3610b93cca8bf1404a2f54f58dd60c9aa79c093011e0b2a9b1c3e526c610aaa78c03d00f153be1878ef0a9db018c1e953e5803205ac9f254eb8c320fc2a74c6110b5a1672a73c5d107a9539602f8204a9c708f419a54e1a782537e12d82612005537657b850316fd536e711850318553b2676480f301ee3d02764cec901ea3bf27aacf0f01e23d52a6cc6b705f515862b080d904094ece11383ad0bb246f24c6d3b302e212a4277498b931626342ce54d78e0a47e29e3c4fb278d39862a985571cc1329e5e08143194d53561078211174930d661a8c3d186a13e473054d385ce0c52a68c38923b9533e332859ca99b1e9c415538585b20334225938523b1532e31687b30cfd532606784490ca610aaa63c093051d4cfe0ca836b0f7208342b488bb116e22e447c885723821c648d48309037515762ae933e8d07115c06c82190d0553163299470a987065ca5e54c1841a06eaa5fc213088e4b62a5ec20d03794f1e3dc93aa91431ee410888a1278d52ee26893f4a973075c04982a7266952de02c8078a96b0b8408054b39c3213f470e54b18d661b72a57c355066552b63dc93bca95700348a454a983ae4cd2a53c0930519529602c93a8a947076c0a854a18fa2466a72dc6c91cb5527e00f8154a93b21bc3f99424a9370c54424885aa93304a40a65497883e520aa4ac7570a9d524e30b828ea9234c841dc548f9006062a961c447019e) (ReplayFast.packedGroup 6 0x1ee42b655f790ee58742fa95f72c57110c31f8696ac5318fc22e8696ac4f2134b13522d9a7206549168566abef2f7cafb961c90ab156439d82e702be2152b13c85706460ae41755625a496159aafbc7a12bee486462e55f790ee17d431f869708ba350cb128d490a9234f492496231a8d492610783450f7257dc0789248ac4b04f410787a10f520de4ac1937701e20d14b0c8d4709e61cbab11c6d52c0d57de09e83450a0e1ee4afb9560ac3f2d4c1678b28ac3b21dc331961d2c3e0b6c1678b52ac3f587443b961f165158860b88336ac3f198c1688cccac3732fcb0d8b3cac3b32fc59e88770cc6586e16a8d18ac3304f41bc950f117622e440391c1030a07a4a60561786f2560a66bccd705a22cd2abcc2090f62141ca33d31328cd55766648b4b05aa347a9e1c7b90d8e4f0a43bc8772aba309a5e3d57905ba0b4c5e3555d8382557416f887715ed58560b284d6a787543c1bc93c2aabb21dc5ef4c51aaba3142689cd1305b62eaa652c13d02863292630c13d18c1584e37587b706d2065ca368b7507022e9c3b281baac1f08442b688b9238204f4ab092f503d203c40db546d872251b2917d22f07c92cfe2258b3eab7b56fc6b65599ac1e359aab6c23704cd3fbe7f782971e71557663382db163552be5d182db1acd2cfe2228b3ea0df08441078b2ea02b4d6c16e95989eef3ddc80a906ea6cf41847b88309202121de8fb88769bc31d7c3c887129a23344416d8ba890ef07046f088770b5a16cc3d0956d2c0e3514aae839904de099c1cf936703f252bcae59610aabb161443b85ad1bc20704ab685b32c0e35143d087a929c60e641378267073e01e411b81f9042e004401d83332aba56f2b08cf27052e3f7ab07cba305a236d2b04cb1b05a231eaab6c1c11bc221dc2d68cb900fe19b423193e924fe33e2a9fc2971e553786a9f8de12aa755b4962c2dd2a81378643b87a12a7e08641ce96091bc24b14aa9560d827a061ab05c05b087540561849014aaa71034aa95609ab5e32fc16b8d18aa7f21dc2d685b3038254fc93d96078f421ea4394560385a60b7c5ad553f838254fc43b85ad23ee580ab02c2d305be2d3ab01c0672c06552c33693e92c0a0b7c6a181331a4558165b081331705580e13382372a97552cb00c2d305be2d4aaffc15f0f6e04cc9d7867b2aab202c47e80aeaa7f21dc9a0c5ad04dd49ee9a08b869bc30864a9f84112aa9329e09e8ca69b8b37146488de1032a49eaafece3d0a0a387a9e2d3c505d546468c8818aabf705ac242554988325522afcc15f258d57de0f48904a4ff417412f8ee88fcb057ca7a47d38fca1f4a1b7c20d06de49faafacc3b18732efc9de8c38abe71ee496f527b82be04f493d55f18dd2136296fc21125bd57be3dd856ca7771eec2b2527b841249ec0c352dfa776141c96f55ed817a44faaf5c5030a0e355a92ad255030d57a628f84710a39579e267851cabcb06bc0d38484abc7141c3dc818b22d61c4aaf0c1710669577e25e94a2abbb00f403c805904cd576e00c8078a6cf1e849b3917b226a498aaecc3992baf0e7c10b838cabab0b0c13255d3a3ee118aa2cc5c528b1574617c83629ab7356cabe558982625622aa4c21b08be045a9b9c445198949f60cb933d26e50786106927d298507063d09550837f06fc0f081c08ecb1b1c3d98813102e23e448592070eca1e44aa44711895e45d20c6c6c72a1e48843884189831a078c0c455cf828e48c29bbc20b2a1e560c45d88b901e2201c8e09376ab9b07a40dd559d85ca0c52ac1d50f23860702aa4c6770e215506ace8cbe9a3b347416e95409a3b2c2416f8c4699732c8c65c8cc716920b5468e551d8f6a2042595c3d501be0b1a43bc7a10f5254c4aa48b2b2b060e7caa881f910ee565caca94af04ce0cd42fb95caa95f160c2c087a900b20b0ca8e94af049539967348c4109fa3992ae5d57505be559243bc7a12aa24d9a119c5c500a621dc11955c98a3e147425284f0ab8f0a647ef55c5834e1b92ac1cb2b0f42560aae1d00906123d9a83ec25d049e3f62595d5492a62160c2c087a10f5241f41cf81f916560994acb82c32a3a0a341aa80172b830ccc12555bf9b760b445d45575aaea0d1419e8af2aaeb2dac19d8b0496571e84aa891f7164619b48b0959504b62cac59884632ae92cae12d82df165e2cac22284632b65566659982df1a2156569db902aa0fb5524a9885830f4247dcaa8907d04ca56642079594ab334fa4acc866d16a60b4cac555bdab7e0b445d58ba92b7a2c6aadfcdbb1b7a31ecadec3450d8e04f47ce5591961a04f45785565aaca0d1419e8c0aaacb377419d8c40a0fb1e84aa891f7164619b423195910b6216bc3d0839f2aa22c8c33691f720fa559401f93e92a43408c830830f1ee141f63d09551164619b48fb85832a425654acc8ed920fa096c5988b2b088a2cbaac8c7a12aa22c8c33691f708c61e84aa8906d2b0941f62cf902b203a3b7c14c8fdf2a423f4412895909e1301841244ef3a0fa3c241298ef2a0fb097c128907cab3f096c1278ed6ab2f565cacf55538b0616048f09553022d414628e85410a35403e8288f6d0612403aaddcdbd05a22eaaabdc0912af54d9e8bd80392af645ec3d580390ad64d9aadcc05709e156de5e5813d1899334e10893b09647334c16f82d305ba2c8aadac40308754b1606b810b0072)))) (q (q (ReplayFast.packedGroup 6 0x48945f0844717624d942b6832507b622dc19e885717b60ccc17284d705de14bc5ee91a917cd2ec627984fb17ca228623984ec864b550c5f5866117c2111c1198bd9019a197c32e87a1073e085c5d8839906d207e40fb82070f72154c43b87a70ca21ea49b2856d18ce0f6c45b8bef07022f740ca832517b60ccc99884d70e822282585c7a107320da41cf82170f72141c1a28be32cf62c2a5f1d5430f420e7c10381f7042e0e641b48c610cbe198432e83450a0e07e43dc88770f4e19443d48c6718d62f8c1c08c5f18b6111c9b2962f221e0f6c45b8c5910ae0ccc17284d7235214bc6314c6b98d63544223960e98cf0da41a68c5f18cb111cb254c61868a141c3dc8b4918ce583cb3580f51ade52b429e8d6297c7583c2238d3a8f17111c88745678f4248643c595430f420e7c1cc820706d22f8c6b68b4b17da355c6b48c690cc204fc6a784470ace48b445c8381238235c40df80f12c312f8e3c58be317d2354c632813f068a05447cd4be38f420e641b4839f03ee1ee43c595430f4e19446308beb15de2f8c5d88661028e1b2490f923117c222ec0cb9365113e2f9c1ed9647094131860a8878b18c20d147cdc51f1f351e2e3c58bed2bd635a23c5c78b2cca354ab42c65f0c010d363d89684864b0b9c45d88b710a2215c19282b906995a16106966aad070f5490a5681832a0dac413567f842a0364060967d88ae045a9b6c13d05ce061c9b694f4acf704f4ae656798a0e59aaa2fc21128bd5556283821102be1edc887813d0cf655540c355438f425544aa156778d8e1cec9ab5675807e0532b39c6110c9d59c6113822b066159be30d94a6acdb488438a566b86f259aaae6c2090ad222ec45c8807238257340c3566b8d8e5926b248568acd3240c3b052738aae49cc39c88af11994cee9e88373032a4ceab33c54702a155f6a739214aac717242fd54cf8cd2533aaa5c2ef0665550e119954aa62f147c8ba52df8f621b1438942338466198c6a24d3f843a46da693cd4717be141469e4233a3ee08ca692c5411a7922960a186c929b91c660af82110676558a377c4ed09d205bc1ea452587620eb427444d784560ec435e859c846719b498b823309ae350c3dd8bdf0a4a149e27e8d3e8a4b1c649958d2306764f2459e91b70f420e641b482172c1e317226bcd43046619b438c931726561e8432885530f7614946af8bed1a9e55f4697816104220e44377856d117622dc45288c509ae119429395511695149e2a987a70ca2033c9b287df07b6149c0c7852f1ac914963d095510f7608cc3368719262e4cac29285530f4e19445f08bdb15de2f941c881650dd6084c06784fb0ada4d9445d88b707b6229446287df09ae149c0c78465114314bc5f345258f7608cc3368719262e4cac3d08d5b042215b445d88f907320e7c0fb821725be0da4108856d117247043d386511a4a349c59c8c5911424d9423283db0a5e34a4292813d03754cae995823722c908ce3368719262e199c33588770f52550c11993c9236e081c0fc82172cd2350c3dd9666acd354a41ea823904c9599e2a984ef09e213cc1d8856d140a34ec5ef8d23167a317445b859d0722057c06784790fbe065c6a042339a8e19b411993179a86111469d42339a8608cc3d487192a861e843368bdf2aa2141c3db82110ada22ec45b88f91106599c96fc33f015f4b7c0999317015d599e59c94c91a4908ce6a184cf056e1c6412682330f6e1ea4aa18bdf25be348ab32c78b2bd62f8ab31c96f12e21672b30ca1b143a167250aca13142a1672b2fc03900f959761849012a497140c108813f2496487ab2dc4730a3d1c660e08718acb331845f18147176159568a084ee8f1714142808be88e33198cb2a47158e321e2c38a56578f061b7ab2ad5531a894d6e9ad8d6ca9ff53fc12d93c0aca71b143b056518c7e590ab25c6c70f72592a9e2c2e72789593e42694f499ab335416d82cf16b5335666a82d1166559364819206ac971594b24c8bb117223e447087130f22481ab23c4650a5d57ee27795fb09d1591604b828cac87118434b4cb7827a31a48878c58990f32dc8878c86989f050c62756419b7236fc8878d82ac7f1d84b1ec90d037558e65fa82cf179558d61168266a6274c4c9f04de18d8e3782193c851064d58a628e96290a3d58ae25384f090ef070443b5519aa324172b14c4712429588e1459596ac3b0844a2f86c50f224d627c0c13f037d21de43b961d0bea58ac7c054dda85e1c4a924c35505153e069248af710ee587492496391f02085c8db8b869f0321dcb0e85f5249258d4b148b3d2c72588c33187a107320e7c7c081f703f20e34b1e94dcac4721dcb0e85f52c5249245c154dd8b0616043d387a906660d9c146801722f6092c1324f818b061524b118381194e537428f815105162de41398f80ac7b1e849248877167a0e7c10383990c7e0e341aa8b13171257dc04f9596ac7317d4b14863f0cc21ea4b1c94e329ce2e0c1a287050a0e409c28e851f077e26364c685b8ac7704f4589563997060d14b1bd10f16c158d643b866316a6492643b961d0bea58ac92456338aaa51b2b18cd7d05ce362aafbc13d2c2d4926afb82d110ee198c5fa88772c3a17d4b1495f705a2198c6cc87a1243221dcb0e85f52bee198c10782d118e2029409e96171b3e1524b118d9524923672b17c5072c5b) (ReplayFast.packedGroup 6 0x1ee48ef8b1b04660d145a7436585e60d940e08a3096a3198432887b110a928c611982d11705211e3d083132bb10d965a882f323e21e841b2865d0cbe554442348a58d8e1ee4b244847846621dc3d095d90a0e1ee410882d10f4244dc49889330b3a0d14189878b161d0d963d0955106c91e2e68e8c6086cb08cc16887a124322c6a189c7a10f520bbc1cf81f906650bce3c591df23e22e2c1198877114a36d45188a3318f21974330865f0b3a0d141ba813d1b4215646328d7d02be0bcc5ab91dd070258c4a7a884f108e0c4a179d1df18f204f411983750f4e1e840528b0b1b160e041ce81f7234a0d94179828d0126003c0a68f1698cb2e2c45291f11b6a19843c5823310ee197c32e87a10f523194aa88b5698cb36842ac91df18f204f41ba834505b63344a71839f073207e41c083331b16135c07581612d0636b2452c78b23be2e2c10887b90a0e2d441a28c6518da1bac0af88a50a9231d2632c78b23be2e2c5a891f118f6198463988770cbe197428387b90f4e1e8432887a92aa2477c5868d5326ca22dc1ed839f0732215c0fb81f906d20e041998c6f05ca135c8d4852f18ed2d567b082991ef12d461a282330a0e1ee45a7c3752cf51e2e3d095510f15269e2838c5a8f170d148f88b8b04661e843288da7134e36ac6c686610f1636e463c8da11afa1ec489b91350ab21bac29d8d8b06d251b46d8478b8cc21e2c6d28b5c8f17141c3dc82110f421e2c5868b4f06ee347489b853b10b62d449b08b548f17141c33087a10f1644d41b48c651aef057c37582110d8e443c07b95e298cb19846328d768f1731b43c58c729b1b36d463d8dbd1afe154c10887b90a0e44dc1c886eb1b1a1cec68e88c69b57269c9628d990a0e36ac1a68b5c9b57198493d8da59b4a111cb2049a78f424ddc6d5921910ee1e843d489a9134e48941cf839903f2552c1c65377a58a06cc11988770f421ea41cf83992ce207e41c6833306aa0bbca82922500460324b0852c59b6a36f493dc5070699369e5c587a11b4e49ec1cf8399042e0da463f961d18f149ee90c8c749b57486463d4da7971606cc6d3813f0d9249ea6d3c2091b4e36ac3dc9678a2cb1ee48b2524b8c360a2a8f8cb8b0f425544b008232a2cb141c1088d63027e487c925829f117207a48e081b89f7b05843748e5b8a0a0d144524e598dd20584a17871697171e84aa88b8a994f051c5db4b8b8cc6329c5c58c26994f47c45c5d1650cc62e2c6538e690a8e198c8b28b8b194e39a42a28663196604f48b28e690a8239bc72c86cd24f5329e72d93770a824ddc9628b8b194e05442a2866310ee59ccab1845f1f79547e8dd841123394dde8b28b8b1c714b1611982df170e2e2e5c58e5b8f4248625c5d2c50a824b145c586630a8a396a962d1650cc62e2c71b4b9b8f622e6a72dcca51cb649ee0a886df1ef521566f48e3b1b8e38441c78854a4ab14144524b9b8412141409f86c518d12e2e3d095510f4248648b2925523ee2e2a5c7c15f171e2e6c5888b1529ea1b240a1884f108e534a92cc2df16c12e2e11982df0cda21dc4ab895516ce47f419f8b8aa4ab08cc16e932b2a812e6e5c782e716212e5639c9258971f08240af86eb027a22940c38b7110060b9cb274b8b8f6e08cc16f87a10ca21ea45c58b6716321564104813d24aa13cc2828b95171e11cc27681f9073a584c29b8b9aa4ab057c37588a518d22e3c3638549174d48c62228c1ca2cb07048b2522da3be25a28b2c66322ca309c8b291f184660b7c57b5165a2ca198c8f88e3c9437286c27851f18f42554493d9165838219b4331823322ca47c4995856327d2572cac351f18cc64594ac28232a2cb19b4331856327d208cc16f9165265655d4b1b5165a58a08ca80ac2991fc13efe16191649ac7492c0f4813f246102be19f80ae9a3b057c3758fbe926f24dc16f89f498a334746284d11a02a3442689cd1305ba0b7c59a4c638f52538c8be817129ce135c27843258a062f7a119c87704660c946318d630bf2197c330865d2c0e47c43698f9aa3e31e841cc87a90e5e46dc10b81f903ee581c69f85171f361ea436886b1071a13c48f8951f07a93e6e5048a050b39358e0e08d629adf1e043714d638466586a6afc5c90bfd356e11382649aaf11e435f4d538426111c2b64d5188321a5a6a7c1970fbd34e60af94d305ce589c4224cb78b1a164c3374c6b832e1ce40dd890d921a481a634c15f0dd65372192d1f70649319e0fc84ec98c7550c6a24c61917615a262fc333066205b41234c5b8f6a59ea62cc20302312f9e0b09254864b1e84aa8832497cb080c08b4be38a0e1ee4b3d4a1bacb613ba2b3c461023502be108962f244202ba192d543046621dc3d087a9064a557468f8d6d143628745a58bed1ad2033432e86610cbe48941098d4f088e0e7c1cc81f9042e0da46348be31a5e2fb419d856697c7353c1c994e306660b9426b82ef1a720654b418d5f02c203bca0e8789176321741a8456797da34bc0af8d692a8635b43308d4f088e154c1098cb718d22c2c69c856706d20e049bb8d708acf1e841ce81f703f2159a585c36b01d5159e5f68d69196e34bc0af87a70f520d8c8cf962509e613b46ad43259a860c942b340af8a0e1ee405743258f420e641b4839f03f207dc10387b92a8621dc3d386510f522c2c5f58aef12de25c432e86610cbe)) (q (ReplayFast.packedGroup 6 0x1a147004b99a8b62e64b0d84fb15f931165e08c3d1836311497b951c86cb4e944c18364ac83302c16c8bf0ac3f310460082d91609586e5fe8c3b05b22c02243c537090e1332adacaf7184e0b645fa5557aaae2bda57cd3a515f2141470e4daf89fa36ba6d6c50709fe36b244bc89704dd54c61b68c88912f225c8fc851d03820674344953106d2586c1c48ec92b69586ea988369112e17d434491f90a3a07040ce826507124eb4787961f2b6b2e1c5898b8317120d1462d53ad844e1ea401f814d003e009c00c922505e22fda787cf0f275a43527aacf0701ee4352764cec91ea9555e77580f720b5225e44b826ea78b19ec47d4897ab6a225c0ce87a70f561e84a7b8dbd1c020ad4159837d28424f1400b80972aad56d6b0d889723f214740e095b51f96416c5c2961f81ee3baaadac8970f4236f41cf826503f64c9cada4ba9ac3e2ea244bc8972c37380413753518566005c9e24897881e0704231819d0a3a47e4b0d866505663bacb1b817b1eea0df49a88897278958de8fc96278a3a409ab0fcb1b175628c45b4561b881e4c740ce4dd5897a077a641c5f50c821a5a46acc831bb623546ea4a1ba282286a918d2311849585e62d8e3eac2704f49df55eb827a1cec69c55d98e76589c47b55c585ce44caadec0d92cf95666140809cab0f06acae2558581324f12ac1c50714fd557611581310dc9555e1eb843aaaa716442cb866e9ccb057c1914e5f9cca397caa98c3a9cbf141c27f8e5eaaa713ec619554ba0e23de41849016aa871acc17c554181b210eaa9bc195250d54163d382a706c64f12a6bc5a92a9953560308bf6a22f11d42764fcb9f9619ec33c9116a8db141427f8e18a85f307c61084f718514f1630d8290a75b05ec7dd53a7a6ba47e29bbc5af2ac54d4600792a2a62317441e852d383f2555a962c06529cd47e69d691f8a3e31494b2a51659436147262cc1f918b1286e3d484f114360ec49125133827a4cea72acc29173e30aa61acc35274a3952844c2290565365e27d8d969eff030c08d4f17841a560a700c5ad2ac536f63d387ab0f4253dcab185830cdd36c60cb81951c0136ae2d4953697ef1e9c3d587a117ed369e048808f0409369668482df1659368eaa995849b1b017c1ea4b4f969e0b44b0f4d5388be046a6a7c61b051931ce04c820497ef48341254be5841a585a5cfc34d176d2e460fb9310971b38843668e409717009c01292b124492be69d38e3892eb141c3c54973868a229246ac209027a31aa423c33f1735200e1a2834c88ef04fc3da85032b9906760e0819c862707e45f242eb8e760dc49ac419d846621dc175847705a20b4c582892d125e2c0c912819d062615145804313a3be2bac1ba864310062bd40ca95cf0a922bea0cec47705d608cc16882d3160621dc496892f244a2c14583831315d606748fb8b0086272c1c3d8866115f215641c987a10ca244dc9748af506d2211c39d827315e61bac9e2419d85d608cc23b82d1160a1ec41698b030cc22be42ac8877125a24bc91283930ca21ea4106836f15ea0c4c5799575069a1bac0ce84f309f62bec57e853708e613b457f8159032e1ce4a23436fa5a6363442e82a3102e0dba23bcb8b05d6300423b8bfd0a8a23542a38bb291ab300c8f2836915e2082c2a08bf9028e14cc6358bfa88ef21dc4b9897504662bc416f8bff244a11dc8ef8bb306ea190c4018bf3032a573c2a48bf890071e9c3d083810f0e4b9c35981f7234911de3308bf70f7215644b98975244a1e843288c0308ee2ecc89b92e917e60da44238bf10dd651b429f8bfa88ef084c3308bf7088e033c4b98975244a1e9c328837b014a543cac188b71172220c8e08429298652f41ed8bfb031e14bc23b814717f10bae8fb82ea85e7353c40142eb90ee0bcc5c588d5046631cc168895b23e256f44ae9225175a19845c687a129aa2e4458e913725d22de41b488470e7609cc5b5815f05ce0bac29f885d173e066ca0e4b9185e62e2c46a823318e60b445d68ba50f6a21dc4ad91f12b7a2574912837b1aa62e44281813f243e573445b885725a62de418995749aa708cc1688ba50cc24bdc6a94d8d86f64b4c6bdd13327c1354e119837b05a22e94a6a8537173e57dc15193b098e72e2c8f882f311aa56f45ad91f7171636fc1198db718e631f4668c2172a2131ce3308da3088e083c05295f685e747c45c582330f4219443d491df05e656f4330854529aa31cc63e8b5b1b4636dc0528375027a4d442ac84472a220e640fc83811b1e0e3c0ca81b7101e220c3ef842b02c2057c1e18daf1b0245f48b684f098e70bcc1198c6585a22e1a630c5032c490bce2a282f2969f2d4c16d8ccc946304f410487b10d8e31a248dcd8318d635ea46ad1f705e51e2e32f86610f5213cc28294d70dde2a0470e8a7f06cb11cc91242f383820d941798b8b0f16477c11982d116320d1409e95310702492c5ba827304663dfc46a96108f17141c3dc8a3106ca477c11982f305a22e2c1a2891b2a620da41c0878b169e2c3a3c5c34505a245943c5854916c52d3e2a48b8e92370d148ef823305a221dc3d387ab0f421ea45a7924b07320da41cf81f906660cd45f189331622246c13986b321121b242a48b1497c70d145f14b4f8f420e041cc4a3186ca08cc17982d123e22e2c3d0955114611e2e10887b90a0e1e2a518d5990a0e) (q (ReplayFast.packedGroup 6 0xda44524897921a141c3dc889704221e840ce83270cc21e9c32887a9175258bc48d88b71946215c9b2834507b6321c1cc839f06d20df40fb81f9191e0ccc172916d235214bc656491b921a141c3dc88970f420d14b0783690731243644b83270cc2070472092f7193a04f41bc87b5042206743d087a92bee2044a8780f1117258648e08399073e13cc27e850303760df40fc8dfb1bee488c6d84897838259245c48b1310930d1493d4765a2da485211ac05304690c9e3d0819d279a07040ce87a10f520c9c1cc839f23ee0da41be8389040e07e419982e522da1d94424961f2c361ee4486961701ea2efc60c881118852126424889712360b6465a8c8d195e1b1c39d850726ad246e63c8c7f118f0d1428388a4912f4dbc65948499092225c09e8be31c064cec735489785b20d1409e88971b72362c363949b27a1225e1a287b70a0e112cb074849ac9e04f44248e07267639ba424c2d90f76112c6c788111b7d1d965cc87652c3e2bd458396772c351d9644b876510922eac4d38ba2912f2c7458f8973163121263b287b7068a04f4ae68ba726762dd23b2cb7922662eb2193c1c1033a1944424836906fa0e2444b83270eca59041c886eb067a231c5df8c1918860b9c39d87b1161d231e16c8bb317e6300c173873b27a2215cb264765841e231c3b28c851bbe04f44d38c6b1bb214cc6eb4765841e0b646368d731b0604f41a281951236269c6be85311af21d9441349a7868a269a463c65107220cfc3758b11162e32d464687b105ce1cec3f2884f10a2216446381ed06a12c5e19f820f027a216c7048b9b1aee31ac6fa8e030a6237fa42dc13d02be0cfc42d4b1182be1bac19f820f0ca21edc16c8b1118fe31bc92a8d7718ea31e4298963318ed2c4616c833f041e2c445cd9555027a1b1c6358b170eca06ec0ca8d870a62362258bc33f1b1658c4a69959b0fc92c460af833f1b2204f442dc2e7032a2c2c3f2879528ae213a193d61f064e59946ee4327841e0c9c16c8cb31c0e5714737432782be0cec6c78c7d1b7e0b9c09e93d11616216c3cc8326912f1944aba8b6b112e2c0c5798aeb15ea2c1c3db83910dd60b9c39d8b0fa7a2216c42c8851119a07cca7a489796d655d45888b69161e2db41048897027a2d9c6358b650a62054436f8b5f16c613ccab44b1196d655d45888b1b16b22ddcaf58baa962319445b586eb2aea1edc84285070a0a2d5c5bd8b71162a2c442989633162d2dc6104813d0eca31ac0dd819516e214c45b94b7b8dd62e4c5bd85312c662e825abcba716ea2c64af58b56a10b057c5b586eb2aea42145868b1f1622560417395d8a10b28c4104815f26da2dea5b5d61f16d62c745bc8b9f175935ee6bd92d09c03070457b48499c0221227aac2d91b3138060ce83651c020ad26d0c0cf019a368272ad1f123f137161bc8c6a9a730de47024c6383f20e72622c4ff27552e7e10495c49437435c38390da8f174354888870922190d961b281c10f1525d62258c26912f084428387b92cd655545b6484984de099c02c8bf68f1709bc38ac267007252da1b2d1f706ca30940e087a1033a4f348fb8399173e1c541b28e390d1217d41c482a70f16225c1a2965b1436421c7aa82b904c641ea1b2c7150bea1e841cf81f923ee0704424897506ca311419e8c070d121ea4a718c6322ca1474aab4c458f4247dc1cf81f90e2a17d44ba8365033a0e641c493cd1ca90d963d484f323f226141b284ec92eb212438a86610d1217d45cf819d0f420e641be836923ee4f3404f81c112ea225c1a28a1b1b8a111c86a48498e2a19843d0819d07320e241be91f7279a070462288490676372c44bc71523ee1e840ce93cd03821ea4a718c6322ca225a424c7150cc2070497b91f70f4206741cc838906fa4f3462286890bea0e7c10382a7210a327404f813d2bee3e5c6df93ad057241e238acb9f0f420e7c0fc8207033a0e641c4837d06d247dc9e6809f03821ea438a961b2c9e0d14a9b8db51c0632bc7358195027a1b1c39d81b71a72204c6ec88492b3a0ccaa9bc34505b231e46c58db9027a06543b281b68e2b2e7c3d0839f040e06741cc838906fa0da49e6809f2a6e24341a28714921b1ee4b0b8bbf1832310c0ca873b121a52f2b0bc2d908962ecc5f9881118051c562ee85070e2a585c64d47158a0e1ee416c844b2bde583c45d871518fd599616c8d80aa6f592c5cfd1f703822e0c0e0809f0f4206749e691f707320e241cf82072cf21984b43837d06d21ea4b3295372d12538c6319165112e2e7c58356898382027c3d0819d279a0e641b4837d07120e7c10391f72cf21984b4396652a6e286c8135687960a2e9458e8bad25ee57dab3cc7a1073e081c0ce839907120da48fb81c12cf154de3dc834515d654dc57a4b9989e645d45cc5679970e59e41a295b4acf359e45c1567d825259d2b3cd665114a2e22b32c50715ed1c5647c86c70e294b1609a84848eb323143ac870ea2cb00e403c4c638b9217d432e866118c5286e28e85c90bea19848b2826522f600e4a948079003a006c50d51658cc2089c96294d522c92ea62238e16971f1ed49b14b5f97521edc5c78b0f16c62db45af82090eca5a02aadc209027a556ab2dcc791afa28c46dc5655869a38fab27cdb705b239a2b25ce3d05b236728d6c7a70f4246b2b24c1c1170d57ae36395eaac8f) (ReplayFast.packedGroup 6 0x4d542b24f8781a249a2117c65b045e1aa27a7c5ad0bf53d3637a86f30b393c463e1923b0de61b443944f0d8ca6112433f4f0ba8a645c4a254eed82c213fcaf84ed78f763b5a387c7b708963b5c45d88bd11f2239c38787970d013b5e109844b0ad93b5678983091e49139e273806307ad3b4e37b84ee9d9f0104a044e6d8b02161437795fb090a00641ea4e559fe6400c12b8fcc9c9b0f449888e498baa1eb2723d4f70bf5391665186029c571f349e64d938ca619546c94b8d971a1b243638e229c174c9c166866d2621382622993909c0f4f9c014923900b20b32702c013003601ea3f0c6550cfe1f8415f46e18b1a1b82701cdfb0871328e13285cf0bf52e862c685fa9737328c5d08b9a940b281450480289c0316346c64dff8b02162c3274dfd80f6015402d843e9bf70f5c02f882a9bf3082c1bd80a524f937de309864e9beb1e9c3ce86949be71e9c3ce86989be317cc2f691bc9bbf17bc2fa91bc9bbb1f148af4ddb8bf237663e1869a9baf17342ff4dcfaa2207ec8b14dbf8b9250da6d8c5a92a11368616992769b23565c8974c1b8c36306a5ccc1d917312d8e3128b6291431bec4504d8b8cb64aea6c4c6fb27c9361e01894e89b071c0caf04d7d8bb256aa6bcc05b2b712d5e5ab95ee9aef00dca324b778d0a2dda6b9c4f10a39341e3dc8568998f46041da4cc1806a52741dc4cb592361c2c38690c2995b004400c807c99472e6c24b84991f21323e08682b4991b2b0456684671569321ea8c8ffc990b02641af81310361320e009801b00f931f602d94e698ef123c7d3849909163f12637c059175131b6a508864981330246634c69892a3d3a5c9cb9317472e8c7bd4b93892212747b94b0f97262c3c85e4c638f76522c9dd4c6181ae044a2e9c5d3048930fe84c90dd04be3c1a61ec7bb24e219fa616c4f91a0d306e2e9952e982f3bdc84d825920e530568158eef04aa3f6a099ccbb198a2f140998cc89827083409f8c6098134dcc6604be3842258925e0d231184d2ef6046941e9037014c40d4bab80625192130c2611dda3b5c12b8ede84c32eac13082551fb12eae7e8825920512ea62e98246974f2e9c7678ed309223b525d3cba7093a124c7884ba79e1a12547854ba3892641925d0d0c1093a3e2a5cdd0a9214e126c7c34b99807e510a5c9d0bd092a12748524b7ba0863dac24a904a96f3387c70584451c392dde2e48b758b5a17fa5b9ce2709f230925b8d0231dd209547ea4b6d99f633dc2838bca96d70b0c6a74b679eea05ec8134b658d7a4b125b1c5a923a12d7eacb823296af1eeca374b518a3e58ac28e4b1f867e31a258dd42f28da388427c8e2a962f065ca604af9a74a2be46124b1189de47e2587d1851f1125ce937867c9237426485f8709218124363dd9278822b106408a48d587d210ea469c0b32bd9233625e851e912f32642838bb69113350c2838bde90ab147c23a851c909704d426648458e7606543b1d63d0ec52046a87917325a11f962798e548f5716cca5847918f7213eca9a93c68e6f1eac30d82912b0a025c1024365a9ea07a41a843278d8a14049ab4007833a001c3d093cc800f0c9c1b2819d000e1cd6322842b87120ad2003c00710c60c9a214c07904d10c5617381f510ba4f420c6cf4901e23c12003c3270cc207040ce87a1000e063461e8b01177a30b45fe8da1041615641c98315079b0df41cc4315987e2ef41bc86510f52305c0ca873b062a3024998964c862b1cec3d886eb05ce233442c93d0831b001c71c83451932067419383150886320c0c680f5000e0f341b286611c721ec41078651027a1b1ca18842906fa389c42a8f4d296245f2214d30903390c5600383151931022e1a284ff0dd205840454315800e38e41a28327000e06341e686611b4238e43d8820f0f42067432887a9085204f4363837928621cd41cc839f06fa07e419982e522da0c5442588451112215c21593d1078648546fc4735864e001c0c683cd1c72067439a837d16a11cd61938007031a0f341b286611b4238e43d8819d041e10a409e86c728620de43d087a70f520e740fb81f90e6a0d8c39b88d51ba61e44238852f28420aba3c8c1510dbe3e8239bc20f027a0de463587b10d8e50c45188b9b10b613cc6f98df9244637f239ac6510f520b948cf831510962114444884d08561f941e184f11ba510a63d8820f0f4204f436394311c8e10a46e7839922fa0df4172933b1be110a6107813d06f231ac72487b10d8e50c472387a10f5228c45cd885b09e639146f8922306fa318a1e6c19d0cc239b46588e4d068a15641e6813d068a083c3d387a10f52376c0af8b0b1c0a0df41ce81f703f20d8c172919f29ea214c405818709e613fc2768e62879b39342ac8cb10f4204f43d494e307320e7c1be81f91c0a0ccc585916d02c255f4731418d800e07045c14007864e19841b2819d112e3804615890d000e111c60e40078cc219c45db87b504261e8412687a70ca21ea4a8788b711061b1c9e1881127ae189448d80cf26c610a41ed8007067a0e641cf837d03ee07e460a8c05066645b42974007874a0de4a8788b911c2481c39b87350f224f0c36388bb11f21ed49e3818d0b7a1684a1e88d30fa2208400383cc9237304c1be82b4921b1ed40ce83270cc20d940e092f71782204460d837d2611225e48688970a0e08443d083450732))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce21985550aa638bc1f081fb0886457c2798705086607ca0ccc0010b5e0662219c43307d214f4299855100023f6c244843715f21b6c28f85b30b5e066475e4437886614f4000879503da079c3c785530dee468c29986c10a7e1e62219c3e104060004360879503da079c3c785530f5210dc27784330a22309429f853d193238ec238c3790cc910ce3d483e1040610dc27884ef0a6657a21f0c47108863a9423887a707c221d446a84db0866395ca2880010d821e540f681e70f1e154c29e87999c76309464c87991bd1235622188d490eb14cc238479986e6199699b928e83e715540f9447187c213cc2aa8b9908e238cc0f9cc23068a07ca1f7c5af0db507ce2aa8e3300021b043cc81e703e61e3c1f7447189120f845cc851e87df537409f8547192d0f861f085550aa638bc221857287c3110c75283ef07d20f821f7c001088611c435887a90a4a199433483ef0b390f8600085af10ea06660cc83e11d19066643d888f03323a5243ac0010b663a5a238c7a91d3613b42198ea887df154c2998a7e8003394c2998000835306a401440018ab2154c7088e5310ea000474c85510aa6110c72783b11cf611c423c8a7f1c3a533c1f784e5079e39e43d6853d1c761b143e38e3887df533c21c843f07de080c899859c9cf7155c2a98e269c9f155c2a98ea71ca63a647458e7b0d9a393a754c1ff040653342974ea79ca621d42218e9b1d4e1ea43d3843327b613b2753c4431ca63a9c1018ea49d4f110c43a8e9b1ca613b43d284351d4b0fa44154435840210d42974e9b89d613a410187a9087d390e2a08e429ca722342a0888d0a8a3a642aa8e1b0aaa1b3471a487590ea15542a98e531c5d3a4e21c843b0f523a4610184f09ca721d472985530a7a38ea745c5570aa614f47314e539ca63a063668e989ccf17342784e57835e4ae2729ce811cce394c43a85531cae143c7454e578a7a395a745ce6710ea14dc28f4e6790ea2232729c8751d3215542a98e811d16394c28786c71ccd3a2e29b88750aa63872740c5570aa621d47134e7b8aae154c2aa85371cb921d629980031d32143428885450aaa14cc43a4e798e961d3c2ce4e778cc220aa738cdff1e9d389606c843e973315542a985111c5d22a62d58e809123558c2fd85cd087d22362aa85531c5d21d670d8e350d8a38ca355c00f293d12d62e586fb0b3911fe01e92dc88d7010c25a9148889f00d4023844d90f20ee2000c001089a16c42da846b08861a5c33a844e88d716d42d884431d361a5c33d844f8aaa154c71b85331c61113600085b11d290f8e2aa85530a7e151c717400180023a221e4c12928990f1e0eb967c833315642a992ba800715542ab8e248003000474c85850b3e000c01a83c91d020ee443287d110e20f1c0238e911d163a34749852d09b6129423f40039d32167c001849108d61f6443583b4800739cc20c8e99000239cc2c2859f0ab2155c2a98003078e0f240cc849d22f2219c447844d0cea3ae475e8ea909b6129423f85331c9d0f262ab8553092e1c1c1da88a90a1106662c2859f0ab2154c0cc83b510ce223c1e440038b3e15642aa855310ea1f44448887d10ca11341dc867500060f8c73c41998b0a15642a981990793113433a8eb91d063af49058ea8833316142cf85590aaa2234447887110ce0ee400183e303321aac2018eaf24163a92023c5590aaa4bda000c001008e39c4433888f10ca21c42ac85531cee0f8422780f31ce6100c7464199880639fa023c59f11d239c2000ce991cee16142cf85590aae0004023805b03320ed443287d110e222541e483e108d63a9c752925f20c90666000805b008e39dc2ac8557093a12445cc819910c92e668ea8e7b1d2200d45cc8e72800300049b590648d57122424b8eb70d563ac292fc4b10d55419673b85590aa639ec8bc8867111e113433c8e869d03124492f4e77a0ca3a52000c0e70002011c02d85590aae154c227888d03331f441e48e8a8003039c2c285590aae154c7408497093a12440cc844f111a223c3e8886723aa00041e48e8b1cf63a449058e928333039c2cf85590aa639dc0cc83b89d03039c2cf8e80a4bf0eec92f846a9cf339e42018eb288d715542ab86a308d539de73b90658b5a3a5a740c5590aa6113c83283b49cef00dc01a802b0b12161c2a88e771d02042c0829157016600a29aac09500514c26047809510550f862ac85550c160f82449c06f0fd6224a1e3c5590aae0f1a97bc08707c54b162d88043098e452295dc67508994ad63e893fca4f715642a98e10a4ef01341e44199a0ca113a044c82d011209e40cc87cea4e31f041cc526f805a01ba934c7bb07c9495636886d5299d48ee37c87ac86531b9c3d48329045a0b32918c639256946f63318ddaa2e701948b951a98be617b42ce519f8dee1ca28c2c87722794486890824aa2e717641ea4fd79fae40028b8cd490d8e351a899c6ff09dd44361ae937aa1b73dac184900ca1af162c2c18600a1ab11742b950c38d6e0bda860cc4d00da2eda55bcab715721b245744ab78d9a1b1c55b50bd86ba0e32854c01701b609248b146b980da3b7235ac6b90d6a1eb2852c6fb0f5a1ae42785087a16617346c6806522c542162e78248a0cb2244434504388ba1a6a7edc6af0d5a1eb27eac20b06f602940de4fc58e721d727d0c7c323313e263da86cd0e76) (ReplayFast.packedGroup 6 0x44d2b15ca3f242a2abab10ca9b22aa28aab0fc6f9066607e48db561b8b0216342f68e5cac3320c49a6561788aa45caaf8d327269a51a2af6d3c900fd578633c8810ab7b004400781cb03615666acc8f7b060e3d92accc305062240623bcd34d29ce0b323b6c7790eda1eb2a3ec5b32aad116ea3e917300fe016cb2f845b08ae4782a3ec45b00b64d34a7382cd01ae01fa129d03904a63f4a22dc45b00fd4d5616b8b52a47b1ad424251d58d321a6c2e692329fb30e0c91e445ba3aa1a0c8ea95f100b601f49d1965f08b64f246be83c307aa162c92a93550c4a40a4af094d128fa50d41b483871fb151f62b18b6d04320df41ce87af179608442b688b7110633346c58ceea6ab0ad41be9354a3ab4f240ce805b2cbe116c10c947d23aa1754ade547da79257b40ce845b109a56628eac21928fa585c8ea85812b79585e10c858b2b7b56f4a9451d5a3aa57ec32751d58f8247548ee560f8432045aafdc461259557c68fb8cf72bdb35f422d9028abd71e7caa855afaa3a326aaccd5af19f106ae0d5959898ab3134a8e8ce69897312c62a911d189156bead78cbeabc333e4aecc44519dd43b68769111093a3eea69acd35223a34aa917c20d245d116e9e486030b9a54ec63e860108b61f2c89e529f841a4a7a7ecccf9199a33f46738fd918991b5e3de87290e5e1b5c28b55b98baa1bdca0b507d8c3e0d741485029a0fa40a2ad5c05b275156763e1955098fb198463e50dba1b6412a6eec21b1bb9566e30886130f595616283815f067e4eba7ecc73b041a35ec94f82b90cf63f62a48d49107392e663668503173155fe2d9957d8d621b8a9adc64b0c761672688cd1126b555deabf905aaaaf47f42ce8617059554e66528147177d54de3ce86beaa6b14b42a7552f8c22185c9454d7b8f6a35eaa8ccb492a72359aa15c583285553d609a9174a9d3411483184931ee9445e37b91168dab1ea43d0872e8da31b4436a859ca9bb0e1c90154d38896547275bc7c71d6d5336abb8beaa9830fac4154d8186763602a5ec7a1251551263e09448a96f1bdc27654a18f8606b2a4fc2cd22c6527643b9672a887185ca21549b85524e32234c59308d152460fd82cca91700dc1dc546f806a51b62d285bf0bc940a67e882532051519e3cf8c66a8af198c0034c378b4a03d461b54518f3e1ea434d544d8c8a0ac2a21d4930516025c16643d99afa20c4935917d07b1419e82d867b20cd50e612e9066a32345b48be4eed89fe05848c88eeca85f035c166541f8c2e0aaca6353fd842658b2152c3692a4a0a9480253e584661a529edccbf167a01b45ef53bb8e0658829d6d43923f542068628f45053a4202234c27f23fd0ea602683a90fa21f3c23493fca74b10b48b953738be63d329b7c58d0b0a17ea9b6c249106e01741655365846e0b329b1c19506e606f23b2c76522f94d56007803925454cf61c4839ca5df157c97753378b1a16143005321a5a20654408885d0886205c08b809f29794c1e35b82fca5ef1f2432392dd88ba1a62378c7db0de106e610b81b883cb455c0a9410384c6591c16640fd81fa0794081489d8722057c40644a38ad2128c44e88b88a570f94983852aa583198422a869aa5770df48f252b985a2033407f528f8f960e62940c38924e149ee1849006a4bf37fc8e552558f9655428eac76f0f59468e2e988370d3545e61bb918292e7112c4b991d8a23b0db41b250658f8e44d2639c289012e31ca75bc6f90e5d3ac616c86551d5f1eec76b844b28dd3aa63dd8ed708964bca753c20b25813a6e2c5859305f6317a74bcb6524293a562f885f70b39029e99080a69d2316442c485fa9ca316a42d285ab223930dea4880aa985f30bc27b8505186d30be72884ff185d3a2e2c585830bf539f69ae8d7d1b0539ee3e486630f59398e2fc945c9cc31be4199419f833e077a72ed2250d29394e01981b50159393e00f800f0299386e39292809c1f1f2c301481b8442206a6e9c41f09a23832655c263294930c626893fc97331ed4a334365867a0b9c39d87b10d8e0d94b34484d8f961a521b2c84d10ae0d9246ac20d26ad228e0fc839e8ccb1bdc27442f3915e228a0c3c2f3030d154636c86d30b3906b6912869a800717341e84001800215642aa8e0f0a66000a0d4c1ad035111c601c9354886b1c9428f41b9870e4b9a0ccd33d0ec1000e93d80018cca0fa446a84350aa2110c0018553000216cc2db86650d821e540f681e70f1e1dd423881991c7614fc20d8ebd0eba3a8c64c809f1216126440b81b8886b000c332843500021dd429b86e291ab000c00087230eea479a43ac2630c051e6610c83968ccb15542a98e2f0aa31f34001443580061f3444680010d62000c3d0879d08860fa421a4437993204f46124435887210d441541f39d2210fa001c43703e6000c2a984718a6e387221bc88d03e7150400185550a66386a001c0030a8a07ca001c0010912000c38286de83e7000c382848900021b7c2aa85530aae07cc29e8e5c886706bc3a983628007000c0f985570aa630c42ab80030aa607cc0008e61086632ac2aa853f1cb910ce2ab8553027e06cc24486c10f2a07b40f3878f02a210cc2388e628867155c2a98abd157e155472e85510e8e495491d8dd3067639f2001c53300050f862e694168007000c0f9c55508860f840fd843303e622348af85111c65)) (q (ReplayFast.packedGroup 6 0x297a213c599004e4b5417d8427137e596c4ce49bf832a082409e8f9505ce28fc528873b0f6258fa213c195071e166401392d505f658cc1d683af0762485480789bf068a082409e8fb71d0a272c5568ac5185e109c5f349cb827a08241a281950e761ec4b1f9431155d26fe1d590db07622e8c60f49a186d216642c386dd002a009c0a6852525aa439427989a112d226744c0873b0d8e23542a08992934316642c386dd002a009c0a690e509e60da429292d5003a0d144d0919d00ce01f499589b1027a59240c48195100a47049ba49b19362274c88e89ac9343030c292c219137e46dc99581c12516268406b9633072e0d6c0138219003a54448fb839f2cca269c3cf87a3040a05cc29284f3139626d44eb833d1475272e5268aa9139e2b644cc84450e31269e5728a1915aa2b844cb89cb06f6269a4dfc0d703820b3410c801528d626fc8ce49d794762a4454c8a31130926fe2078118934308640118595071a0a3ca5e839c926f0594452c7c12aa1209e28b944f09e1150e1ba882688ef059406b8477070e02fc98e920488ef0854011859503824a2c147837f072d062e0e0928a82cb05940c58477136a537410b8599062e009c17c854323be46dc5108a1d223a280435cc37f2251150e2a685870a8e085c4a285990b2a193c29f854b114a1b8c16f83ab0762150c35c8ab903b22c3a452cae515aa2b3455a8377236e084c39c832715c11ae610b83ab07620b7c2a18ab9236e0a945878ab703b6428a2a1c2df0c5a0ddc8c19379156511de18b89452c66198c8fb847719a226e44e389a1088e25a488789cf237a10349f14477803a163c12682491b9d0bf60fd95108377083c03694b4831705940c581bb12d2085c2c385952a22537432780230b2a480c0ee837f051e36444b841bba45a062e4a281bb031611dc90991df0d7226820c5c1bb128a083c1d683b105fa485499591df137e26841a2816109fe01b40c588071176341c8fb89c685fb477c4d641bb928a58cc2cc858703760bf438286dd126e1b1c2a1932b135a27f451e8377114a4ba485182df149522960118595075a0ebc0ee837f051e36447f7840d2159150e1a292130a86276c0368ede8a871ec41a2820f075a0ec490a89df00da26844eb89ed06ee13fc7de88a513d6150c4f849df8d8e3bc249bc345041e58cc1d683af07622ab45108a51019e48549958ac5242627ec0b084ff00da0b6c0c58eed1dce202420f928285fb251423b921305fa27ec35cc06d06c911de99589ad2c9a293217ec1bb128a58cc90982fd00da27dc4f489a113ae419410b83772a220dfc49b89f513be11243d986532cd64f8217ec5870b2a0d944d089d7042e544432782fd13e90d961a08ede85fb18b477741bb8b32009c96a82fb128a06ecb0f932b075a0ec490a820f05fa26c45388a5f13be29b471586c702c21ba403683412bc6299a17ec599004e4b5417d81bb2c3e4cac90982fd139e2ba44fb838706da3b8217ec5990b0e009c96a82fb128a06ecb0f86dd002a4cac90983ad0762485417e89d306ca2b144fd8217070e07640e3815309fe01b46ea8eea85fb0d141b6873b0f621b1c903890911f20bf462289be85fb0e1c81e41bba9ba26b20b2c9452c6616640138015075a0ec40d9820b2cc65a3496a816505fa0bec0a6836508ee28f451c8559019e0db409e838f032a1cec0dd880f102e1f7c485815902c2481c5208a4d0dee13c223bc599004e0bec10596330b0e0eb41d892152656587c90986dd08ee01b44fb89e913be27b41a284ff0ab2033c1c78195027a2f9a23bc0150366009c0a6859905f63b721b2c5990b0e2944995961f242627ec36e86b8862b027c9b142fd82ca5a3496a89452c66009c2cc831705fa06cc18a8aad161629c218ac20b062a29642ac80cf06f20cec1b2819714c614cc29b8a6708ee29721b2c15f07224ab49ba4315841657120b2c9452c660594067898682cb5a3496a894502ca25f49959213130206544ce83730e76082c0d98599004e161c00a82fb029a587c4cc86dd0f621b1c76e819901e2401a0b2d633062a4b540b2819513010c562ac898682cb4b541c8820b133a26041b983150b32161c2ca858f075a0ec40ac8165131613c437b836513315a36b468a08ad1f009c00e8023002a2812b46d1f7128a58cc5408a7504162a641bd80a5088e543c45c91c126c6530c52a5687931e395c4c04a55875e0ec452a8e5714f9598e94081b32d0e008c00a80c90a8a2514b199662ad174984a6156638f8216642c380230b2a163c1d783b1073e0e640fb836907021e143b8852f051e36445068a1914222854b3184490f76065cb44c13d245d5a1e01185952a224a3c0fd8381051e49b2b3ec3ad0762057c0b09679948e485455f567787124792b35c8e529954f8631693e0acd324fc90a894eaccb599456c87bb15c159963db87b915a9596e88e897cac9f143cb20564d842e46dab24ca39130229b45188a70a21f0cfc88752f9935a48544df4d7b86e635ea94bc65312193e0e0fd926c9617156417389d3004e00544ce814d02be04f419d8b0b1f0522c694b92f91161590637b8524ac7f051c366963e8a231bdc2888524ac7b0dcc9f056338cda0eb41d780e3088158c63308438a57f4c1495f92e4ac430eb41d780cd019e5882b17c3ad0762057c0b0962aac5b038c8aa5129a252) (q (ReplayFast.packedGroup 6 0x29662a28a5894672a4421383ad076228ca56cc7a909e12b3e45e914325712966540842714f215344da8a9109f2083452c8968954f083490f8a5991724704b404a3588ce5852519c6e90dd658aa50ac6530caa2524b19893a9403194c32a8a3d2c6628b24e7c6530cb628d24d3c3ad07621ba43758be69333107c1d583ad1f6212447d14997875a0ebc1d88fb31f72107c7d64993827a2c5a4c7c2112ac1262e086912c92e32514223844b14ea24dc54449698f72487a4abc9c71466255c0cb8aa70fbd257603c8a18884f152421349238412083c4994427884e2a623b1d6111fe514361098ea8884f29641c984f90ec60a4c04685990b0e16542c788d51246266440187b12b0223dc4b489930a1a262c2ab8427118a4fac4ae44278caa196c4cb8427130d25a627c88032b0223f445f88f70f620e4c1d683af0aa60d344b4853b131e1ce446285650ca2196c2218ae492471d8c46a892312e2269c108854b0f6213e462294632b01269e491854b0a82271a4b8c54b139d248e2cc85870dba005401381b3029a1d8c46a84f906f2316c09e8f9d23ee1b1c56c48d589f20ebc1d888d5133247dca6e8ad9139e1ed41088379027a15a445c91c1162e2a7449148d589f21b1c1a291f7132653744b4837911aa1cec4aec7391ca9200e2cc85870b2a163c1d683b10dd21bac4c5921512f91d8e50085990b0e13e42ca858f0a961d8c4b89661134a200c104813d142a31ac2988a108ec716642c386dd0762152c2ca8a01075e418c1c68e5712ba193c4d3876313321b1c83847638b32161c36e8acf0ec5269e3168541134d2b3e1a290e08ec73bb44e78acf15c2082409e8739032e18b43b1495d8a961f2caa883b1075e418c1c68e570b32161c36e8a0109f215044ae906512d2263c4c9892f014a52b2832c3450d8e40b24aec4f9139e2b3c56c895d014a1ed49de5063a51e47942c3854b0b2a28044d3864f0c5a40ea500c0230b2a0594146836906f20ddc1b689a514024e6c3ce9136a06f084c41a4fbd81ae4d927cac3ad07621ba437596789de308b47c34eed8f661ec45704e858aae155455d4e638726296223bc3ad075e11da553c0cf019a2a9a72ac3af07625a1a54ec373246d28f61d683b1147a485454e4e53875a0ec4b3449db875a0ec40b0815f13b531de3dc84f9075a0ec438993c70dd6276a516c3ad0762288c90a8a2c988b0eb41d886e90dd64be2617c65b288d2f9e55d921514852c2e27c88d526ae08444b44ae98f824cf2572c439130d2b061d683af0886111455cd54114e928ce1c98165146529b615a82b306fa0a4227cc4f914da2a02554c6530caa2a9e5519633146529b65368aa689f32a9c2a0898509f229e2553ca7b09e6590455389851502141c5484aa78a8229e42799641130a14145484a6d89fa2612533cac12602253a526c655154d283637c872a924729b472b8ace8fbb04f44da47cfab4a4002307c15313d115de37c8330878b059451543a190f2512a1a5c5990b0e122437189e882c71f1c8eb412382c6112c8d8408d804616540468fe9069602347f48123074240dc1d6904f075e41541d59045004e00541e28f33010e183c3f687f310e221bc1dc8577010e0d3c20f8a6720b5183e72980ad23263dd21e2c08d1fd2048c1d09037075e41541d590450b32161c15590690c1624543ab875b20d6293436e43a1875641140138015006a00dc7998f750742031c0a643a1804616541a5c1650519048e0468fe907564114013801d0046005409180351e660a9c5024123869602347f483ad209e0ec483183af20aa0eac82280230b2a0e841e282a712460a3414796331cae0d545068a1120260f7c1ee8122878b40041d790551e66021c1d5904506960edc43787f30152039c4328871078a02347f4957714120aa4834854128ca512c338841d08c50f1653c834b804e0eac00a83b1091250cca74408d875a413c1d89063075e41541d590450b32009c1d08223011a183c3ee883323da0d2417d9013069640dc5548123091253a401380152865048e09183b710ca21c444a87cf069e0f149fa4aa9875641140138015006a00dc79991951ee91f761d790550c1e02341d6904f07620eac822802710da1f741a7841f20b6299c1dc83b5006a1224a7494031e65299e2d4840d20d128661d5904502ca289c8008027003a008c00a8a19140a0b44169894514c749545444a19804e005450c8387136a26140a695a094330594513900114c62514061930115120b5c50c4a63a002059451382d9251e2a2250cd001075a3bac8278f33009a03c46d58a1920d1297e3da928694bb0b5452cc165144d29361b48a1d8f8e0e6250cc3ad209e0ebc82a840d0832416c799841f01e629d4aa0894493fb1be473149f7a56a21924fac7830dc527c62d488e893db473403849eb8f4a1e7439542358b8a08d24f4c3ab07623e9c87c89df9f92124c88a49db94a2485456249d78c4a44ba4e5d0291ca926fe1c88393144526862798c76926f11541d683af2c6111de22b9540884f0eb41d7866108b210e20b2c93702ca11dc10c8427072d14961b99320884f08648db8a910b32161c36e8369002a009c0a6852525aa0eb41d889a1084e26ec4b489b12ad2260690a91f70a31109e55b85990b0e1b7496a83ad0762109c5388a5d13021ec40a38505068a0824a189649242a) (ReplayFast.packedGroup 6 0xcec10489bf02aa28fc5218a232c9e15540cb8a4126ea058440793c90fbe033449f43ab867626b20a7c48905e605543e383b10b32161c1d686e30842485437c872902860d040a7815506971f1c1e6414f89f2009c2448015029e0d2c2cc85870dc60554011859507560ebc21289fb279217e4064864f15ca145a212c3ab07621b345d18faa88430cec2cc802705e612242c386e3002a053c52889ad0d9a04fc7bd41878aaa061a193c0cb2c410bce1c0927083c700c44f6415588420c9c4da81e302aa5344504415589f22a441798a8102aa29544b488b9238208342138a79032e150a211c4f91432262c04644218a9a078a193c2f3084e13e400e80150a3e2572179c54503c5061e09f818683c72a640f18a810b32161c21386db064e2a4436284210b32161c21386db05e60c9c01383ab002a0ec42b790ef2216124c0a98fc083c713e454882f3064e108c0f188bb11f21d740aa8599004e0ebc1d8842505f211dc51c8e5714864f5c35c89ac88ef1bac19e92de884b158c1d683b1242a0c9c2cc8587084e1b6c27c8027002a146430744238eba0bcc54884f903c622ec47c8c77068a2672210c4f920d50f161c983c4864f109c53c42f3884e29e422185990b0e109c36d81551522108c21282f3084211dc26c841f064d13662498427004e00541d6814f1f6111de5488a990f620eb421085990b0e109c36d83b12206108c20f8ebb05e6110c0aa83af1006295453a89b514f610e4374865124e5108626c8a9085e7109c55b85470846110c2cc8587084e1b6c54884f9075a0ebc1d88421222a440c20f8519099e3a4c17944218a7e151c21284230b32161c21386db1522124c210886108ce11da210c54708860eac1d683af083e3aac7d881d903b6106c31284211592111c222895326022b32210c4210a46119c54c8001075a0ec43d88fc5120623143758f95088e1114729930114ce48545254425884a14fc2138ab70b32161c21386db07560ec48798425075e110c1d690e910c2119c548854708ef11dc49b82f3955a28f455182f3130d11de2138a7508860eb41d783b108ee3a4c4a78847157d21862218427075a0ebc1d88a9f0a8e11dc49b8e931592254c423c44b191910962cc8587084e1b6c54883ab0762109426c90f2884b0eac2cc8587084e1b6c21283af08860eb4874815515220c9e1938803875a0ebc1d884cf1d2628f455689b9108e261a212c423088616642c384270db605545488027002a0eb41d783b10d8a12545388e5715a6119c5628e93155a053c4cc44238b32161c21386db07560ebc2118ab721d5108e212853f084a151c2cc8587084e1b6c1d7875d084a0ec488284931f6e07641d691011d6a13e488384430756106c312800108862a4421383ad075e0ec428c92151d26200c3d888611f2a2b242118aa290c32a443d8886112fa290c1088fc524a61bb2430ca910f6200040aa86eb05e6261c72a842388462e547e242f38dd60bca401c4f915ba267452887b904222c7a3aec427156d1096548842509b31b1454c44258b32161c21386db004e00541d783b1220a124c0a78fb6864f29ec2338a5483c71ee42b2415583c6151c548842711aa26ec2cc858714b21b6c1a484f9004e00541d683b102aa27a44c089b083c7245c39d88d51522109c0f189c713761b141b68b0a85e70cfca2f41e3884e29e429f81e3084a2a4448b87b10e760e3c27c83ad07621b14179855302ca0c9c37386eb134e13c4511819b02b2200c10893590ad20da445b87df019a1e644a2432782ca14fc26c8327145e196c32a8a9f126e2b3226cc5530d8a1ec439d838f09f20eac1d683af0762232c4629487117e240c2b287610eba110c1b483710c4a19d4749913508361f2c06080c72a310c9e0b286c50f621cec27c83ad075e0ec4328832709b23a4c22084430406159427888b90f3e23843b08369226913664e78a4d14510c9e0cd82170e7624dc193836925cd0c9e3e586c50f6213e419387610426242c45f88610aca4a54210955112910bce48b8a91084a447452341e3884a2a4427c81e309b22afc7ca8ac9148e28d417988f489b3245c548842503c6243c88e8a4083c73a1454889170f621cec1c7842709f2078a212ca91122e1ec439d838f084e13e41d683b1242a3a1421281e394662acc5588aaf0336262454d81e31196196c1e241e3917e229c43085690aca4a540f1841f09b1262627c963308ee24dc515894b156a3b5c32a9234884b0eb41d892151d0a2a4448b87b10e7616642c3842714b21b6c1c783af0d8a262455f8f95159223d42338861220a440c465842515522a8c49b8ad49313245c54886c5075a0ec490a83170f621cec4878abb033626241b887611206059442b92c91459262621384f90a2a0232487ce85122e2a441b6890f0dd21b143d8873b064e1d84109890312a605949f58477145e196c54f491794b22a6246aca591532109c46a891713112b962b7841a922f23545198a910f621cec0ca838f084e0824b1781651456242454d891708ee03344a5491789f20eb41d783b1122e2acc22985331d2610e47428651238924262ac8c2e91ab0eac1b98a910d8a16642c3842714b21b6c1d88027036600540a790e30f621cec3b0890b102e242447c8195069213e41c6937511aa200c3894ae18aa60eb41d880ef113a4be23e9c7d300e1)))) (q (q (ReplayFast.packedGroup 6 0x5495e4a2f802a46a2516c0152461234e00a88d2945700549814a29802a561a513c015299d289600a9226944700549994a21802a4f4a50cc01527bd285600a91aa942300548fe4a09802a4e5a500c015262927ee00a922493db00548ff47fb802a1fea4f4c01523a5279e00a91c893bf005489f49db802a4502372c0150dc900a600a80288b3b00542ce49d386da4d824e7c5032abd271eb0195be93873f9c14b8f30937f543404e49bb9daa3ce24dcc01522de187c2a849b585860acc5af49b1a4f63fc24d6c24d044e320c13049a98456089c7e749a7870605324bcc339068225e2491c923083526963d3869a92af08344ab49a1841a297a4a5c33f129516561268594933b0834b404999806a0eda2afc55f1fb508be16a822e932f16bc6df498b80ce53824a4c093129124ce239893285e3166c17849898a1e445a4c3c7cb233126162ad8e7a9303541c3ee460f8126183a000c0011d4125f60008e8e92e3000473a496980023ab24b0c015056e1f7491c495d8f623782422c3731089216e1b5885a92af1ed49894953868a55524a7c33d1a39252e28395fe92935414b3749458526368a49fc7b91ac524ee19e8a30926f0de462d436f8f6a0dba499c58d2d0524be10495f6903f088c40f42f18dfa0bc2491c53f07e109567e68ff304aa3b6a48bc2290c863642487c0d91055165600d82270026165247ac02500260532430d27110c123561398a5284ef0d4413b8352914708ac113857690c3166c11585892246287436e484795864eec527431f9286211c4f1427784ee0c7a423c06d1305204e4b285071399200e7bc8301202d1f76512875f844e08a49f382c70ebb1e843a9c1fb073d1c76280918e8d73404481183011ee119462cd85890b2e16447cd458fa02a40ea29dcf29052e3f82288c13d070b01b40c44361845608a41c2836089f30e24114944c89b30cc4197879f114506be3d9862d0ebd060e107806d030502360d7808c8123005406c81710e060ccc2b0955d0122045a247c013003601e2211c5cf04c6483a210c4db264d0f162878ed287631c7439187ac875f1a1c3478fda875b169480143ab8dea176a0c3cfa7091e26844ef4165802a1d343a891a882ab1f0c34a408d845608a43a98366804f05c438195c926b9008e0bd817f1df9007600a86d30db24f7a00ac985030e02341d5802309f2059400a82112bde22ec45b88b9117a230c40391c72382239c3dd801d03de07a40f8815f02c2280451682d311fe0af493c89db05360a74aad854d15c1007627c83ab030e0844af7808d00460554ab0813d2792007401384d91266477c4b04027830e02341d592f3144d005600a8a80803b0eac16982df02ca24ea00ac01d02aa144c2b78015004e054c0c389850b1e29e200ec15509f2007400a8a1900f237742068422830f055427c801d002a110c0c38a19078a377403c418788860eac011815509f20eb41d783b1078a14442898a7b1cc626144a28a7902c211241078a750a6610ec2a38a7d0196061c4da43c5950210841d543b188860ec41e28443075a0ebc55c43c58756111454043b1875a0ebcaa08155004e0054288851314f6261453a8a7902a614ec0a186b914f9023627c808d078a14ec1d8458f8286008c7cb453b8756008c27c8a7b0a662a042108517130a14ec0b087dd17c50ec61e284f9011a008c0aa8027002a0ec42c7851314f629f453c8153130a050c2338f988b1f2a041e284f90756008c0aa8a7b084226140b082112c4a04f4b2689b488432b044b843c5878a13e41d5802302aa0eb41d783b1242a1444b278e93147629e453a8a81130a057c3dd844508410f1627c808d0ade0f1454044218286263a1e2c3c500ce0eac3dd844309f210844a281651dae084c51388b72362195416c8eb1019a471c4f385dd25fe0afa1e2d68f0842110c1d5802302aa007400a81650f8e4f341e2858f144e01e416c8ef68b2b01ec130458f87561eec27c892f127e1c644994587842a3752214c5f904cd0eae54481650b2a00742c7824b02aa0eac2fc8015279210a21d5c01d002a01f42ca89e70ca21d7400e858f0492161c1d5475d8eba2512328c015003a039c03d89e70ca2008c52e8ef68ca3298c328475dab3a055235cc467132d19464a289e700da2612307c2a722190f160aa87c707320df41e2459582aa1f1c0b285951f521666451814e8b2b16540aa85f9151116561378155003a00549e480788a87098c2ff45238882118a26cca1509f218b463140238046261223bc45f1efd109e3e185f90e510eae2ff82608047008c1d544258b8a047c40d402380460f160aa8599004e0becb0f43ab867628ea193c2152499008e0aa87c700460e620a7c6f90669008e0aa87c7226e053c179816507620ebc72b8027002a0da41be814d004626ec4d293c912460eac18785411386274c39c84f9064d0eae4d48155279224cc1688f62864f4d5c4e3402387620ebc72b83ad02ca0bcc0aa87c7226e053c1be83ab242a3a1400a8023004e05341b48209027a108406483c5032e0c9c4ed8a37144225841c980cd014a1f7c40781b6878b28bc4a98a1105a2029478a4327827a082427c819726ea204c40791c1100e22e48c783272cfa1504b17432782aa13e40c2895700ce286428983c512960c9c3ef4421a79205521e6c0cd255a3f521d5c3690756) (q (ReplayFast.packedGroup 6 0x12c13a82691241014e3ee82d9019a195411a883b057e478c313862b0c5a1eec2a9928529920e9c029832104ea4e12190c7dd04ef0b640668a5e84eb217443083690fba0e4c10f802d04b24eb4a05873b0fda232c0448276846b084c45f92d8845f21844db8387141504ee45f83e4809f04ec0278051045e21843ee8adb138a0e1c1bf8a89142508be09d804f136621841bf8387043a014400d801300f219c43ee85890b2208bc2ff859513f227546d089dc845f1624113859104d205168db85fa8277013c430838b1365023643087dd070e0dfc5488938809f0144027808d128e25544a08559027605144af87b30fba195410e822f11ee08d449e911d236e256a11ac22b044e4eec451894d125a256c27f86e9068a5602117c22b044e215c9f593d105ce24f49dd88a3129a1ba44ad4145953624e209dc1950fba21841b482d31b4209cc4af92e5107221641a987410a6a2542046c051009e023410587dd019a0b6409d80ff0fea471c8f187dd11aa194209dc0250036008400980a514090236430838900a2013c539808d23ee2b6a046c55904161f7416c8655072608ac11387b3011a065439d91f710fa027c8448625285a3c3430288eb0dce50740ac8321066e2912046c1b30b3600942c4801314ca34fc0a6897f0dba29ac09e86c71f21013e027808d06c22a52046c025003600840098a0500a2013c04687dd05b2029401081b300260324791408d90c20e044af404f80a21ecc04683490fba195443083690116051416c80cd041623b45058925045e15640cb8739254a22c4050804f299225bc09d9374828b1ecc43083690fba254449c87390c5a496c47f413b8f661f7432a886106d20e4c4078817238e22b4462890b23c649742e0914d0d4e207a027c1970fba033443083690726087c442888b110e470445788e1107a20343cd92b7037a497490382bf009e170c19080a30d4e1354378405191ea2a144848051028a04ec53f82930fba03344308369042609d427c837d14ae29bc32d950f171e22dc45c91c71106470497692b70d96277416a93891f0e028405182348d9721841b48227085229ac463897e846b249c3ee821f044e014c3ed8829106647b497282d513ba08d42148a6b221e25fa13ac86106fa26ba09dc14500a2242447a88610fba04ec5098a65138a0294046838104164ae45638adb0fee065c0dfd1c11fa904ee0108909002603243ee814500a221841b48229042604ec4d189af05a202341c089c113a2275c9d8413b84261f7409d822f014a4ae43fb9143238222f4a87827514de29844308369037e051c29c8a5a84eb2184046838115a108be4ff808d141d04ee10985530fba033443083690726065c11789ff141624941c0865b143e543c3da93b10e722e3c9eb88b70a5648bc30588c50d9604ea117c21310c20da43ee80a52d164ae20a2c051121223d443083690fba0e4c4988947123a25544a0820d0ab2034432d808d12a2065c04589390702257ca8787b527621ce45c793d7116e14ac917862f0c52231409dc6c313520f7c0a2813b0b82206a045c37d10c101464848a8511ea245c028893113a62552028c08b122e2424542886106d21f741c9821f019a211c2a9821309f2191c844809f01fe1fd43fb9143238e220c8e088bd045e0654a8794c30fbe06dc555892b028a04ec9768d8b25ca014413a87d6845f13e410987dd136e247c4e8822f0f6a26ac2b688a31025211e47a8a7e8117245c4848a8511ea1f741c9822b043e089c4a182d5123e211c550892913de196c21484f915ae264456d911d011629149dd8abc923f1f741c9822b043e089c4db891f133e196c27c842913a227344b2911d011626ac9dd89bc908f1f744a182d5019a245c54283930456089c0ca84f92a3a27e42148ae713361ee442d80ef108d274e27c951d12bd245e4848a8510c20d241c680210026032448b86509213334454248f580421f7415b801b01ca151c47a9553154a2a7c57189591392082c2ac87dd019a156c1c9859b004a00842cb821d0f9a285c534873b032a14cc56581b10eaa08143d681590dce07d4484885d0f62274c56f923b149121f610587dd019a03fc3fb91c126c51f5e3eb887d2829285e10588610fba02341be8acb142e065c0528fd524c24ae254fc8f512b2151c4e4820b154a21843ee8a9b142e0b4405292b90fea471c9728273070229a254dc38910c123d62a285470b12166c47a86e30dba144c86a4a9984d2275247ac22b11ea11749b34a919b422502544cda114c92a062d98d6e94fb16bc3714a7b8b5a193a53cc06329c9026e04d8621051929d681e8309201529c6070802894cf1e0c35895e52349298e6be843d22e514ae0cb820d0a55297e2258213248929762c885890c01226644c88dc94b3581c34a4a558eca45cc6c14a538b9e089c2d7872122de3f6c2f5c61f0b39150e2e785428bd317ac2ba85e88ba3174472446eda2a6516227bc4f70dd2119c9da86ec802b0054a504a51802a555a527c01528f91b4600a86d0949b00549ad4a4b802a586a523c015269d290e00a937288d300542344a41802a3a522a8c0150aa111c600a8470947f005473c44b5802a12d251ec0151cb906a600a81a8833f00540cf41ad802a06b251dc0151c0d02e600a80b8947300546ef4a37802a37c251ac0151e2128ce00a8f4c9463) (ReplayFast.packedGroup 6 0x433c86c83a521a525ae9db909c92bf4fbc262902c84434fbc2638220928302cc3724221880e4fbc25c82208b8b1f5c03c42219ee226044a0896b0b8a098ca9d93ef007a25fc2628413082a15041fd895f0441260625693ee92ff17e44bcc54127d125be4ed84ea91bb0a7c14b8f691ec2185c46e4941a7de54ec256841509720fec18984eb128108867e38679044125ae9f784c71ec52596059802892bf01e48fc805709d5250e2a885c28b8b257c03f42219f5e3df47e38fb51f923f0c78e85c504420a8c4a1495f882a257a27fc65d09fd257e9d48055080e583a4adccf319ee256627e8bca92ab270c7fe49518d6e0be24a6cb29088e33ba4a3cb891c2e111c71d49438c160e9c2d386a3231a461a212c1650c650e961d286a30b4e021c019860b084925067b88f6f1eea3dcc6e98f6c927b107c78549398f96204a49acff306163d8a498c415022d24b60d38028924b030c189407b8b6224ac01e892507e6115c22080e100f524ae3308d5e92531f0c2fc9240924f29d47b449259c4a37f2490ccf9165233dc71295d8923f12d48f844278bf2109cb0386f50de60c7c9f1491da42e185c20d49198b62180248bc5ad1bad244e1aa916c9213018402e820491ff1a8c08f415389da05ac0a948f78076196a47acdc7067e3092479c5cf08461a2c504859d0dfa18ca476c0990409238e37c872883bf085c0d1837f03bd2376154924891b3042c08285c104091fee2d687fb1bed17aeb0f881f0d6e17aa46ac7a90baa243c1ea46db8db623540c0817d1ecd235676f817f1d951b6e5b38eea8d5b1b6c46886ad0d5e1a24348863291a32e8436d41fd83fa29e2465c1fd24e9087e0fe821e918f07f452945d183fa17421d7c1fd075d22c60fe89b8876307f41d848af83fa430a451c1fd2b35224e0fe923c8edb07f43b641e583fa0792445c1fd22b5221e0fe8c72910b07f4983487f83fa429243ec1fd29b1211e0fe8e46907b07f46d346b583fa1ad241cc1fd1fb520ce0fe8e4c904b07f4890481f83fa48ea40dc1fd29f5204e0fe94f68e6307f439846b783fa1ada3ffc1fd27391fd60fe8a14825f07f409747ed83fa28023f4c1fd25d51f5e0fe91da8f5b07f448c47a383fa23ca3cdc1fd24191cf60fe89e88de307f48b746cb83fa45da353c1fd234d1a760fe915c8cb707f434e465183fa455a319c1fd0f5908160fe82048c57537ca7f8eda8c0b1ec4b2944f589ea181468084fd19fd18162818c2c89eb2f345e784f517a1170e519872a8b8307f40e1869c8b37107c026889308a100260fe8a7907a900160048005015116562c685850bfd156e0cb922e8a6b16142fe452996e613d42818c2089ff18dc34c44fb898e528a1c5c5b3071513e61aa838c89ab2c0457e84fb1609123e006934287bf12f4a7c41fd8f4607f41cf43dd807605321d4c5cf0bfd0e2e30b87810552193a167c2db059e2d721b0c48907690d4e27e8e2c869305844c743378dea1bcc3d48a2d27c50c86280921e863f18dc31f859c84eb09d45fc85071b5109d62808503180109662e485b126220f5445094aa846b0a9c0e98080845f099c03f421f80724594014810b1b4d047e08f849308d9087638383b510d6219c46887d51225022e05293868043022c702831f01160084430822b004a004c76e8edb029a0e1c4c0413b8fda502a046c6f70e55013e0cb937480431f740468021009e0b6416a808b13e5013e3ee895905ae022c49a40219286023402788610fba084c16a802101162604451838706fa13e44ec896b133e2774ae289f88043008433088610b36162411391eb0dba1ddc34a8a5d091e0992027c021009e1f744aa82d5011627ba027c459009d023604589e3135a297445189791fe5022e00d8227002601e41324053842603fa028c7bb0d01013e430859b0f92459c2a08a8080431f7415b801b00420394027894300a2006c2c883d50ab6166c11585890042165c0098a73043a15042a2853303ca29dc3718a9507e2403c366841f20b10146539844714fd013e3ee8051009e014c045808d0426033416c87bb0aa61954445888325c620f43ff88e323c60afc08080ff26e21a04025802d0c1a168412c863311b2237441688250fd21fc48fd937d00e2502c0ca889c811b0144029808b0276013c10987dd05b2195494294c9011a08bc61e87dd046a0f741ef83a7019a0b6410f91d914be4e14a6288b7005a01342d085bd115a18cc8c588d90e7a02241d48528846b0f7c10980cd05b21eec32a91e3257e20ec8e388bf0ffa238c946810126e21a0401685a1287508be027808b042601443dd82350fb90236045805100a604ec942804f04261f7416c87bb0caa023441d88eb23c64dc434085a1045e08d697983e4845f511443f9414827721843ee8aab07120e2c1c08a0b136e3a9c52b408d84261eec09d408b80a6014402787bb10c21f744a3895f07160e241c0893112722504169827325ca20ec45f928c80a7014402780530fba0234498950f117a239c47f8939011654744a04053809e084c02887dd00a60b6432a8c3c80a7014c31686250fba4e1404f80cd05b2297c033865528e2177410987bb2a1e46c411390891531014e31687dd05b219543dd822f046a4a443ee82d9019a1954109823510760afc8f186270c5618b43dd8553044e1774029888b0ffe040407f806704b2))) (q (ReplayFast.packedGroup 6 0x42c16687a107390a8603780c900b21e648b240c98a86107c14c80c90a76261c15082988a87107ca8d40c9883e0a644c3853b0a86173c149829900de107c14a8093128a08dc1cb8399240607dc3ce87c7019217ec00885830b0a5744a63454393d214ee8dd829888a31e943ce8728883f10640374295852a163a14fc0930f5a4cd212fc7a90f4221dc0ce86112ce61b44394406faa4a103403791e1053101be037829f2a4a097c2d6853b0c2e0a6420f86630d16524443085cf0b3a20e435b8f39060e3c92150d34d0541107e149952504be16b429d861724e2193a12fd525081a097a1e5cb8905be38fa12fc06f053e3cd4798867b0532097c76080f713fe2e1212fc06f053e3cc414c825f272227fc150425f80de0a7c798829900b6097c9a694e725960a8212fc2990a7601bc14f95f11e6a3cc433d82c3259601bc14f8f270bb214ec14c82c32a4a185c430829324e20e644ec92031c7e1f1c4e6837b1939094e2d98a4f13ae193a037c25300de0a649a6952504be1a344ee425f84a60a64037934d2a4a40d415086630d165242129c06f1fa640e42df825305324d34794952504be28044dc425f9e523f4c12990390b7e2702037d525081a114477095250a76185c12f85ad10c2173c2ce829905860a4c0379173264e4d2425a874d0d962762037d0351e5200b40789525206201342a1806f0fc61fac3e8887110de0f2c2bc85752a1240bc1fe9033083e50fa1e5d031140a0f2a2a1c25b20351146a92825f0b5a1144346854288a3097c131845b2a4a14ec430829905860a4c81a939111e60a8212fcf2908a23b84078903904be09bc59444519e52549414c8451205e102481a80f507fa10f45be9173083d114681c853b05320b0c1608f292a4a0a4c2289035111e282481885bd14020fdc2204a01806a2802504c0350b4a185c43083f70bb245cc9939033083a021c1dc901b10ca219c43887d5069e15e42f285e70ce21c2481e85b313b1223e126807e88a3169433d80f52a12219c3ea888f08a21074504943d22e640c2504c24d08b62816200841e9403179433889dc8f5b024c3d681cd00c21fd20b9c173040923ce2d686170d1a098c47993a3051d275631e87bf075e1d9c4ea49ff8cc64b2a4f9c2c30b9e27ca4fcc0df22c927ce2fd89ef94661cf24f4c26f128927768f2846293b3193c9d9859d0f824bba4ebc77310710a868f293e8852b0a541508fec883f40cc20f903093a313841e945e58b4a17924e0d0350cf626f4209902e8a7714ec14a829f1e4126f62d295269373102481742998f320a6414989bd137209bc13285cf13825494a538583138b4a3c1cc87c70bf527062e78861271a185c2d6801701320a2c2ce91250e9a0d8a4dcc2990526480c8bd938d24c65492498d17b27191016187903c85331e642028fe1053240ec4e28931137209ba498c4051fc20a5c4988f28937309942e7928f07321f1c7a74931852600e49018930880b1e6420247e98bf21f0c8fa89fd08231e6c1254405a51e0a7c14a87e91e420a847f691f7072e0e640fd87a1082210147f3882b27d11fa63cc829313824e344de89b913a21fa24eac79b0b3927462fc89d093a7517439685b314651fa64de89b90526270430b828b271a02640ce87e913a345ec13747e990c217bc2d6868b0fd216724dcc9c10c2e4e3c14f89b905260e6493887c70c9e271c4e6c5ad0b663cd43848f38938b1e644de49c18f320a4c1528093054226e4901933506163de24ded28f164526e680d829505420a7c7ef902b271e3c9a4dbc129005126ce2d48cc70c611f3e8fc87ce8333065c39c819893230154b0545b78b6e12ccabe49819302050c0a38aea93032bec09e8b148b8b51dc17b8169123108862e293c904410e96187900684434fbc4cf85c512fe0e944c882208b8b10542e24931a2f6032243dc59305ed17162e284130b62495401087cb10f627ec203869890f717141d28221195621ec209925522f6373c9f785410b260a346c8899110e721cc59e45c58b6217ec2e5859110f654ec9f7803d23ee1714901879908c64fa48bd80c91365171620385c4923f0c3c89345c58b6217ec1d291f70b96162c110953b27de00f42e28981123e13144d645c58b8a16c42fd89b710260e5408289308b8b16c42fd89b710260e5443d803d137255ec2e249b9a3ee4fa423185b10bf6172c2c893ef2a7626ce01e917b0fca26ca4dbd1f70b6217ec2e5859110f654ec9f7803d0f3a55441cf846327d245ec3f2856b1367260482d49af8ede204a4d4c5ef063d267e03f895fa7924954301492580ae249403c487b933e110ca9d93ef007a12b420a84b910f613ac0b7895e90f721ec9f78221074a267c2628541097226a42fc91f9135926a64d489ad861e41aa4d4c17f178121ee209841521124fbc25c84c5133e110c43d85cb1352180c4d5c7c70e5526a620984152112267c22193ef097221ec2e488b493471e7c3d48698933f0e9411093ef13231314203899093371acc52087aa923f17ec8fc8591123e44cc189917a93230c3c8304981807a129c28e84f11af2257e18980789233053c19a85cb0bf521ce4398d3a90f74fbc2d889190bfe1f0c27f894290e7111c6a143a587f6257c655822127de54ec20984ad082a101c1d2901f204240ac793841f289621ec43994971fa10e9683c90d11e92) (q (ReplayFast.packedGroup 6 0x2a468be932694f30d7414545679bd22a446e3446194f2159c0608a792c8629e42b38a790c8629e403b938f00de0a4c1c6821908c2594405980bd17222694965811906ce2e2c06a822b005129663e18a58934b1e744d24ac3ac0a2b0a564d5bb05be0b4c5ae4ac7ab1e0b7c1698af0958b46448ba4ab19562563c09e960895872da41688d7e95630b7c169959094bb29745588ac31c7a309c8878dc895870b4c5fa8d7512a63672560c34514a5238e3e388e2957f24b41c64abdaaa21e7c3e0967106660e341768a20957704f463a4ab19b320b4c71b4a7984de01dcad847cf8a3a1f3a52ecc7105a6326a324c58b019116d6a1382f885431dc452e410f821e041c102407780ee0a8429dc2fd24d90a86150894500ee062a1adc6350f7e18f43b7859f0c650b763d283590665050602e824880ef0a841ad845b00ee01bc14981410c92067429d965f23ee2acc896851d22fa0d543b242db8b6a0b6c16e8b028a77005c29d414185420d6c03f93c9028201dc500414186b60a840378293012615ac01c965f28d605043eb47cdab8640b2324c7c72c3e238c8db864906aa085c3b5838c86b70d6c8ce807705421f343e3924112891f36149819d109a2512324c7c7236e3efc40f435baa6601dc1ad82c5109a0a844a2435b86b60a84a99916312890d6e03b82a105862134a99894484bf0f5c8aa40dba42a145a03bc06f00ee1dbc3bd82930c2e0a8415b87dd0c8619241c09493002e036c12f82b70fba18cc166859f04a7175c124407780ee198c53c40778526094c150806f06b61f341bf9493001e005c03b94fe8f9b0b6c16e8b0306820a4ca4685b310ee344c037838d18a20d7409e87cd1a221f1c31986f7172e51fc8fb94ae8f9b2c0c09e82090d8e21246e28f7b295e2e74298815086b70a4ca4685b310ee16146898dff00de16d41ad837f2926510c00b801f04920becb0f90651a210d6e2da8293291a16cc43b8d1300de0e34628835d06b61f1c40f86330dee1f348fb8ab0957310342b947cd827a2ae416f8d090f9a338255ccb25165a1f3619d947e86b716d409e8209052634443d886c710920d141ad943115621f3431987031b4916d657682df17a50d6eae5902c84a70a4c06b949f058657ec14980d7293e0b0c037835b0432081430b82a1056e1f74a8f8dff291a094c90785850b6a4f240b4817123ee14749d18aa50fda121a55bc663056e1f743e18a330c652ad607b9584956713cc9d34ab1965e0b7c6854aafaa7e3f8a14bcf2d052e3f92150caa905412ab63098aab8e9a1672554c66314fd14ee006853a954b2e3457c906a953f38ec54f8e4095474bbc37f859c954330ac19d8dcc953f30ac8878dcc95373dd4b2e906a9533164c1474a9584222e62449c489289e224c0c34a91a23a38e2544cc2b150b304488e8c0694ff213453cc40d259529de5898b8915ee21245c34a75a3f214748964a738f92410a537c6d12c0d29ae3a8859c94d3294c19d8a1694cb28fc6ab4a618a5a51e2249c493093a3d6252fcf191e3e124478d4a5d8efa18ca52dd5350835276635a81368dfb17441ea459f8e021bf42ce42a1856e1f7403782930542167c133826f23ee08ec11c8a1f22ca565c4da8a4914b61f1cb26917b00f2443401e86330de656e48aa8621242e27642a885b894b7565452bd32b2b951356a2d84d494a72bdc16f8c269493118c9f495b2948b1dac31949d993b205441514a1f81c60b0450ac46327d2564a30ec61d0c65284e2b587d722c9167e15095ad00ea01cc99593c9043247dcaa887c10b3e280650a95948b3f0a4c0ce928b01ae0adc3ee806f021a53cc2cf80b913de0a1c1c6459f8a3a47e47e59565204d0f2e3db87b91c6d0a8e78982a31ef10a86037829304de0a842da83cb082e0f042a08a0f143e52321e5c2a101ae105c204960e854309bc12682b70fba01bc14983cb0e0a28048db87c71a7e45ec133825f03f608ec11c82cb00f2185c1509493221a00ec129859f06aa18cc7bb90db0e5a56e4a27900f09120ed498c93fa94034f241e54327881a0c9a1e5c26f056e1f740378293033a284c500932b142e0cf413391f7047608e48b28a0f0c2e0b04129902d0d8e0f2c50fc38122f6524a50bd2591b91284e509840d23c1285650a8dcb067630a250ac33d068a301a509c293056e1f740ce942f0476035ca97825304de01cc03a928b0c4a01bc1b494f30216507c37287f513de04bc8fb837f070214742668187171a388470e8c93183e55e47114a0fa4d6270e9f484631385282e7f582971e69282679982971fd114162828143031128163c2948c85430adc3ee861705860a82500cb8705be38f24ffc0f1137527e661489f905be39bc7348937196527e65d68ba5126e2c724f7c2b70fba0a3c4ed89e886b70d6c04c949293d30d6c10249dda78a57ca4ecc98105be27366529539183d27063b7877b0c6526e635d875491e7137c319488fa2fa1472072c09701c91eb60ff8a29110d163e3728a21013915e642a8d728aeb28cc3944543872e0e640fd92e0883f16fc20f425f8cd6097a20fc67b0bc90e76b0393e2854327bc32742998d6e0cb4451859c819308144ef882480df01bc20780c8852b0ddc67e40c980de107c14a809305320a4c2a180c905424d341ce92630a8e4fa44fc91628a77006451d439d85320a84064806f01ae) (ReplayFast.packedGroup 6 0x4a72505ca13052601dc2fc819d225a0ebc4f4c7c925b90ebe0588a0b13d2141c1d749e9816227a2168c0b12aea0b4438ac715068a360238ac7151801284e14980770bf206743e5840f0d31188e311859c941702c457b82d117e927a65c182d11b3126be4e482648ef7204c2ff476ba4be1dec3b5492d88ea13aa3b5c76b24bd21de2d680b88ed726bc8e5474d97fa36b46db46498a920542058c0770162257a204c8771abd041eb2f8686816301dc14993c9033a041c324821900de5444058837f00ee01bc1498e8b0fd2588a058c2192a2201dc14993c9033a041c32480b100ee01bc1498e8b0fd2565c1469645001e196a083c06f0162075c01f82932792067410c8077078e1d340a8865b2cea15041008203020e036401284090ed51c5e3db8716923f30ecafa87b918811f3e3dc87b11cd51dae03781d72cea04ac247807705263a2c3f490b3294e1f3c91584ea8813102445a474d8432035c32d42d3820a194437240b1a3ee0a4c037807724aa4f2405887e91d16067432482d306fe588a324d19d04c650ba169c8a5052601bc1c6807724aa4f2405887e92b2e0a8caca835505a644b4a9e891e85a719248fc82d322fa559234ec69d1576307a34ec143028e2eca211c5ab16c641c21b7c5af0ed6211a1b3c3670e9a29aa11ec5af10721b72087c4cd030e307a064c33d176902c6058829300ee4cac9e4819d285e108ca9940b1a3ee0864a8893c900ee01bc14980c900e6041474587e9294e1f3c74880b100ee4f2410c9511019204141498e8b294e01bc3f48b55021a564c08788a50719043e03b8263279247dc149806f043254443f487cf1b062b7403a95510f3a559416986790fba2b44514830f003e0d9caa190708193030403780c900ee09942e795510f3a47dc10c951105264f240ce823d08861a7428e858514ba05c48be9589021d08f6037821900ee0a4c4f440c980ee09942e78d5b2aa21ebc8fb88a50432544404f86db06de282c0838a13047a02f4059892d0191284e2218219279254448fb8a5c941701bc10c829300ee09944f4cb9118b204644e480bd15790dbe1b789e905a62ff46018bf3041a18b495449e986de0b4c5d949c98b9e2092498c8390d6a133246bc40d02351fa62d685fb1bfe1dec3b788468ea3183c0498b6b11151a9e935866d0c1e222a347c60f2cde222a343ced915ba05ec5aa45e58f521e8439545bb8e9a1d44520455da9ea45f2271c5cd2265118631986a7155510a631184b4884f2ab4977440981824e3c4d48643071a0d863a6836681b71e94271407788c2036c03b807e852f27a4443407781b601dc92a95b081b70a4c3f4846101b601bc10fc0391425036e10f80db0f7e1fa4230807705260d8434a829716bd0d8610f864301b71fa410f846100ee0a4c06d836127c60a5cacb436195aa087a06dc0db09e61fa410f846100ee01bc1498361033a1f2c8bd949b0812234c566440980ee0ebe6328d9c86c3036c279821f08c201dc13380590ab9036e06d912d01b61fa42308077052624c450440db8fd2087c23080770526036cacb884d052f45ec6a740db8fd2008410f846100ee0a4c3e58297259646140d6819d0cbe197463e8427085234fc2a886b100b2036c5fb4297852601dc23087e91262087c5058671049a10245578361052e016c03c8455005654a42dd85e486c30a4c03b84610fd224c410f83af1416102455785a50d0e1f2c338824d287a235c43688d31fde0d845c643af88c21024557821f14161fa4338824d00de10a41d78059052e01e42de802b0bc90ebe3478021085256e439485d911460ebc2a88a808fd30a4c9e4819d2bf6087a2aec7e904cd087e10f855c932b0cec561421fa792087a05cc8a30c9d02c605880b8843f087c2aec0772c0215723b8c3452b29087e8fb821e8e2b0cf45f8421f843e1c5453a8715043e0864acb959500de1dc41aa837f22fa55949dc867b00ee29721b7cbbf18322ffc61d836f18851dc603b82932b2e099ca0c8171110d165e30f8a788abb01dcac544e38c46167a10fc46115c6165c082810d02161c5410f822920da26548ef88f7157e272210fc71508c22b8c0398597052601bc0ce8545020a0434085807715ca41b4ac987cf0f82477c47b8b55043e56a4ad2421f820a042c2a2810d013e0da427987710c66137c2718e25043e4e542ae8ae70f72584c61c4ae7987604f46574ae587024ffa571c461007201bc1498a13aaf645ec509464982fe2fd22cbc461021a01cc01c871500ee01bc149946104ce19248368add0b2e55923d6c0b313b51926082810b00721eb4a5380930c912b4651489db04091c5603b806f05262b8c4e3871515ca1e041c092cf15a12b96149807715c601bc230917b29361c544e38ad715a11c56571871508c12b8e0378ae30ef65542571c29300ee37fc230807304ce092caa8879f083201d420691f700de0a4c189960f06662af43d5854b0a3e2a92570c06f2b2e56541aa833b2c3e2b0a56fc7bf0d292b76ae3902a81030204049837f0511232e01c957b11952b6e16e881e95af16cca15864e957f04f45aa41a7834e0814096836691a720e49bf45978432041446980b301822afc10245898b2e16243274ad5852606744264ad3964a0cec576446180ee11841378b4e95a33fbc50587090ec52b365048a0b0e0e3fba565c13d1b89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a63d284288a4f2f7c2938d4292331acc4fd48fb8a3a1c0c5a848899112351a46ec79b0489234e0ff809d13bd029e01a80a71331232e6268bcb19fa24dc67b487f8f6a495a3fdd4510e5d00563e19451002a16cc39441738fae05ca315c62b27811bfe43f91330b3900de01b8f128bb71bfc2ed477182d624b23b7c66318dd1dae20c811a8ea328cc21246db8ca204bc26646cb80de3f3234fd0b307a2003428791488d0f16742cf86b718bd15ae0fe89d10409109e228919f106510268fc8ab322e64eea145d0a905150a9603782a51fe90f268878c80875f01bc7fb42f180de3fca169d13304950a76037900084bf01bc840417b80de41fc84e829d1e75041e01b8f6281630ccc11a879f0f5244f2040c10b05a501de381851c80df0bc40bd80b1020e0a4c037807701021dac59187c7073e07ec5bb82ca82f701dc149806f01620204083817b04be1fa410f82f11a7e283a178c29300de01dc04081070b5a281212fc07702f60a4c058810700de02042d6825f04c62b1c17891b7043e07e43b1891913290bc60838077052601bc3f4808085b7083c58c425f84be52320bdc10700ee0204058806f05260b6c3f48d3f02f649ac995846327d229a4811417b852601dc083808100de1fa413287fb236e07ec0fc81f71a7e59343e385f10e0a0b6c2d680b100422b1c0bd961107920ebc392871f11163fbc4518a25293a2ac434f875725260cec561823529c60bc401584090982054455784890d9d102604088dd1e250ebe1498077020e02043fd87c70b5a02c401083af02a2123c4a1824b0c22207a1e4c1070162270a1d7c10701621b6c56342db820e01dc04085ad0162008403782930c2e523412f89f304c9097e1c092ce820f041c058825f00fd0b4630a882a820f097c083807701021a2c1cf81fb24da58e40fc817b0d0a1a342d680b100422554a85961106822b4c31b8345046a3354167c6b7145d0a8e37782031055097e03b80810b5a0a4c03780b1004247dc668868b04be18dc34285f90a3a17bc2ce92ef0ede12d4230838c84bf041c03b80810d160e7c0fd926d23ee17e40bd83af141108d62cf8332820f041ca888077052601bc0588021010207ec8b185cf03f216b430b859d046a185c342868b0b5a097c919910d0bd642a211ac07722c6173c11691f702f60204342868b0d1a02c401085dd052617e49958103046a21fc28e91f91d922bdc5c38b6111f62e0a083c0810c2e0a4c03780770b5a02c4010938d259e165c00b83810d9624e4521859f0496020403b86850d16234c05882d1205a0a8c0838cd4854745ec132425f8d1616b455b8813246508d6342868b0d1a16b484380e32692109c705419d8d6e27620bdc4190101041e36382cf19ad0206040810701622512083c17b0f8e067408380810162008403b806f052647dc33185f30bda01fcacb91610bd642a4886888b0c6644b4aca86f70302096c5e88959179d05ee04080770c06041c0ce91f700ee08d428e8081266e02c403f91612b2e01bcaca825b04be0a8c0bd8bca84bf54440fd9163042e123c84283c922f908d608380b1010201fc8b0912d23ee565412d8b6c820f067412f829300ee0204058806f0f8e0e7c11a82db020e52a42b587510d0e1c7c30784090c65041e04080b100de01dc12f819d0f8e0e7c11a82db03f6005c0499567020e24441e3961e8ea30204058806f00ee097c0ce87c7073e08d416d8293295215ac36d423583f61f1c01085f30bda198c93691630bd608d400690848d4f29dc5c1456b8ad6232a12fc19d00ee02045058602833b02040588b4e810301dc0ce85f70be202044f480b1004201bc14986a72b2e097c38f91f72c9a2924336888b0e7a42f212fc6a72b2e01dc0ce85f70be202044f480b123ee46dc3e38a4903f619b49a68239118e1cac37986f7242e097a353c077033a02044f480b100de0a4c10f826523ee1dc43a886a714291dc605889e914a60a4c0378077033a02c4040821f0bee17c401086db2952075ca7986ab0f42199c4a1468f8a664aaa23cc47929d50b7e20d853328f106768fb819d13d202c4aca8a570101067614980b100de087c0ce84f313d202c4040932b2b960994116809f00de147c347837f070227e429b891f0ee22e0c16f8e36923f02c4037836914020b7c48f47718f7202c403b85dd02ae285a0cec9e901620204149806f033a53cca5486db14a51a3e149819d010227a405880771d16287ca6382ca810347dc14980b113d201bc040868f236e1f1c8bd81fb043e565c52485970136353c22095b90c651a3e4f4868f2b2a02c456089c68d1f0204149806f0162087a040c293016227a403b806f01022b1c34791612b2e56542cb8181225a222c570924a8d1f27a4058829301022b1c03b85f100de09943b886db0d1e1a1a3b8d4a9078e005cb0f824a8103020405889e9138e1dc45634081816227a44e38a1300de2b1c0408add0d0e0cfc1e3888f158502060588ac7138e0a4c0378081294e4ffc01f85830b260dfc1c08ab115921b7436383451f39284e05889e9158e02c403782930db652a40498ed915ba0604ad24a0195fe2baca568b0093d327a499580770bf2284c5004a0b881e261a0f0cc230f7207824f4ca0b052601dc2fc819d13d1282e03b85f91416147403782931426565c2cb80770bf20674aca82d10f96) (ReplayFast.packedGroup 6 0x1af45b14abf814e01fc22f80a7151a180c1ee8b6723f22afc03f9027114a1e640378443197e53741be840d056609c455e8b69868a2f2a5b3c3dd08b64d740538a8d0c0601fc08881090886019c5b38799114a53741be840d056614961388a9f0ace1e8c2928dc11bda37ac4a58c1096cf01bc4448abf02652d7e5af8f7696c756244e84b5f997e351c2f18d4496ab2f24a8e8bd6964716cc45187670c9d2c5e33b90f687bb2c5c03eccad07ba029c03f8111007601f40e387d6962f01fc9e48b17014e01fcab58b17014e01fc22f8af920012c5e58e84bb16462a343018b1696472c7425d80a700fe117c22b8b2315664002591cb1d0e2251a2098c131025a081258bd0011fe6400c3868b1717aa2c6619c8c0c962f0d0419d8ce295db3fe47ff94bb1fe12b965aa8f6289eb2b9427a47ed9b220d5415240a780fe257c03f960f01a647845918b1700de1fb40538b1920464f245768b1f99920d145e2498193020b844e64b178fda3ff258ac7bd0e512ab62d293fb006a50123f6c7ed133e2ab458b807f2c1e034c58a91e100de47dc0538a8d16462c64604834120da2faa58bc07f2c1e034c05391e1155a01bc5468b2321be2c646a24aad955a2c5c03f93c90f32577c8f483a4962f029c8478f3b213600d42d283b910de1fcc03f80e723c21e6458b8b1e96bb1acc3714b5586023fc25a7cc1f027a324a58fcb1f1e752ab6556845b0ae62a3403f80e706264f24aa88b150f3e1e845e08a0b12420d048134aad955a2c5403f4aad951a01fc9e4860300fe029c8f08799162e4f240738573151a2f049ca834515592cb62a886d10a9d2c8e20080a6963f41fc3b19424955b1d8c5564b1d874a3fca58cc2b30c4229b23a3c7c10e8d2c5e04d837d2841187665b88388c33186430e4b1581b2583a588d4b3183d2b261498ac88fdb0fec0534189827a0622240c52d0901029e05387ed08b601fc18991f7279255443cf95c88fdb029c7f991f700fe320c9d18cad2a1a08649e487ed2a7a0e961d28f628ebb10ec3ae8438961715045c64aed84ba4172531c2151fb1292e183901080f756ac03d4701a8d2505c334890e814f15ccaf680a6890f1cf44e08860814f01fca8680a7007a08643eb807c814f2a3405384870c061c047eb906719f11c068148b6c890f2a34243921d0b5a106a243c05900fe029c22d8313195a01f4129803b23c24a8463793ed0b1a1c04899841b0eda4dfc2438b8d2172446487c8fc91ebe4444087813d1495029e0538a6315da4002531d4a5014f2a34301807f014e4004b0780d92a1a2a3410c960f01a6320c6568af916da152c3f68c87272a2f0456395a7027a178c7c6484b8252212a053c07f0626039c546805914c6550403e803b04a642d48538f41215e3e2c5e08087027a050c053425394162acc1294b058f8e4f3239bc43b08724e440fd82030e6d2bee3e3859895e3263417d4aedab5601ec4e58b6c95cf2634a3b4ae58682307a571c77f15ad26c637c88a28f1b26c47b146ff8f1a1bfa570ced30a4d2b76b0c939095ab49ac904962c923b162c2c1891c95a7162c2c185fe95a3117c8fc45758886248201bc035006d068e0d18574959b016c2174a219442583a565c7a90f4e1afc5134a5b946a296a564c09b1b212986530841a8a6b163429a4ac7a77e3262561c5850c9d2b060378d192a2e32fa48dccb51236426c383909e957f50e48134abd98a6343468a881119d52aee50882cc95634e0c5114aaf8c06178c84d4aada11e3cec84d907f0b4a3302555c01124212a8ea668d6c951b495403f49b38c1626ca540c89508dd10963e1842494f301bc7fc434989fa0d2200ec75f003926fe06989be939f08444e74a518ebe2942527c75f149d067e430819e8a0b0d1428249a994ba26a2533c4af14cd292e01a8a4a948f4f9c5234a7780de4f92234c58308d129d603794ca94d701bc8c44a198ebe28624f6c75f13d903ee03780fa85c701bc17147cf8f6e1f3a534c20d231d01ee03d822086431ee4190431f94ba0c7a4c4c16b1311297692a802094af175c31943cd84160f323f2c9830fc9088e1bc963e8113088c0444a5380de491a525c06f186d29261b68f88945708ac515423380de08ca311d2550042188a48ec593123928d620d853707e128c666d8cfb19fa313449d8bca943f08245654a17832a4dd2197c3332ce2277a11ac235044e0cba50ac2b305222636159835505690b3e3e1822b0d0a0b3a47dc51d0a3e23ec4c649338a3a24cc28f4a13ace228c2507c6b509d9260e54695831305282e2798b109413514c978918683634e8c656807d0a3a1f5c6bc95e9036128167798c169403337c6878d0d223a33a23d1c7a3193927e617a8d8905ed27ce51485748acf159c71d49d593b613b2311c9fb0c451e8e6448c9f223a320231ece41193a54746f6457581320a421cec5f90c7a51841ce857504cd0e76a3087bf073918f63df869b13e61a5a1ced3d914960e743d186d08aeb1efc31e863513aa15d24f9c65f2c0e28d43c0886093d32f7c6a18d4713b302bc69149d18222042410249c7954618ca4e1c7c31495266602c8b911211255e1b98956932b5874623854b198525665ef8d471a46443c6a1495597be348cafc8d42928b3fcc76f82511fa124e633185d2925b0d6443e43259a7a0c946a1491f9072501a3a3c7470c65)) (q (ReplayFast.packedGroup 6 0x110c3e5839f03f6458c9478b0102f627a492a813282f7133c037817b0b2e23cc5674b018f9645a456182b90a3a360c2678443073e085c92a947521662b3c0378265026725140994acfa11e3bdc839909d212231b44f842b984ca0ae2561c7cb24aa459c1328945129a408a521c0352881283e5078cbe945f28d425281f2941f2f2c67b8b2919f633348378acf27f904ce9ed8132923346041dc48d38406234a458c20b16011b76109820d15d50cfe36e833e852b099445884f30c8e0a52485c5071c6522c627982650259175e0528af68a772edc54f8469aa3a3042096d1f70a7604b49ec945d08d1157e3e5924088d323645ce8c3f08d114ee096869708ba04b49ec945d0c562db2096d1f702590ae609687c908ba45a44d185410a660ae48138e6d16350ae60968b9d2d0a4bda129c4e30b3a12d450742518b6248a2096d25500422e7412989c30572094412987c3025a27ac2f2853a825b094412985f324aa008409689fb0d6615dc19c412d84a61c6c2f992550042270c3e188b10d8210948bf89430abe15dc0a7812d1d35157e19c82508a77207c19c425184a6495401089c3173a094415cc55f0d120ae429d455f8be6495401089c30f863e844d18699106e317c48c872a8a771f0c92a802113d61cac40f8a43175a091215cc68924aa00843e1871b118e20e42128b69145e14ec3b04251973a0ae4783907b21320944234d28129ba232a15cc2530f8609544ad86f70e56360c2f992550042270c5ce85d70d12157c2128a2f05ee11a466d8ccd19ce0b9c845907711620ae484145d7a4aa00844e187c30d322b0c32e894284a7236412942f1868a340a129d33724aa2e745ea85cf204e2be45b691f916aa175c331825308ea09ec17d917d1062242c4d18edf088647e48be928124360bc45428a9e97ab09545b6902697a7096c7744bcf818a01125d6c27f16d12c4600b8a1492174d7448545298a522c425d2c5b127e1000e1eb800300be53025d1cdfb00052e86782817d1f2d2b06203857280473e145608022973b47dc14a4b9999f218b467e43d1a2e60f4208ac40d02292e5e1c08cbc929b253467b4b958b9a11025c9c22911612e3e8958ff4916322c43604b8ba10a0952011d09900463e2a5beceeb204e096c800496581c24a6a05ec0bd12c9095612a959f12890636762818d21292dee409859c96e7167c19a43d19b060f44a7685d506692dae37b83d6867f2f2c66d833f19f52da62e7936c96c7133429b91ce84a70b2c935820300ba36341294ac3979633dc2818cf08663167c1984ac1830205fc7664a5b8b620ea251dcc5f106d278e30d861f0de126ae613862d1855242e78484ee91cb1bd45604761a536006474d46c18e421c6c39e883914f90a5614a8b6b052a32fc360829517be0d0478393c927b51b0614a83250a4e2f7c1a086c124aa1c469ed8ede8d831bdc4d586d9095e175c3328dd704c10bc690d806d0a0e2e0a14ac29511b20bc22e2c6af0ed229f21bbc5d7264d0a5617887c706723adc37c82950e550ce651d8ac2852b0ddc17886c10672278c5e58cf70676084466d85c516d21da414a45c58b5e357c2ca85ff11ca1bc42e78b6316510dde17887c706ee27ac2f2872b103e1bdc52d437785e20ce44ad8bcb19ee0cec2818cdb0e2233c219cc2f1279200842d7871b0d821f1c19c8341180e309457b85c50aa6084c2f68b690e661e9c357876902ca28fc2ce8c2b1822308c30c83770f6a066c3b0890b120622fc99883e5297e032c221882b18392dae4448b1f204d175e8ba883109d213ac2eb8f0894eb0d045ef45c58b5e357c2ca85ff14ea309c37885cf0c5a15dc61587490b8929d62d787210e36357c2ff86330b9e2c8c60a429599fa0a5453a4b698b5e1bc448c961e94eb1ccc9ab48e58b5e17743608d5f0b2a17fc67c86f10b9e112c399857711ca17143a48cfc835f0ddc0d78a7496cf115c71241af8f2606ba472c06f06ee18b40d788e50cf92d8e0b1857706b217125aace7d048635f4122816f2265236646c8b5496bf19544864b1f963e0d041a18bec96ab2da467d4b198b62375a561cbcb0676336a560c6f3063d296e4ad8a3b86820ce4603492786063fc2491c92306820ce45ed4923978a0cec65d492181ae591246cc341068630a236ec34106862c62254ca2708710dc62c98ac286af248c52d425786e221fa0eacb9316f5074e0af8dd08397111494b41b1ab32249a03ec1d50396081201cc07d2cbe015c03f803911b201fc9e481b083931c9458e41b180fe1b740d8807f24aa01f401c8cad274608cc51d8ac0836301fc92a860300fa042cb2f87d700ae016c082810d01ce00e4a3593a30f3247dc1cf81c90f3e1e843f281d30a3a147c0d884f106ae12a43c641d3a13242d483a90bf04ae24820d4c1a90a5d07260e981c904092afe097896e951b04c49b440db8f52036a518c58124851b76061807c814f0bec65b887c80fb01f40534525a792147a053d5ed014d0f761ee8bd088b71034647435fa86a0d7c15743dd96aa2eba053c07f014e117c55f84f3014e2a34301807f07ba116c28e8799114a2d8c36e94dd0a4a4fb48148a308a4b01fc3cc88a50dba0df4a6e80a7151a044408483dd0886019c292818a8dbb32b40538a8d0c060f74037844300ce04cc4e5920f0b02163436e82f916bd2d8e8be8171242a) (q (ReplayFast.packedGroup 6 0x2c8e3d2879d164521ee4c6887b1429315671c85e31c6d04de101813701b922c610488b098a711840bd456d8f6a15b21d6c3ad1fed314600f847513a9312e11b934c988f2d2c03795471ad9311669a8d68988307140a642c9a4da050416449579a42315c68b89571a35095e39d825696832d046aa4c3faa420c0ca44901097a72f4c8114a57923213b22e9c2450ba644ec52b4c3b847e0a62072c2c101c90d263dd8348987301bc7b147518be61d42045c06f01153056b168c1495771d7c55d4c37816a4e4a3e7c5630f9d298e2649656817f02fc53149c3870251224dbc59113850b1630d82c4912708ac4db47b18f3e224a091c7bb02451d663d8875893df27bc146458f80ea163a2f5c7c70bd50f361c983cc88531ea4214469f8b9a1a7a3a8c7c30ea1005600a869686df1ddc1b7499b8456266a14cc22b05311ab62d786ac8b8307dc2e0414b82962fba617c8d316e530b61cc83970f424f7259fd519167e2d1c2248d4a870b0d1c1c249e983fe080c4f44c21814a3cea0a5cd711a62443c6b541498296052401447158e2a559416c95748dbb234c199421d8b46125c10e440582fe0604768431184221b72162c2c52c890c36188830d080a3da2186c30d06163dea188d01b205a0c447b34a1ba046418418690348f171e2c50d870b0e1a444a0d0c23f066902760d0809c982f1af409a8c1698330b0c94d40e1887a35f40704c1781ba289c4154c15887210ec02e8bf6981b3dc40198f30981345d48fc42398472288a603d173087a2c020a9c6fb02a52fe6511824a97db04ac4b74be7839e07143eb4b2b8022576a592c5a5240113563a684d505b2397a1e9c3d328352bee5928b27223a2cd21e9d26b15f5037e70580df01c60f4a4f6c9ed2562258257dcafb22e616045954be389c63b4c7a7474d8e9a2f8c6cb8c0097c71d346d68dae8e6f508439b48478b5a28c42fd47738ece1dcc4234bd79896314a5eaccfd18aa33da29dca9f0f46159c29d88490c792f462a58af8975b152c71043c987923272184c30921ce3f2418290ca92c3258416348f391e60dac69c4bab99fa33ec67b93c318990c265d58311061243225d5cf93060e3e7a5b5c7b90e252d565c690068fff1ffc1484b218556235a0e8c1d122a12c0699391752835038621d843901c22ea257dd26b22e627b470082c6959f100421c4ac3a4fe3ff2538ca712a62327a538c37906d637ba537ce4106f2327252fce3f1c76111470b4a4b965233e42258cf68f9f1f3c3da87bb1cdd037606e8a70941f017421f45db944e0f3c2ed4a058caa194c667473d8e7a13b2476c8ed206907460e881c7040927a604e89da928b2e348354923983e33c40368b7e92331e7c39e452387ee148a479ccb106da322a476ca4b20c11cf63d287a9138d1cc681a8711a0c20c447b84631923218c20c6c9e906760d146974155831a0552297ca3f0a5d124e52f849318d23d4a37ec01729251bb664c84471921022e109808a8b33103c6a8456ba11a3c0c0788f4683fb07f4102800901ba00a21d5c0f501ee3b1a04bc09711d90a560089544849f591414b417b825221f2099c2330d3104b68fb817b0c8e04cc3e183ab02f64f34947837d07122bec096826d052a495401089c327b21a5c34a8729088619742a88599049e1c4212ec5170dfa13c20bdc12d075604cc14a87c304da2bec1cf821702f615aa127c25b049e097477a456ba51e0da4136806f24aa281465d8cc5178a2c84623815f0aa604f449b80eb172e332a1d5c133025a1bb42bb87c30df21ca4359814f04061cbc0fc81ff1b0649540108731136216cc00a89fb0b3a0eac22a856a8e631f0c37c87290d661cbc92a8021147a1b6428b471187ba121c19d8cdd19b2292467246ed825a09b419c8ff28b3304cc3e1839f042e04b43158695031a09b414a88ca890f337c19d8bd085731bd45b542ad8e62063692a80210cba197c537412d82661f0c2cc81330bf20ce4096417b80de248a096c1330f860e7c10b928f0bf20a5492a812d0d1a05ec15c82ad031a23ca15cc06f0e2105ee34281330be617b42fc829521321c7c243817a825b04cc3e1839f042e4a3c50785f30bda17e414a9255004204b438f86ed05721a2439e817a857301bc09987c3073e085c2fc82950d320ae48d6817a8ddb17e4096871f0be617b43e19255004219c44a286891116109439e8a3f071a0a4c3764945a4aa459c84a89451299283e2f685f90f8649540108725025a2e74342883914591bb62a783f5094a423c84f909709221bb24f4cbdb067a2fb21dbcbdf068a351a099c26511b204cc1db826d140a27a43238cbe93d30edc502826d24aa19c4037908f1dee41cc84d8b29179601aca3643b78266191c099868d13d206343458685052a495459e806f2132423c77b90731e76147c28e80310096122426783b710ca21bc3e887eb233649bc848824d23a927a620c813291e719143129255251e4f341be8945165e2c2459a8957164d1bb68478ef7213a2eac84945978dda520a23cd255004211e44fd42b9a4aa1a648b3823310e64252099c295251e1f2c1cf8217026609b450285970266281413687cb073e07ec8b182950ce229dc15c908f20e651bc84d45978712232a15cc697088649545074133a51e04cc1c487cb073e085c14a826502f72514465413395860ae428e8d830d12) (ReplayFast.packedGroup 6 0x67434589a90d0a495420980450d6e003c32186470bf217bc2d680210ea6040c9c683670d2606c634589a90d0a06c20cec9a908021a14346868b24aa0084388882b0402080c0ce80dc8e2347dc38841b18d6e20e40d84711a4aa094c345868d0d0a17e432386431352189428f84bb0a6e152c3888cbd10e51c4625d8cbd097631743888d49198635849e18d6499871ce494f8d42997b01bc35b878c90ff1ce443f423d8e4a08f265dc2030666050258bc9db162d2c969368911164a092a5cad563172a17ea65ac39728ce0e62169d41b05a531a66348d4683c716a40f145c184021702659c7c30e551cfea1182908337066c99742e98e7e0ba49924773a2ca01643bc44e38b66138c3b948778b5a37fc43b85fa99631294a074cafa6ee16bc35889fa935749544d58bde9883035c08c42c588720b1421d48778e4e1c7c43b4127824e3102656c26b173913e627c830c934f04a44d3935e989f04f46274aa78a062a9a506c7c7141932ae1168d8284a7191c1294c8fa64e315e9c88a0e84a71a342b984010dfa1a3434586850b5a495401089a90c6e1ad462b891904a613a262bc6850dfa10042f785f90d1a49545d1963118ae01bc8fc900098af2224439905a96f7246427446fd8c8e495464542a3a10a1bf45b442538b9a2e8c1518252964b17bc1374b158ee2173c12a4adf8b5e50da56cc603245204b255fc6f916292a66205869693e30e844f846318b5218c23f7c06f2a551c363868b24815b02148a387ef11b647ec0568373288929ee037950094272aac4a8476b80721daa4f9c0c10661275e0378cbe91cb1cec1b9929e87df16bc39284bb11ca0fba4aacd831afa1d923c3c78715bd2516ab885072cd923963ba876910722dea46ac07f0259215651b8df4900300dc1dd477984ce00e23b8c24d0edb00e4315476784160294400469399a20e3231ac26f1739138e3df85af0ece18d434289d716f512d69a6908688b311648b341f183de07a40f8938088f700e45ce43f18e522394349438387064a8a08cc03902310f261be8bd4866300e408d42af85ea0bdc00f8a98821712c49f941058c1a09e2069c341275d001e9e4800681670aa4a464081861a448ca4c854b2615001e0038331016600e403a92551d22007c51040078662042c92a8e911d1647dc01c807300ea00a4069851f0a3a276c23d800701b2041451a4007a3ee4954748803900ea01cc01480d30a3a276c003953b2bd615e2003c03924aa0cc47488263269a2244b0785af0102100c48780071639042e92a82210b62036444840d3855e034c01c807504c6042c1e483f12bd6284a1f8d027225a06321e4d2551d163d3cb238a7b0b961db2085c2af24aa3a4401c807500e600a4082810b010249549b783c9114a49421e4c13115350abe06992551d2200e403a807300520cc48fb8263111247e457c89db08f61dc4628953b11aa4d342018ac881a74954748803900ea01cc01491f701a613cc8fc8af90ee21a0ca9d40d38662030c92a8e8b07920abc13d80d307920abc13d949b0f310abe061837d055d0f2619880c3007201d449292551d2201cc0148e8b23ee0f241f8829105663d3cb2385cd1c4a11ec28e894488f749547a784b510aa138a1f8c33124aa3a2c01c8263269a035c11083f10206106a1e4c03900ea0cc449280c324aa3a4403980291d16098c1e4847b096a0acc14880d7285e1de456c44b59d223a2c2d68f4f096a399a1e4c0c30662495474591f70a3a0f841e482910566591c7128945a0b649545e0939511a30d1481343c981864784198c3f500720434206895505664bf4088810924aa3a449b78e8b23ee098c1e491f90a3a234400f809902e60cc40ed8e4e86632bc419885af1535234692a8e8b195629b21e4c039021a10344aa82b308ae54ec088810924aa3a4474591f704c601cc03a83c90052276c55f85790f5250bc4f989d08793115c206810d12aa0acc97e91f724aa09f46de83c90a3e2be492a95eb054223444a243c98072098c6c1810d021225540d58457081a0acc138844323ee15242a5853707922a7c2b38c5710224f5c6f34955a3ee00e41318c8f0a3e255403784bd2a7a2c724aac51d1b0613cc088844300ce0e7c3d7818d12a9323e01c8263191e32ae0e0942e991f47dc20681110212043492a936f007201d4647806f225a2be42a4854b24a2196c58e4c8f8f3247dc92a8e911d1600e41318889204e323c088810d007201d41cf879f031a0cd41fa88d2991f492426c818c91a316bc46842df84420b7a646d14501f9322e03f8b9c990f495459442c18bf22c6a14fc2c1053d283ea0d8a0f0495320e6a28b3d0896350a09bc201026d034670880d11b31225e44b8c9c98fb138428e4c778f3e54da63ad4851c1931ce2a0815098df01bc6a2428d8c3e0a32636c4b908351ec63d487b098d701bc92a8d231a8e350c5ef89dd1a8931a66a48d23223a34ca1e4d255158e2edc1e48c9894d7182c53545358a6a501a3c3c7a10f4e1e1a069d60f01a629b22e8c5d107ad1c5e910871698cb313464e85e31935318e74b917c935f26bc13744238846474262fc00b11020d3a62dc7250c051b862c086e0962f246427845a39ca2168c87e85a721f5168e2d085a321fd1c0658b90f488e30434a0b87010b2211c262acc5519ed316671e8c9b2caa38da62bc6c70c79)))) (q (q (ReplayFast.packedGroup 6 0x117c22e875e90f30fd44be45ab899200022abd5b90e5d1426284897c8a5b15542a98c990a66325a227c53f02a100064be8001081e39ca000c97d1d320004227850907ea169c43c8e8c8a13101c744444f9d0200041fa8e990b4e1564743806f22963a32000c001089e101c751444f800200d42278ebd00023a6424b85570aa653f443588ab0a121c2c74e444f806a3a642d580010aaa154c22788a91d663ae42b7852d1c5d0006209800112d23a642d5844f083225c24b4c401081a25a243cc04710f25452000c40d000125c6206897096673c9c76f80f1203a407ca6b902a9393001c63089c88a6b14d436f4b31948247d2590c66104352beea2b821a95d301bc58e4aab971a3dea50bc36b142d14d629a8a998f7e247a271c78110c2138a532c26517390d460ca835094af04f47b44a4796fe34f40528c9294570b0c463425798aa33f467c82571652292c1098a4719ce49a48bc8a2a948f315412b8b290426292c67e8a4716da15b2523ccfb1172238439d8cf90d8e0db48f94a2b997e27944f092d506fa048c666425799f633f462a8bcb04ae2124632425798aa28ac6738257197e28ee1c3879884af33f45e5821116da2e6412b4a2b86fe480a35accb70d6912fe25f92cc8edf1dbc6a24a2380de346459e82d91a8928861ba81471ed11dbe0528c9a880b098c55582fb10fa1dbc2ca4307880a3c3a182c305060e3dea3afc4630e531504b3343378ebe0cdc2fc89290f86198c3948839145a08ec13349f78f96086a4fac18901e20dacaad49ed8e5e17dc4a142398472291a4e9d521281a1ae24d4c663236e11f47c1495b8a1e1bdc91142ed80220bb41974941881e3b0a490c1511d99211e1f484408eff125c24c8f7a8e23093438882e126a91b462d687210e3617c445186d1017119963bf84bb04a610042d784af081a10642a089010042211c390871b0da6228c2ce8a25148217342e7866508724fa403f8920908f094c423492196e2256c82d42c5a722026c1624901800e046a472c27b13d9191632287868ccb143c33248d785b2033402948b1983e051c5d743a7874e021ca4047ff8dd62daa3f7c5cf14751eb6409872e8ec3001c03c4741a8ae213237dcf4301e642da36ec0f101ee3d5a360cc8716611aae0788a0883a705840e9469fa1822c4a222c4452ae1072e108862d03951a3e44486f70a4d0afe32a82be8bd73bdc8479091213627dca8145e981c24fa22eac62d0bd1167e35989f48b0f094c4e9419b8e82066a2bcc01118a114462d8869e88b31f2422c4503841a22c2072c05d01c9020692a808084bb513c12e43578d1e0d5a091c213024513c62d786c089bf1d8441b44d1ace21b72001c5cd000511f611485ea88f3094c5f1447786821442115c22b182d0f163308478871717345d143278b5e2e4a18ac8b7238e230c1c9880d057e056497d42ab87a24d72148d50f11ca204445c862504e2470418a82b284371a6c0818698826b0844281918e822b16c40d8822107e62e5205fcafb166502ee3db87b31c81020630b80bb0436020405f8921022902fe04084770175020605f803900ea0aa41c58080817f02ec30b89212a9102ee05d840d0c2e248420c960e81772c84206803900e601d4003864b05560aa405f838b0c2e08a418980bb0b3e0ccc515916d22ea1de4ab68a1b264e5084aa0813481770aac18980070c960aa405f838b0c2e1de401c80bb00b2286c09a80d905222fdca0d8e24852308a42688a190586288c647847d14ad02fe20680bf08324782127c4df01bd068e25e86aa817f02fc20686172c8a4e3cb0740bf871602fc154922b0619067e3258b7282df328c13740d5a24a167411f82f8817f0c9c9c780d5017e235a06ac61703464e3c2c382a901aa5914a9140d58a9602fe2a380bf0c2e145c06a819e817f185c007803b271a02fc14840d5842a005c06a816f0ffd067e28b938f042a0f1426e824f0216067a127c6170552093a1e2c517289e1034003938f2cfe0c4c1e284f08a0b001c3bc438b87161e62275c6110cdd0f06564841a85a74f242218505007201d4003946107825544169879f078a007c2bc91f0878b45cc3bc43c18f5a0c4a169c941144104d61698135007201cc061844306261414003877922e60f141e0858123c2092a1e2c3c5077e13ac3cf87a50df6104406bc0d7143113ae5a884ee85a700e400394610a0a030c221831300720b4c00395eb09e211d68b98266883f13b427585d507a90b4e9e48443018600e409a807500e6141400391e10186110c169847514410b4e12680c308860c4c28f8af905a61fbc7a59099219a41ec86e8035083d04d61e880c308860c4c282870300720ccc1158075242a04d451045058a0a1fbe92a8bc1068a4f249ca4505a79247e492a93951782019c63a83cb0fde477c2a58b79171a14148b593aa8fdf49549e4939518ea2f041e591f90a3a08640338ac704122404800867b0fde2ba462c49759c9e224a3a9cc2512ea2bda2d2d05d0b4a4102334c669087217342ec87788e232e146cd82d519f113469a685d92721105e20b8a9888c3222c5ce43df849a00e21b3c4d11c3106c622a822082071064081419d96560f7a081c253020612f40a882530bf2040c2a388cc8207067492a80210d1616b42f786851352094c2fc90510df6118441c86b7020606c453295bc8207) (ReplayFast.packedGroup 6 0x31692a85410a6e100c7fe94790566364443940b78a8212ec25e8489094a31b43e58ffd2c62041c4d1842324aa00848cc821b09fe02dc43983af14f20eec4329051004e57243e884cf29aa466c36540b7816e031458b851c816b040c05a809300ae087e8b9812c81ef0a7c2fc854510f215bc2a287c915f62d52049c09308aa087a049c2a50982015c2fa84150972101c1fd9149001a42cc04982c105be03dcab942df9e4603cc7fe42c19dd23b6c07a8ec08127015c01782c101260f0416f8ee48783015c2fc841f1df50b7e760893d1dd10b0602b802f0bf20934338841f1ff23fec2cd8ffc854b130402b85f50bf2040c1268671082a0f0416082a505be129c8a4851f0a3600bc00787c908ba073426d821b1e0242dc85583c50b3642c2152c4b9080e147c15281cd1e010b061608f8e883f073428f43c18bf2040c25c851f0a8a073443c90c485bf040c92a82df217612e424a8b7e85bf17e4160c1cd0972147a152c6dd0df50a7e2fc851e850b1adc578421f820602d63e5916680af040c05a89a30bf2495410f916500ae016c8fb95c8843f040c2fc80b5043e49548bd82b3134617d4142851f0a3a0a7c15284a508361e84081821f056602d44d1843504c617d42f792170c4231dc50a84b5145d0a96a3d8d7929e10a7e08191670d32088432e8a34850b040c22c82de843f087c947422b80764dac5f3814c843f495405a85f9020606c4115821f10c64e64439421fa4aa087c8bd810304c60bf46c89163261e08841e0422b816a3ff20d8c7cb15f502d62fc822b0bf2098c0d886890d2210d492a8b2b1b0633449a380b515d206320d8c6890d2206c421a82630bf2040c92a917b1656103c22e851f0a3a12246c1816b097a373c5368607052619c486d89bb1486552a115c45d0a3905ae4c68884816b4d1c4a887cc808b103c8b9806f04c6040c126867102d60a7c22e8631016a098c02286910bf2515c03785f5020617bc92a802111122be48fc82b312621674142822b095e25ba14fc45d02d645cc2fc806f04c6040c1268671156618c20fecbdf1a8e348caf98d4282d702d4131804522e61a442fc945700de17bc92a80210ade07f428f851d004e0fd42a4854b053e1e94ae4806113d205ac5fc8294853f17e42b7851f0a96040c1fa854922e6147401394570d2207f405a85f504c649540108633138e10a4037822b052b063427c87cc8457495413f828510f61f34aba89ff1db907f625d8833047907363e4845d15f5036e25e8295223d02d603285f9012b12f4047d1f70a3d01960328cd102a10196047806504c6040c263824d1fe62ccc9cc9172811f025403285f90bea098c08183b705664a3c431808f23f24c9c1268671098e18c204ac5f900ca040caca912d04c6024c0c082a518521c2c5319126812701bc76d408f811e3344a88837d03f207ec727848f1142286439f408fa2ea244c8be4065816a123c0329327016a17e42fa82630206093492a8671011e4cd41608541052647e404983ff0c61024e92a9335012a024c17e8b24812b00fc92a8021266a126406d8093854e4a3a047c01f016a59d2032c03f0bea098c08185ef24aa008404781f903f601940e68093012a2c94214935d22ea45f41e8822b0cc21a4462941cd807e495401080290256107c4ea880d0387115473b4065807e040c92a8021002e01948f8840f1345023e01f82630bde170401f9255004224240e1808f012620f40b88b24838724244ed8893005208148be812b104a038c20f40b58bde02d406381fc816b07340e1890924aa008405a8149058107f60e181cd007e495401086e1053e15740b881fc853f0f4c14f941a8dc307340e1890924aa00849ae86e10cc62092160cba504c6040c126867105824c9c14e8631911a4004775904520d2413c0188631009a182c6d5905501ee0fe482d488da0023ccc775904520d2413c07894d68dc300fc9ae824b29e62fb4014443589761c9421a86e11c3510d621a854510f317e436f48338f7e1c9448f43ef95321b7a00dc725132e3a2c9b783ee8007006c00685b10b9a2c6493291490f8617944f5808d128620cc22a8002903b2d94533470d8b7a1c32406c91907d6107a376c6ed16251dee2d7877a8f371e6c12347dda28a3b5a208d255004227ea15bc2b70fba284218ac26704de0164208400180020c523efc00123890f3600083cc8eb300043ac479580022272075c00101d51e3e000881c83eb00040fa477780021f7a3afc0011019156600088ce8aab000446245538eee2912296c4cf0bd514263bc8cac820f041c7fb449991260cba229c855103d113e4918eda87c713cc5708888822f046c08b80d905a50306060967f05a6046a111c06f200d07b65778507042207b445d8d0683db1ee42838211129d04ce11992cb04a604ca0f3c245025906d62d788390b390006000897c808f2a441e94001881e21e41f1853300020f8c4be85590aaa114c721400180020f8c4be85590aaa114c2a38ca080030f8c4be80010f2a15642aa81ed03ce1e3c023878308a6088c725404792fa0f8c2b7844f0a1239cc0da8e7f008e21c420688651b623a0a0dac5091ce606d424c8e9e87c715542a98e2f07c614b429b85531c3a14f43ca81ed03ce1e3c2a982231c7516ae01c8b14889f1d7c2d5844e8ebf1d7c44648a9a9ba05423afc97d08a6)) (q (ReplayFast.packedGroup 6 0x11412d87cb03660a6416a806f08aa45a49a486250c86255a14cc01700de096c5a58b3b168e0d1c14c4045808a086a14cc7b9027a0dacae64045834600e40d9801704aa4a3c5ce91730a3a0e3401c8255002e08cc3218765109a2c545b490d70089096e27990d500de005c444421b80de2fac03781191692082c69b8195002e344465c81b3068e01b414c93491a9a033c10d8d6715462cfc12d421b80de34dc1c7823323ca15cc279821b0eee523a14ccd110886068c0378d671546096e3dc813d25e9068e0d991e50a8a0e3208cc06f24aa00e40d18d671aa601bc92a81a31ace027c22f91e506d201bc92a8beb041234dc0ca838f043206cc119811901960b7c10dc15f02c234b46ae870305420e320d1c06f24aa34dc5f580171ada0d1c28387b9126e2a9caac4165881a490200bc24d0eda059412680390f8e100c0108495073e07ec0d180170be617b422a91690c8613fc89c86870ea2174c12a401783461f1c1cf81fb092a05941268039002e10fc6be8254802f059424a824d0806068c65c8039002e095207bc5cd1026211c89d401795a6173c6be8837048e2dd407b961f002e0fe450a41a3892a0594126821b08aa068a10dd34d0b9e49ac3e3839f03f607e41cc8add1d4a587c23e881f05ba232414c860f08564d220d1c165269a173c24a926b064e1f1c1cc92190806093401c806f14b6086c9ed8b9d08c244341ae801715aa4fe406f81a3174e143c1f6421b849a05949a685cf0752125493583270f8e0e7c0fc9219080600e496a92810932222c46483e92c5a086c29b8981095a096c7b34499a5aa05949a685cf092a49ac19387c72432093401c8a0d210a22bc24c449582ca19b433084030e21107e38d86190369100e0b2824d007246ba1f6c06f1681091601a80311d81059620187c7049a107c4db8165139629dc34a869724820914123865d081e2c44b0f41658f8e0e64201841f24320fb40b2837d24aa093401c8255106e4a6cb0f8019091e51dc256825b092a3d9a256cedf29de3b2a0b2d2550042093401c823308c221540b2838c87db1f1c1cf81fb0732107c2f98403136e093401c89a90cc649b485483ed136e17cc4d4824d0f8e0e7c0fd9163210a0064331926d064e261c207921900720a1424cc48f0f9a096c76e4495892a0b54b1d8af6892b2fd409e8c7088b3050c6534429973e38fa20fc24d00721f1caa891f707de10a2201c41f0806093401c87c72aa247dc214d3e917a5107e32392550806093401c806f23ee21cc5e94403849a00e43e383ef0d1a53fa1f7d5512ba50a662e785ad05310fb6886846087ab002492a85b111a90f168849111092a3eea1e0c7690eea18ca1d7c209068a58321abc805101247048a18a5285bf4c343c742c18b7647d2152ca3711150a7e69e80a516fd0a3e040928a851719c4145824d0e0a180c4c5428b849a19c438286030bc60a2a12cc5e304b10a2e170825980723bfa10dc6030b2a20c4a448e6083e7306c15941c38a5e2cb20d8cc8d27f9040e62788b081ef1104b168964818b091426f8686816f00244cf40b58df22372032c00904dd018ea7390b30d29015e3d286f70ba10116145828e805f495401089fb0cc242cc0318258801300bc004806524aa09946689346801300242fc81b100ae17e400481cd28ae01bc2fa85ef005e040c92a80210ce21a4422a8407126201142ce8607025a2caca94848907ea103c05a80b7006e2224559944102d6200c81540b59ed6411480e8889156605ac180900c80af17e400481cd28ae17bc017810324aa008412680570d22031451c8633080e031457c83ef08aa4954207853d016a1ec400c8b2b07aa2232062caf90d5a031420390451eea127483540c5880e02d6037867107ea02dc82240578bf206c4004c5f9018a002402b8af9163603dc01787c922be07e42a285f50bde040c92a802108b213fc10d859d0e7a1bfca738259002e0d5a02bc0571fe6150400480c5020617e492a80b51e463ff47b1841b02fe152c6128af70602225c22380f3014a3fc460e8edb11120fb41f58263269a285202bc5f9018a150424480090bea17bc0819255004219c4348868900ae16743038ff319a2225c80280b51fee3c8c7b18107288205fc2eb4009818a17d42f7802f020617e400481c315f22c6c07b84590f92268c8af9199043613fc37781f709ae25220e1c5f9020600bc2f785f5018a15048fc840f1346100c0e186ef09da080c73b41c3a3f2495401084730b3a1f2c27f4009881e002207bc45d15f100262fc8103005e17bc2fa80c524aa00844d1800915f22c6c22c87c90dde086c65789fb0d7a1e32004c1030bf200bc2f785f5018a37cc92a80210a8247e420186230b2611cc450800916f503160179000816f41548348d771ee902d6081802f0bf217bc57c91f9095a0fec20389a309d2002427640938f0652c2004c1ff03f2080c0e1800880af20e458e402f816a15bc081809301ee12ec25284bd091217e401781071fee40147b190071ffe0ef443288952bce23fa017c0b507ea01bc05a8103012603dc25d8423097a122402b824d0ce2103c01780b7077621bc3f98841018a3cdc82b94551ddd0316017806f28ca3b9c79780f105c502de0378ee3209240fc3558f2a816b17e40d881030126268c07b84a50bea17e405a80b7018a198422c81f30a39) (q (ReplayFast.packedGroup 6 0x4c007800d049605242fb87c7143a46dc0fd82cb221a231c14c86330b86015c310844107de24720a4c4d70f82003401d804504ca09bc2e7824b092a00248fb806f007e05249018c5d094a06342b58ec506f2052a0a4c03f00760034022826504de173c125849509ae1f0426d8013001e0e340a484a689b70114132822d04de00248fb806f06fe3174252818d1d8a07f226bc00d00760114132826f0b9e092c24a800923ee01bc01f921918ba12940c68226894f01bc2538150898701bc62343a19e463fec7fb83a123dd0fae004807e848b0914771802d1e5508561f5844083cb054410a81e482e704240888505026232144e8832b02e50fc63e183f08973389416940339e5600cc7b544b58c6647d4193872a895b1b4c51386f0890b1ad424241cd99a20732253c37f18d107360378c5d1a8e35240228bdf109207346a144a580de2d2c5778b49168e254c59c44998c4227ba24ac04523ee4f24119942f045a3ef4635429985324dec445448d8ca21fd4372811288df28c40e8446b8886030c08b4461a6de494221dd5dd00fd10e616993e8826f12a421d86b10d6604da21ac43518b507462d782a080bf1294905858d2b1a4fe402f81d0881316bc72244058b9a0a82183cf0f060e2e82201c523087d09861308b6c87f3272c2f48ac287db16b415043d98f0a49c218bc1511ece0bfe22c8b4e847359640a88f66844b048c76b42038f3228742a1871482d32644a7841458012049605b929a80c3173c1504005800a01840fc832b0b9e080c09882f90b0a00240a24061844a00141318169049a01842e78ff30f9a049476f82271e4e0bfc804902d062e409c1ec901f27ee139c8b984cf16024094336848d04724fd402187d9203a21ac6c343d9a05a40243e6804d24de1f8c3f5889510de361c80e85b108d64fc4812848929750c5e3e695df22450bfe002826302d23fcc113806f03f2080c0898b3c844f3b7c0788f2682d308943e6812502d108962d78005001207e42e7814482d31f348cb9122800b00142e7822700c20924195929b04060fe43e640058b9e00e4113806104920cac0b483172536080c1ec83ed1fe63b7c1499123232e3c9c20182cb156209c41548043205603c4016902d20121a9417f8489203a47bc432886f108622543f99453000a08940cd84b108de4092201c5cf0cc62dd44da42278b9e0184124832b044e100ca519122844f173c0308249065607e43e682270f420e7a113c5cf044e13c429a44038b9e00e4030824902d24a6c0a894030a9a1b7c392816514562e745ba82b287f316bc91483e98b5e0fa21f6c0612536080c2e784c30b5e02dc2fe83e994561b4c15bc2b705950f660228ff2838b07140e7820487ab162c2c182a0871732940a88f6881ef172407b434797d62bbc5ec8eb117d10bf644582f790260a82178c51327a90b5ea0d8a2b07a50b5649686328543180400485fa8437008401e8b2b0435096e9c8873680833b3c1ff8041081616c4495825b121e20ac1c5926500420a82164c5e5094e2b2a150c98901b90a662dd888a852b4c9c132425b925610e2128c041081608844c88760843716c403d82210012037444840b78f96002401c80b681cb16bc2658ad8816f00245ce82930436094c8cc81650cc619c405b917f07b22da4128917d08ba47e45be8630816f094c8cc9255016e038c072823d880e04b205bc253001246640b291630b9e02dc10d916908ba08f4813840904922f44247423d82ca236205bc2fd0012094c8cc821b047a02dc5ce81650cc64abca88800904b62b1419f87cc84b715c48fc8a9a847b00244cf823d02ca16bc0048ad8847b094c20391988437002433186b7043608f45ce89510022006484283d511ca0bda11ec0090cc64954509421b8012267c00481650cc6495401090d704360b3409682030b622dca10dc009173a094c0b2866324520944195832d0b5e18cc10d827b05ba0ac210dc17b158a21f48b6818710962c6c5be902705e22f320b2c66324aa00843e181650012094c2f685f31f42103c11e894304361be440f84250c3e49b48bf8cbb080a0acc5ce423d82ca17cc12987c30cc64954010821b0df2114c40f8cb30d5e1b8a10dc1650be617b4004866324aa0b2419389eb156e09fc64541ed8c6e161a0b2c6631bb21f0c0b241a3873e46dc707407795be002470d4045808a005c4eb404580de32fc03b806f008a0b8457780450ce201dc688834323ee01bc1708b470bc61edc11982110a0e07b459c81a3169a15343e08c5d027a39645a187030c661d1c3a48b45267e2cea0d1c07723ee01bc02282e1168e19c468883430bc61b1c641894480ef47dc022806f114a01dc5e381a305ae346c68f8d210bc60d1c42486c718ba2514060c4430181068e452806f199647dc6628cc9008a01dc5e38039173a13cc10c839706d22c7c49b899480ef00e45ce84f304320e5c1b488a523ee0114338806f1882467458f84430c06027c3b88cc9198a2f1466595710d8e01dc53d894480ef22e447091c1117623e4403806f2ab6257462e854d199501160378cbf00de01146a2928f0f9644dc01c8017046601bc1c0807704aa2e743b8908516d208f4247829480ef47dc01c87cb002e08cc1cf8b9d03f20b7403b8632808b01bc0228c5d19a231ba022c06f008a2f7a08cc06f17bd011608c821b0346) (ReplayFast.packedGroup 6 0x2b614d80ac848701bc3b341ff80de400a0f1c05b08e106fe2c085da8347254419682d4828b0c0c1878f6481cb3dec80c83010f9902fe21c84011321022e045950f03d606fc45c403f891e003c4ba403b81c2272a015c11b2a1a163a009c46327d23ff2007c013007600ac132803f033e0044007898d05ea2bc411b80be802700ec015826f04ca173c032803f033e0acc15a8013001e05143d487a10c365754337838302a203942fb855113da12ac5654145807600ac1378265007e067c159805701ca231c06a40e5807600ac13782650b9e015c0e880d48057015c01588d91fe5010e548857680570034008803f00ae067c01580431fe6052419c404385661e843d3960715ce3fcc19c857705861e6a015c03f033e0acc02b803b00860044006802b0f421e9c60c812d0b2a1dec0f1402b807e067c15a82b300ae00ec021802b002200340d180e5024a180c569859515e203543788a7d06ba1d5424484b70a420512092c1250259039601f819f00ae00ec00880e5056a1ef414280d50e36154a0d1c03f033e015c01d801103460396072933703c72bc406a41a380ae00440ff419f80ae00ec0218011033e068c5bb817b03c607fe39287270e3e2e3c16a80d483c71ca40d1803b00ae067c12989170b5a0ea412a8cf916ee177467b81ff03c6537462641ff889615d20f1c6250cfa23ac45f950f0c9a33f20d1c19f007616b40328e45002609942e781a30c7622a43e38942834710340cf803b0b5a01947228725049a015c021803f001a3ff45c781a327ee143ca5141a3a3423c8c7fb8edb1ff203ccaa6419f807618ac1378647081a015c01d803f1ffa046c8fb8a4a828b3fdc80285a9077221947f88a811ffd03567f98927200d02fe2c98a1480af015c01d803f01aa537494091f7028a53fc05f811b0346067c1e482b48347292c96b894c833f189401d814529fe47dc02b928129ba03540f1834b175502fe01d814529fe47dc02b928129ba035405f803f0886068c26c819f131a2f520cfc0bf0346136401d8443028a53fc02b928129ba035401f8013001e078c96a837d06be0e5c14181f9033d068e221803b028a53fc8fb80572502537406a80bf001a068c31281ff085e05245d541ff8346110c01d814529fe47dc02b928129ba035400681e325aa0df45d48799251e0e5c0fd852283c747dc5ea41a3807e015c06a803b028a53fc22182b506fa47dc94094dd17a905168fb80d5017e015c01d8043007e004400681a303f2078c0a48603266e05ec0968af1111e05120f1c7a90f421e9c5bb8335136a1e6a0bdc5ad15b1035602b81e30c76015c01f800d001e004400980bf0076099413781e32682173c0048f4f048605ec52080d503fe51dc9158a0c849738fc5c482d91b3d07fe05f803b04ca078c13785cf0012587c7a740d5846e004c008800d01aa07fc1b04243846e0aa430b94350b7603541b181ff83fe39820f1c03b04de05ec05f8265046e015c01f800f03c60f5453641e380ae00fc159803b04de09942e780bf0bee078c30d847c83c700ec13780bf0df2015c01f82b504ca08dc00782b320fa173c0098a15148205442a881e2817f02fc02b8e2b18e5078e25886be817f02fc01d803f001a099413785cf04964674121404d830201340f1424384fe110c01d80bf04de090c13285cf07da51cc006824b00ae00fc159827b056a0da4004817b02721e8c2b387cf0c7a48bc0ca8b6f1b820cf414c427f801a00ec05f826f04ca173c1258057007e090c1f682b304f600240bd947304fe159c3538ec50896559213fc03f007602fc137824304ca173c1f6800d0496015c159827b00124dbc0e89023187e4182121c0bf007609bc00682650b9e092c02b92d5007602fc1378009001a09942e7824b007e09fc221811b27d2090c935427f80220bd405f803b04de002400682650b9e092c02b803f04fe09c4159926b06b2118cab9846320222dbc1738b6084ff00ec05f826f0012003413285cf0496015c01f827f056649ac1ac84631fcd0d660e0828e84ff02fc01d826f001a09942e7824b048700ec13785f70026015c13f8a3304ca57540bd85cf0f8e054425e84b4817f015c01d8043007e003409c94dd23ee0d6494084a5056a0acc1b4837d04e2090c05f93c914960f7424384a7044e2c22253c271094e057c26b84c3165e03ac67444d799da03ac59a44c384e220445f28b2701e23b7a253ccdf19ca204466c448787ba121c19d8ce519b2204462440bfa50247dca6e833f094e110c762811b017d129e19f8a0107ba2af45eb8507221e24dc6724243825a421412189b510991296006805729ba010c01d8359094a0cfc94091f716da232a252d28123ee537450e93c9236e0df415481fb122204b4220ca4b17a90d665c594fe853300fc01d822682f7537402bc045046600ec13782650012173c02b81491e9e015c022803b04ca08dc137800902f61e64511417b8466015c0a491f7119a00ec022826f0466015c0a491f700de22240bd8395049a010c01f800d05324b4ca9685612166223214cc057007601141378265001208dc511417b8466015c0a480450076099411b826f001217748fb806f073e55440fc84c302f618cc38184d5068e0d14b13417b8f4a0b740bd833282931f1c50e961f103e0d640bd40578076011413782650b9e00241198043007e))))) (q (q (q (ReplayFast.packedGroup 6 0x6540e192d507023562077c5171f1501461268f6708961eec60f87050726195416c80cd040620ec47586a923c6053c33f80510c1a16842df822f09fa03bc2868193032a09e42f387d5105d08be19d8dd08407033416c844b117e1ff476b81810201053e11782d90caa1f1c354822d029e15dc0fc839b0406167a117c5171419080e2fb85171d6d07b68fb8e1d143a2dfc70f844b23ee307cb2680b106d207b41c0837d040608bcb2c8d59148e2f92117ce1f23ee59345bf8369183e02c40f6838106fa080ca898e22840732a48c18c5c83db054464983691c3e1bdc3e381ed158a1d948be84f307a20b9476b88b710ae378c0ca83510e661e4c319866d1b2a0b64066800083db307c0e183691c3e112c3dd8c1f032a5a220e1cdc3027a0cec7b341bf82a227347b3409b8c2e026cb228e76835b08ec9a6419f88b22aaa0bdc77f21d900de2c6823f006d04de2068ffc826734646a18bdf167a35240668211106a15b2070c4430266292c9f489cb08020382099c4430ed502e61bc8a568163140c18882da80f316c4202403b8e8a1d0c5208450805700ec209802a808f350c6a48bdf19a6350201dc413008e4d0403c803b0f9605ba03cc7c700770e7c0fd95512682356c55c80b1007601e430886370c2e26c429183d304c902c69a080b10c8e05ba058c399065a1fa431a4079873e07ecaa893411ab62ae401d858b0b261854308863b0c6e29444158a23002500ee05f80b3036900ae20c840d008e046c010802b0ae610045ce86470c76192c01d87c7017e06d433285c510262dd201dc17b00f20c1c9f4803b149501e66148af717960a2c6134047808e0f642068573080201e49e487c700420e7c0fc81fb03da00846ff8371016220ac00993e92a5201bc1f1905a8163289436a4079808e0f64015840d0ae6100420c80b11bfe0dc45718079163a01bc09983950172045ca9041338ae6554405c40b184a618dc52e928f0c7e33443e589a5071a06b423d839f249e0c540fc82ef016102e6641888920b501e61f685730f320e5c616813703f6004c5278a22808f103420c840107b202e4010864b0c76191c01c8079280202cc05f87ab146204cc65a8b7b0552011c11741338ae6505c8fc875d06b102fe3e3835e80f3103420c8401005602e459586470ae601e40069521061a10e41be875d0cd203941eb916d22ea0bd203cc40d0832100405c80210c76192c0da917b165600e4323857300f2249402d8059132202fc5b9801302660e64101879f23e258da099c2a904ce416c4b0847909a902e62b9833127920204aa889012a1a0c4c4df82190ac201d43cf8779022e45cc3f2905a805710342b984190172152c264802b033e04cc10c9499022e0512099c40d080202e4258802b0c8e10642a485370a96132431d864b0266067c9a24133823600840da8e45026506d63e385c28267046c09c85730e5a04cc0da93e90f1629bc7208e331c72327471e87b30ab506d608d8021033e15cc616875d087a0aa4603826f0e220984617833f119504ce3968ffd123623c2015c0b909921524258840d0802106401593c90f8e17944f5808d0e5a1cac5068c8b037e380c379913112fe0512015c02b04a639c2015c573005649543e581330d363ff448d8661271500ae6ff8589036a0204aa8811b2a1a0c4c8f08219066200ac3cf87d70a12212cae041b58ae6322c09b875d180e1de4137413780264fa4037878b1a8d02e60a881db240502ce2d78009090e11842f8871b0e421c9445184a50506008452081b50d6202e42068263001202cc2f8839f03f207eca5b82c7052a13ac200875c817300242d7848708c21c9438d87210172129414185f1114600844a18265133602cc0238a410d6213a420691f703860084209840103b62f3c09b852906b34fa482d41c380420e7c0fb840103850a0e00485af090e118438d87210172228c2f880071efe0d646ad845705050a561f08294894b00242438a1d08c1121e00484e30c9a1e0443086d086af0e2432242eb8d9a1cec1b69358851f199c2f2866b0aa109ce36682ea82af01b41ba8477027a0d5a05dd1f70e0a495471f80bb1c76055c0378799051e35220abc705068a495471f8157155e33f20abc7051c76495471f80bb0f32055c139828fa9ba0df464f83831bdd055eaa887a10e0a0d1492a8e3f01764cac147942f153e373484e822d0cea055a139d5510f421e6438288d10a3a0d1492a8e3f01760864252827318fa05c45b38a5f090d12961b48e3b06fe59ec64f42739b3e35246f7888704e641fa24ece3b0a0e2342243c705153d11c62c185930c2a12a2217c05726150ffe3a5874f16610fc60ca873b0fbd08ae595822a87bb559472f902687ab19dc637425187fe09421e4c45f111107160e2848e84d717341f6426184d609821dcd2552b510e0e10885692386285a1b0d34b27410516ab7902281cb1f340a280e486bf28cc397434b8d524c7c15e40778e4a01dc51885cb0b92154a19cc9d109ba504219acf151e8a127479e432d80ca2e72176d60707e10b5602282331bb607320ebc2b103ae0aca018c0311db50b0e22184b8809f0de4027429b895e2072099c7cb0265045e22181168533112c46b41bf8dea1eb201bc591037d00ce01b8032850b007c176403d807a1d82012c0250af10a0e30e859c84ff01bc052820b2369) (ReplayFast.packedGroup 6 0x7c08980cb233a110c92a8c2717ea26ac3f04077914a086400f840f25a654b42b0919d021a4f2422f844324aa01145ce84f3179633dc108825700ed04363b88109a7924954301840d080e117c00f824d04ca042457c851f08ae45cc207888c8213043400f81090b5e0994aa8879f0432101c22b91731962103c25892d32a5a13bc4e48b630665043600f810904ca115c8b9854b0b5e55443cf8219080e117c20792d32a5a272450595c90666400426680572931042600f925502dd01de03b8cf881af08cc7fe40bb815202ec82040d18a82502205dc4c709963ff421788ec80c316c403040af8b620a82055d06d1ff902a627d90408007000c03c409d801e224a041cb91237226ba039c22d008a01bc511823703f900ce003826480072c6400182b91965007e206801f021a0acc9e480330792007c08687630212044403981b3007201d432d817300de0e92039c033010601cc22f889680e7020c0198ad1010600cc00f803900e601d408681090222117c444898313ce02741fb8d90810700cc2798173000e1cb2019d3c908ae117c452803329ba110c088839706fa02a40558173000e020c48d851d14aa14ea055d255184e0d1462c40a98c7a38e2041c111072e00cc1be88a508ae117c0418c250ace29541a29636810704441cb803306fa53744528443010630ac60880a7aa3a2eda041c111072e00cc1be94dd114a115c22f801f021a110c03380bb1296020c3d18099aa3a3702041ca550a3a00ac15940338072001ca30845708be007c03a810d0222110c0339255006601bc24a8d4517be351c68c8d431a7622941cb95510176252cab883690f3e1e7469188b710ae220c97683db010613444698d3305ca27440c793ce8107007c01c810d0212044451481a70b1d00ce00f818b0072229422b845f02e6110c00392550052246c28e80331b36309c7098e372ae202bc45b80831b9100ce22f8173000e115c452802912361474aa887af003e062c08684430066350c6cc80d11c761d8c31688f519561f82019c457003e062c6c9845f02e6001c01c88a50052246c28e844300662f7c68c8d3b088a02bc45b8d230107471c7788d828067117c0b980071236147c00f810d08861d8c0198211041a152c5db4033921a2d5c312870904bd00a692a8d471c7a30a470a8e390396390200fc40700523fdc014801f000e117c040925500de3514019870127922222019c45f0156117c292800702220424086803900ea05cc1fa801f092a01bc05380810b4608a407384bd279241441cb829713b6020c0194029814e007c003803900ea05cc04085a308be08a40738035013201bc24a802901ae0eec43787f30152020c1448a2913a2276c9e4851c81af067c01440ab89121492014c01f24aa02640378d45014e001c0888109007201d4039817307ea02042d1845f0052122419295a28053125403780350452039c1dd886f0fe602a40558083036600a4146812f0db606a4452854e8133001c8018081014e026406b8131006a05cc00385a30776219c3ea886f0fe600e41fa824d01ce401401a90011ff6087438385d528a504c60b9900681af05cc09884bd16390266084803900ea05cc24480d7013207945874099845200e40848111025e0ce404c86e481af1224084803900ea05cc0f28b9a814f043405381ab01ae3cf20d5c0a70912007c22f8081021a001c92a806f064a06ac7ae83d51eb506ae053819f891204c622f852481af12240b9803900ea04340848111066a3d1440d81c7092e12447a083391e7d029e1fa8081021a001c053806f1e45007e04080d70262116c51d801e814f3cdc7958f2f03da26ca019c03301521fcc43788df1002411c81f8a6b2091007e1fa810d021206ac00f8083052605cc00385a308ae044492a80e711ee00cc0cf85490a7a1df424280a703aa02a42498e1f03db3cd479b86771e4507563f9886f03aa200486d419f8212044447b8083052605cc00385a3021a039c8db81ed0912067a0f6c03303da02a479c8f13061e3c9a0f6c7f310de20048258f6b061e4072098c111021208a401c807500e600a4098848d02e6039206bc03902e6020400385b9045201cc03a8109022209f406b8029026204bc63b955082e722949e48a3108ae117c36f84bb095e1034086800724aa55443cf86ef23f244b480081732b4635120b9c8a527921b7c25d840d021a117c2578a3108ae55443cf86ef23f244b401c824d080e122483480072002132401985370a9601d407382b302e607b419780832b460b8c41f87f110da02a41de8f5083db4954ad183dc83d71224186920302a105ee876817b21de126c7d241d3963a0f1c06a41c3a0260c0c83541bb8caa165a0dbc5f10e361c8400d822913c627b203bca0516ad006e21a800900ee008400d407780ee1c948ee91e6832719543db868082cb0ea412a40ef93124fda074c6f9106d034e346868924aa00843df800908a60a940b2899f106e08f2028d64d00a2324a058c06d01a501468fb964d183e02c45bf81ed1c3a054409e8e1f1ece014427a805108961eec60f8ed7117622f4403914301d206ec67f8161030a064c07880ee8327014c49780451a0a053e1c48a1c81d307ac0f7818501d22412028cf670896307c0288d95143a4cac0e9822f09fa3b5c45d88b9100e47040c280ef06d201bc0788f17036e)) (q (ReplayFast.packedGroup 6 0x4a039c15b02ba1f6a00bc0170f32005c92a806f114a4f248fb801d1a8a2f7c6a48d471a8601cc62e837f1a6603040974073802e01bc5ef91f71a864f246a388a51092352200ed1f7043211ac0144017810201cc00e804500fe1f2c0dc928f23ee4a041be80990156005c12a88d92c6e255441b40ab97aa110c933894c81334acc3b8844317a90206039801d008a47dc96a807f0f9606e49479511250207ec93682a7055246642218bd5002e236411386a680e701cc00e804501022ca416c8ccd013233ec8fb8a4b19ee011416c8ccd25aa339c055854d19fa04bc5e540ab99ee339c626819506d6573c5ea854919e1026696a8b0523ee4a04220408180e60b8400e80450e224b545b791f7250253745c18b891626020413895e11af50206a6e8b1325022e248fb8b8325aa2dbc93593e92a3901ce0378d45003a33e438892d51bd601cc93592811c7e47dca6e8e3727d256ba039c06f1a8a007467c871125aa37ac00b8e3d00e638fc2a6967719360f2c71b8c272b4e0e0a039c06f1a8a007467c871125aa37ac1b6806f1a8a007467c871125aa37ac39d8271002e38f45c2809910ba215c45f8073120603d40408c9b2a3a181408e8e3681334b449538c9b0a7e38c2039cb8500de351400e8cf90e224b546f580171c7a22fc40b80730102326c1059362810338ac71b9571184d01ce0378d45003a33e438892d51bd62e1407c936319360e1c01c80c70755011e61a8515204d007600e8073251e0da4b268d3f073a1f2c004806f01020b545ef8d4318ba29dc6a484430c4a24bc54a80470a6e0a7a040c01d00e600543e583370c8e00246fa8314802b46dc0fc8d3f073a4a3c3e58009004227f4b0f86f911c60684a7186b3002a02041be8a2d22da37d451e84550db20972040c23315b61a4a039c01d0f96002401094570e82544494781f900e60d6c0e686390c8208d461d8b7280e700748fb928f0f962bec221806f00e60df44ac4073a3ee01bc0868958803b0264039801d00de02ac05d808123ca0df41c0837f1a8e348c62e8d491276287c69385311a8102ee8fb80ab013201cc00e806f1706371c6a18e391bd2046408840ab813201cc00e8d3f2c9a2e0c6e380811932057c19d80eb1bd1026600e932b0155020603780bb25aa350a039c01d00de56d45ef8c2526564b5469f8108803b007404c808126564b540398c29150a4a0461540738132020496a932b003a01cc2b193e901ce044c6e58dc916c2141c1a29571117622e440391c1025e37342a689f5190104beab888b911c222ec47c83450a0e0db4363895d0cee2512089c0730ac64fa400e809901024cac96a80e702be0cec8878b8701d632742a68a9f05d62eb2075c13d06d603aa073cded221e370204cc01d00e6158c9f4806f14462f7c6a3932b13b1007650e964d01ce4a041be801d184e2bdc6088bb729a630aa00ec0e701024cac50e837d25025934039856327d2118c00e8c81193632446448c9f0676194c3dd82e70e764d4c86389f9192900760738081265628741be928100e6158c9f48463003a02646e6401d827a46dc0fd964d02be0cec6098f6700a200fc00e814481cf46dc0fd81f92c9a01cc2b193e900de08cc5118d4517be317499582cd0f76348c8b983e30e3101ce03780e70466288c6a28bdf269a06b4625926b1a46044c6418d4300e61eecb2687c718ba1c64279868f0969044e03780e717be288c6258d2302be2cf41078d451a7e351c3db86eb1cb63492073c08118964c8c07381131a7e2c149408b83184a10dc6e38de9193223cc0af833b01d5044e07380812646312c08c8113021104662a68e2b0acd044e8fb8b831b8e37a471c811190b63262084cc25185259dc54440e781024c8c625856301ce2bdc3a98c11042604345829281176e0a4461540e7810249ac138934d045a4c8c62580e702122d845b7815f067627741738b8706462c14940884f16262e2442c92d0821302046259323269a08b4073856308960424086d28129ba14ea084c08118964c8c9a6822d01ce49ac0d6866d01c62c1494091d91176201c42881091b9a3204a698dc082131f1c0af833b139e399419493cb00a20b9c25a850f1bc9039e5c28dc91bd6057c19d82e70646214c40580e71c7a593494084291935039e55a95f281030204940824a81030204055d1f7017502063da95b50422158c3ab94dd015604f442480e7143a0df40408b9f2a3a4cec42282e50cf2587c6e440e7ac961a9a05dce371eaa2e0a055cb1319360b6463840819bd62dbc16c8d848053030c00f811b003e00a48208413003e417c003801f20ba007c014904107f602ec606800701ce0a4c2d08f3120a602ac504402980520f7c0148293000e030c04087790d0645ca040c01f076616947fe80e71e6241748268cc10b7a3f9c4de808120d900a6061802880ef1b149cf40298236007e3cc801f02120434014837d29ba229422f844304de2f52014c109003e01dc136822d2aa21e7c4528219081e4b4ca9685612792101c22f9173141604440898029068a409caf385ea8227117c9e495510f3e007c20792d3043254b42b0810900ee09b48b98a0b045a22941b4844300de044c63583b7008e58a4813411380de103c084801f00ee09b41168111114a4f2422f844324aa0f541db91711a8625146a34111823255443d788a50432) (q (ReplayFast.packedGroup 6 0x3b342798af9001e00940a6408f80ea03e4612802919ee2e0c0368c99041601943fc88071a8603e45c18c2500da326421b818306ea07a41214075805201d464e80f91626084c00b869f01422eda03ac017013601d404780c31852036445e914308aa3074982809f0e6a30ac1a686c715f24f5c29b8c2281b330a43dc928c818701d4047802901f201fc1068017018633ec036813d1d9a003c0a6812b01b21fe4403847709e6302206cc017013646cc06f40c3811e08340148017006e55c428388bb117a201c8a180a100da232c1d781ef01fe027c21540a1aae222f48a18360811f03e494086a680eb00a407c8075011e2bdc5c395710a0e22ec45c8807238206243538375127e264c49185391701023e0148075002e029404784f323f22be45b6932906ea028407e87f72382530c4858c22814303e403681e12435023e0148075014a005c04d808f014230a49fe88bd22864c1422a8c1c814300a400b806d19f655c43dc88bd2286014c0f795b7131d023e0528017036233ec0ab8c2880eb005c07c8b3d11122f7c6a393db0f724e840f892f480cb005c8d9809b08aa3842025c2f901c900a600a8064801747dc0148e370016309c02581be805338dc03a8c9b184e00a471f82f31bd606540058e1f06820cec5538a1706d633e46e48789101e4a0499588571a8a4b246cd4029984e002c70f8075193604fc10881351172470454e8deb1936309c014800b1c3e0de41c58f8106fa4f243b78b8480eb309c025c0290016387c2a68e3f0f8e2c1489b8d4504e637aa014ce3d184e0d140058c272bfa023c813400b8a6e38c400581970a96326a005c54100161524014804b000e007c08d879906d2077403a404ba7920ee2014c029001714dc718854b1936065c02585411c6e2e1410985491c7e1ed42448a83150e026c9f4800b1a8a1dbc1bd8fd51bf206644d0880f102a205c317862909e622b48a191bf265a0f6c23286a3087a366c06683cd01f6056409084d3018605dc2368e2911361f6474994b709da059c2bf83c31c7a1b9c11886590e0e171a005c5410a9238fc5c2804b0a96326c04d93e90a6e38c40cb8e3704261ed424482930142366c0058393019a03648df932d01da066416f89a124fa169c351812109a6461c44c846c81db326c2a483791c7d036610988b310320de40de40a1a5aa10f49358deb07b609c41b9819a8017152471f8b850096152c64d809b01da150471b85371c62065c1098d9b0726002c3bb880f184e14dc0278e308017150471b854b1936152471f8b850426012c04d84470526028405180ed1b36002c53484f302b2309c0b095a702f205d471494b709623d9a005c3930a6e38c42a58c9b032e150471b85491c7e1ed45418a87002e22dc45c91c7115a1ddc47091bf265a048400580c382ba309a005c3a7001658f444088ef069e195c15e404b8a8238dc5c282130a6e38c42a48e3f0e721ed45418a87002e110c23192d90a96107445b88b9117a230c64d91c7115a47048a181971faa14aca8e932d1a8a37ac47792d51b360e4c06682bb0ebe03fc08082bd0096048405080a30cae317a048c0371c12100a03ace371936268471f4029803e453c003c0070186001c0868028800f47dc01c80f9000e0704161400781f20b4c06c801f000e08640868091264e2a340f1400780ea03e416980d9000e007c10c810d0f3255443d0890f26121de4993849907a5043610c91f7022d03e600f809a80cf005c8504059806e296200ad25500fe002459580f9004200dc03380c71bea4f6422180590f86517422a892927c6166452c89b7073a13cca94865d0aa2145c18a810d22fa1d9400a87ed0265016692a807f0012099c02c803727b237d406380f90042157ca8887410f9621340fc9169062a2b345059001126623ec51e410d862a2b9c8be40f988ba03e2084d3d90e5d03e692a83eb018d03d601b919881d7104401b869881cf4d3400940df88aa3852063c0370d2d02062248c1c806f00ac32391f701be02ec2218037080258c406386432a2207e4ae482ed010255fc41340df818e02ec2219450818f18fc00486850d160bf401c84130f4a002434286370c7e4954010812d15b20b3c212961f054502ee206809a81572e3c58e80d50252068a04dc0171ff900de01b8009013500de01c80370826087a04dc475006f00dc01c866108aa27da01bc0650cc2026c01b85ad0d160bf41358613059e010c41880aa8137026c6be80ab882604b204dc037049e037c9a684e1079e20c4199845525664d24177831e806f191c92a8c8b018e0f4404d8455006d026e99380ba806f031c1e882530c8e312c04d80ab24aa008401b917522fa157435e80e70b3a185473b820125b60bea073c25328a2538c92a85b326824dac18640c7817645cca0d80e308aa100473b40ab84a6031c959847b018e02ec99380ab0802301a063c6fd2c2e02ee12982668157094c2ec91730cc213944e0845528ba02ac3e4831f08e61ac455240ab964245ca04cc44304de0fe452540818886020428980ab013202ec92a8549128d02ee2a48a5e8157020428980ab0a962b1a055c0810a2649542a586ec8133020425d8513015619c404c40ab8a2613cc05580bb0d2e026205dc62505da2f049f48e37041221fc1b4816281570bb429b8e3081334f249f44081802e1b546ec85412792) (ReplayFast.packedGroup 6 0x2266a28d3b089203ea038ca7f0b9e1f2c37c881f2c3e17cc23e86bb056e0312035d17d2c3e1472034c5f10dea1cba029c655019a0e4c10995ef012214345af8eb100a622dc461806900d6471c8f186a90c1a0214039808900e204ea039c7950eee4df4039882880e303340ca8191069500b63068085005a01c43e987e30fce20b441080ad05d204120deceaf2bde1e5c38b41ab8a9a4a0462e41a98f0606863de8398833f048c1f2419b81ea468a017c5b1005d022e01b808a80f3144403c4183806e22d20b4c03722d1059601b869482af00dc4d14149806e26da09bc0371be503162e780c482631434112412989f20392090c48b06cd04562d781a881c31c840cd40dd839609ba06cc1ab03821b1c803405388961f7402940bb8386409a04cd1f70055024622590371dad016e79190031fee2ab47fc402b87b2036401b805b10ee00aa02dc0d9006e016c037818b0175016e04880e100b6030c06e80d9006e0f6404c85b32ce62c8c1d8948d081a10647fe818b053a30e43b1817f038d038606c83d901ba00dc04c85b32ce62c8c1d88634813304dc06e872d022a00dc200809881bb024407080d9006e0f646ff8d8d01c600ac06e8121002e045413740e18056005c04880e104ce45cc06c83d9081a04a42d98115268104a601b864f2ce60b42090c03715ad037606c8045006e02446be89cb0251029e0538cfc8123106401b809100de004c06c83d9081a3ff416281bd0c9e16cc11181ff0ec61c240df9607159d024606c803703163514312801701f6350c0098213012230f432a8d1881b300ac06e80d92502479a06cc03701b2005c01c864b024204a60b98136824300dc0b2862a81b300ac01b80170026037406c801b04de04840ce812795ca3fca090c7230c961acc0ab8133047e05d44a840dd806e005c0098b1d001e03545c781290552053406e89a7024e073c61b8121040904560ce8b1c81c3005c09b803701c1034e3368bf6812319b4071809080f736e463c83790141003600684be80ab05240e29084807b00dc4db83270565002603d826304424d3400485b127de034c01e8251022a04c402a85f10306164c37986d305e205a41fe83f3159210fc0d08a150316035a0b4c221080e05a20c1c1170266085208ac18300aa04540cf41cd872603343af4095985633f40368100811702543938009133e130409685cf097a1a643319429048d001e003808a8123001c04841cb800e10ea0e3c0070ea50706003894681cf001c0734099800e02620dfc00711e1007600e828e837b007423840bf803a02fa0dac01d036905a6003816880a3001c028403b803a00ea0d8c007045506b600e83fe81b7001c06d419d800e0672009c007002506ae003938a8353007425641a7803a0b020d1c007068d068600e82c8833f001c10d419b803a107a0ccc0072971031600e80c4831f001c491418b800e320a0c4c0070d81060e00394f082f3001c3b94175800e2caa06ec01d01b905ce0038a4a82df001c1884167800e25320b1c00724350586003897e82bb00744a1415b800e25e20acc01d0849055e00e8a4c82ab001c9ed4145803a290209fc01d0aa104d600e8a3e826700745134131800e45ea097c00727d1048600e89de823b001c231411b800e2c0a08cc00715e9045e00e859c8227001c5864111800e2cda086c007160d04260038b7e8203001c5c440ff800e2ca207ec00715ed03ee0038b3c81f3001c5a940c1800e2e1a05ec00716b5027e0038afc8107001c5794033800e2baa010c00716b1007e0038afe803b0084003c799013e00748fb80f9000e007c10c88a52aa2046c6ad80c104de00cc04189990f3e02f4142838c813f257c04f40ed83a62e3a04fc01f000e046c3b88bcb23ee1dc467b877124aa33e40768c4d013e00740038b9d09e61eec07e80fb277a33c429b8cf481fb1dc400e8cbf01da31341b4837b23ba33f207dc7bb21e23e02076c01f13e503a600d8a6481bf00dc08440d98036099a069c00708fd030e003936a810f021ca0981b30c162194434887111b60f9c8ac8521292902d6014800a814b03a43f740a1802e3be2047c7c3006e51748fa92410169008e01187bf0f060e62011c037011e0d5c3df8a7723ee00dc52c8787018e005420385492946147c0118b9b183d023e9388389001200e45ce80452bbe2c72045cb9b089d01fe2218025813611743e59219011e009401480a1014e29d4050808f005203e464584f3002e026c03f8c9916261a7c3da92c308aa324203fc029011e0284053802501f201fc1a08af680ff00a404780a1014e03e403f8017013602940458c2500da2502053c0f91652313467b808b197d02860128029013600dc0508cfd11b21be406982ad0abe255436b40a1804a026c0508c2b005200dc46c80d302a902861a08024811f009401481b9251e4a041be8bd5011e02841a08c2a81430d040538c24811f0d0460840659c821274615402599a20094014801701f201fc032808f25024a3cb0f8ef7007e0df434f8f67027a11a4615408f802e026c07c80a1167a023c62e40a1881e00dc4b5408f8136103c014801701f2023c61093da811f00a407c807f00eb005c77b4065805201fc00b8cf7170648fc61240258052005c07c807519ee2e0c64c8e39041601fc612806d00ca1fe440392991c4e1c0c0478437070a)))) (q (q (ReplayFast.packedGroup 6 0x412073c4430f7203f4106827f25022f745ec896d0702067a071c20d01063014031897704fe0e045ed819f019b4b545f840cb8d9214040a384890e0a06cc0a88f7b0dbe08342b189070dce1e0c1e08f690cda0dd494080f48163158c00c4095867a1ffa048c2d90caa20ec47586a902561a02042c73b032a0e3c042831d063607d45d840858e760e3c2ac808510be0c649e8408584160fc2037c6750ce61d62017c67b005d012604c806f200a0124000862d001501262a6854905fe15343248c38805b008c12c4001800247dc71d4001810a30ac080800b08962a5c5498017005a367c000818100a5000604a8101005a367c066800b0caa01240428c2b0896084c2b18017025a024437b81e902be05dc6e680012bdd02560168d9f009202146158101001605f409e850d193e2c146a4409180921f1c615800b0f7604042258563025a263c7b386f709e6536c39591b7096e319a016c049010a025461581010016112c2b1932b236e593455081f9193e0c5c016813d1c6a256c09640859856002c3dd81010896084c00b808509e657bc04888bb03de033440392c71b3e2a84058932b19f90216615800b0f7604042258213002e0214af78091117607bc40392c7030a032c0a18e22819704040668d9f019601243e380a30df22a82051c72b0e5e1b4c36c83e91575021602487c718560d4ca6d86f700ca2a84046872f055605c45628a1d05ba0452039c03900e9019600b8ff28093158c0398065009101ce7208dcd067a3734720800b0202112c2b1801700e6367c073822d2be630aa039ce410ac601cc032c4f300c901ce00586550dd60e443dd81010896084c54b8a93002e4ff40de850d16be22ec45b85df0bc223e42aa87130c121a848c540498202002c2258e4127fa22dc8e38213002e01240de85dd0bc633f49958d9f019a58d415f40499c820d0c080800b089639049fe88bd11ce22dc8e3801719fa012406682bf0256064a024d32b1b3d00b60058101005a0dd4944402d8202002c22587bb251a22dc42b81b30ac62a5c54980171a9200b46cf80130cda038c93592af04e237bc53892a6805b112c3dd928d117a239c8a188b710ae471c461819704260e4c32a80cd039a0afc8f1829904ee46c49b89471009216fc04280a30b4201cc016412d9c5a38ec1a4800a82571774b1a412580362c72044c6530375000e0018088823b000c204400b8006002a073c00301cd046e00181be80a3000c0284109800633e2082c0031a8903d600181a281e7000c72240f180060fba076c00303e503ae001825681d3000c0c540df80062f0206dc003075103660018172818f000c2ca40c580062b4a057c00306dd02b6001815a814f000c43a40a58006306a03fc003025d01e600185fe80e3000c08d406b80062ffa033c0031865018e0018c0a80bf000c5df405d800636ea010c003004101660018db48097000c63d403d8006310a01bc75b00cd001e0038413005f19d48024029883a004a012c40f1ff9008e00186028033000c08e40158006071a009c0030025003600680150032577c1584015802a076406d4019802a066400b801b171d00560068017200a3ff4260801b08463c8c76d90071fee03cc474886510de106c3e887f3097a23040848fdd09223ffc095805f090229847fc84cf083a49da006c7290055001e2038ffc8007000c003807e8007001c014803900060cfc03a80290ce21dc47f9818901e20312003c029002a4a3c00193370b9e074400382491e12050400c81c50095001e00180150b9e0744006801500460904014800300c24cdc01c91f7000e00dc159827b004a52240358124804b000c00a85cf03a20102011c029000600542e781d1251e005c94d883702da00f200ac023018e005411e4023802a04b42038015025a000c057865f030500360128029008a000c8fb87cb004605a406c4003805200540068b9d000600bc09680558982023a017c015000600340178029173a006c50e8017106e029494d832b007b01740e28b1c805f00a45ce871f143a008c3e1866302b2575a006c003143a00a400b87c32a220df40fc81fb001a00bc33180ad00e20154457878c805f54440fd8a1d06fa001c0148037106e4a6c9a88070801b1f0c0b48a1d06fa06e400a802323ee00a412a816717a9000e00a800300461f0c8fb802915520034a88928f02ca052406f805903f20df432e813f0a2e209c4aa85b703cd003666887c300524b0401191f7001a059c053400d802a18aa001c0150f86000c9608427007a04b401b80df001a018a001c03d025a000c3308079005d00f63e1816922e5000e003812d000600f407440038f8600a4001816900f103167938007805200e400340b7a00a3fd43ad900680ff01fc063408b8d920c1480c4007800e103c2cc808b011f006c020c0171639001e003840f0f861fec003840f008204b43e185f30bda3b3c27f815c80831f0c01480f5011e17cc41b80a50df21cac35980ea800f005c003812d0082173c0e880ec8083031c2218007025a00a400b802512720cfc4188a730a5a58da003c0070052102c1df809b018e04dc15082f700821f2458a8166800f02dc2078017018a00a40968157026e26143e4819b0a8e001c0148d7d0a66318c28d40c599a2147c003c12d018e173c014812522a2074400340b79d9e105a056c01b016d) (q (ReplayFast.packedGroup 6 0xd1401582b1050253749388397073231e400d8db903ee1e7484680b906c6015c2478892801b00ec6db4009801201246cf92811a31002602491f700120034a6e8d1a801b085c8db8014801331c46c291f7001a3664004951c801b008402c8049020a5374025800d2a3900ee0138d9c801b0034666844b0169009e00a80271806141c01d8015004e537463f8043827a0d14002403b804e00540248d20804f4a040138507068a153401d813d000900ee0248c5c804f4a040214015802a009c0248110804f005405e80fd29ba21240894015804e537400a80491a3d0056013803b08961b1c00a9571117222f447088e7035e537468c4015802a152c6ca404380922f6201dc00d016a3332013cc71004e4764a8994d31172470401d8d1f1b1e0df4600804f017236cc01f84328077112c42486c727ae02c45fd85371b29009e013805c801b0934006402d8092346a00dcdb906f231e2006c00d17ea333403680f8801b0044666801b001a0e241be838700e60d0403580fd18062ecca698bf2804f2124035400d8022006c00b803901423bdc006830b1d99003600b8039143a158c0068efd04ea1d342588cb48037006c00b8387004e00e42a0869d1241009e666803906ca2ff200dd1e500362c1401c814f00f5006e8f28059002e33340168db68023012468c4009889603e2002d027007a3d9a001c00300aa2b02001c003009203a4203809a8007015400185b100120014079826500bd001602a80030b62002408e826515824a0439091b7143a005c03c801303f60df407b4003a58a023c962804100064c9c8b985b101b6018416b804322ea1acc259813316ca06b43784003880e000c00d83b3007616c403080db00064b1400d80e5061a001420a804908260acc8fb80e8800b006c2e7835504b6009c052888a8007004400185b100c2173c4e2961f098a167a001c0110092001403380630006035a033c7a700c216c406981152955018e2d880db016601842e792c501da3b3c3698161003a16d435c40058b62036c00880b300c2173c96280090de20c9c0708005034e305403182b31d9e05844e9406380c206a496280090b62173c024810500060c1c07e8bdb17c22fbc5ee91b72c9a271432980cf0f66081c62e836901090046024801100c64e44001809a80c700249628061002228342f285cf0092283c001830717bd00460308a0d00c2179496280e50b9e018c62b801080c70ecc01d401180c201fc20980ad01a21f14767801102d500162e7902700ea3d9c002817d1da6005c00580fd191e02047fe405f818a06d201dc03b143500de000800b006e178c075403792e600dc387404782c633ea01ec017001b00f40069002807b00f42b78ffd013200bc005403590de1fcc01a8086807b00ac006819d0026107401e826f1ffa18ac06c403d833a401420783f5080e3fec76d8ff713e23c8a006c4c10036067401e800d0056004c20783f5200a10748d082451ff63fdc791844d289500f62b7819d001900ee054952080670e040d040278076187c09a89b8803f28740114019809232fa00ac6c909121c142b180cb002a006400f8483008e0c042a686df2031007e28087b9004e007c1098568803f005404f802700321c142b184890a32032c28087b90d9200cc9d588fd114e13dc29f801e80671c1401e402780321c142b18489002a1464065802b0a021b2445d88b711f2017c013809f0dd2153436f810d0066446c75f806e80bf006438285630912005428c80cb0a021b2403393c7007b153436f89ac804f006438285630912005428c80cb02721404225854d0dbe009c0c340338912146409c91df0dbe043c013c4070789006600a80cb016214043dc86c9091200cc0b7805f1772112c76b8791117e0d0c0648103265602445d94015816214042b186c909121c1400c80150066017c76b88bb11f2025498b8bb4802b153400a4019802a153400a80b10a021b24019805f1dae22ec47c8095176a46442b1802b138614f414d40158162140436480cd004e00f445c88bd11c2239c00c916d002a2f0c02f896312ce112c0d78c5d06fa4b540988bb2802b1c1436485630a02032c24486df019a009c01e88bb11f2025400a806280331b242808027007a22ec47c809522fa018a00ac1710e0604e4244851f002a13bc8888019086201f429f8b650611009e066846509121c1436f80cb027202c428085630d9204340198083117622e444f88f911c2127c04a83b300c605c410b8071034a081403b851f002a009c218817a80ef158c06f8a4902320dfc0ef840f0e6101c6038848916ca007c0458076810714043dc85630105033638285010f72158c36480e300c60cf43ff88fd117e020e00a8564807b14041098ed70e3a00f2031c0b10a02020c5da806312ee25ec607844b149245e46028bdb06fe0332071c489262d033609880cc81971b24244870501961b7c7bd815103b607aa065c7050d92140405880cb0f72159445d889f094223e404a85630a9a11942448bb5262e2ee4233853d1775032e2b18014816314042b187050162005424481470366054428f8fba816302c43dc81470a02122438286c9036605447bd86df041a128c1d183211172470445e9143117623e404a96810886038c06580f50bc6039c080932b17922f141c08a208203312c96a8bc881eb110c038827f2502) (ReplayFast.packedGroup 5 0x1534324800e8003005c00180070026000404c846f016d004e001900301320ad4005802f0049000e00b8013001e00f412680070006132c00a86df1fe61224027400380263fe4007803d2002007c1268007200e026480280190006029c7fb8edb009a3fca00cc099200a169c7fc8007200616f4383800b00022a2c3138018803f007c0188017005100c600380148053004c7fc824d003e3f340058089000217740039007171a1b1c06094712671007e00781b104d1004e00f80170025007e0078007002a06c41374019800e1b1c3618a8f1045004e803800f0026001c5854013807a400404c9005000e004c00f841d1ffa101c216840f1fee125c1d0400f800e003c02085af002e3fcc5728093126a3fd2007c017163a3fcc1378ae5013205e40ba8ae6800f006400380c7001e16bc06281170b56004200cc0070095003e00380170132401414987050032000c7fb9007008200f48008497007200c401a80b703b6169c1da8865112a3b6c007810b031e52640a6848f01de2bb200cc0170132002c801802f1ffa101c00380111396005c04c9003008200e476d9005200e169c01e9001001e3fdc24b83b5021621947ff83770fa230c47fc4007802e00640d48007005200f400780031fee40042648a7d0d62054c7ff829502423fe201ac9150afa1b3a00cc017171e0354014800f013206c44d3803f04ca1be4a7181cf06560062014c017000e17dc014804103522d740934029802e001c0e490010132000c7fb90050b523d8ca45886b1156219443885f10e0a122458e871b0e4206dc09f8ff30c323f740bf8ffb0a162ef42b18028800f037400b800b200602640178ffd200a001c126870504ce09bc01a817900b500d602a9173274a10740bc80171ff63fdc1498f23074236c42448034800f002c00b9003000e005c801803d1ec609343828ff7075a041c98d948b2a9e15ec2de88651f9a3fe444a93270842133c08f8ffe80af06a455f40558f8a155a027d00320023fdc3868ff880971dc400840098146002200ec01d001100ee56a8008806f4cac004402d859a0022013c287001100861658008803f0004363811a80370d541574019813a025c0eb4015815e11ba008d1f7009232fc00c801501b201240848cf701fe000462689e113ca543ca8e801119cd006607f8017009232fc1c38019160a007c00a8cfb16da00dc67b40199c56006200ac049002a49c41c48b96802b012400a8389197d00562a6854902a2040c7b4836b1899004696a837d02460022006c44b1dae22fc0484009801a002495d8010801b0024006837d0021003650e8015004e003200ac02d00122ff41be8a1d001a))) (q (ReplayFast.packedGroup 4 0x46dc0fd87c700d24004030801d005a00840558027027d001602480112c9a46dc0fd80590f8e005409e803b006e00e400c81510676002402e80048077002c024801500220b64001c0492c9a016409e90011fe63d8c0c0848f000500e6024801500320cec7b3813d00b25934901837f00c500460248011006e00e40268064807300f43ab964d143a46dc03681fb007200fc010805b06ba0ec201cc049007a2c747b184bb00a90046279800b00920b6400840298092002c03587c70e5a023402f82950096416c80080f105b200ea00bc017006a010c0d54025806a015c00c401180ce017c00780250052014c008401b8092011401c80411db50006000801a80df000411c406d80020e32035c00108f5019e000810480c70004622404580020112030c0010649017e00080e880bb0004347405b800204a202cc00118b901560009658809f00040a5404d8002063201dc0010075012e0008526808f000444440418002055201fc001046500d60008d6a80630004698402f800234a2014c001140d00960008a02804700045ee401f80022fba00cc0011a55005e0008d68802b00045f44013800203ea008c00117bd003e0008d42800f00f4092400381863b6a000c017000e000401190030016000c76d800f0bc6011a007c0010021000e01c80018002) (q (ReplayFast.packedGroup 3 0xc007c01f035200cc0144003800600260058049000e112c3dd964d00b20014279800d1dae00dc45c91c10012007c2a4803300a2267401140098f8e0e641b4800b009213cc3dd8719132600c429e802e800f0124005964d000a005401a81a90a9201bc19d8019004a283401b82d9000d00160248011000a002401b804d008e409a004c00b0092001400487b3008e0032004c049001d0016005804900221ecc3ab802b2c9a1f1c50e91b700b201b40fd81a7000a112ca8788bf0122002401f80210c66009c3798145017e1cb436c80612b450026024800b000a112c3d9964d00b2543c45f80910eae287403680110092) (ReplayFast.packedGroup 2 0x47dc024801300360124000804700160124000800500061eec225800d006e013c026854d0a9201ba001c049002e0052000c00b009200143e391b7073207ec003844b001201a4001803f05b2008401b8001096a003c024964d00b2017400580490f761c6401881a90175000e0248009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35325 : (runProg 6 (evenMask 217) (s35325,get4 s35325 0) p35325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h76 h82 h88 h90 h92 h96 h100 h102 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3430,(R (R (R Z7210 u18 18) u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4268,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z4964 u76 76),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z2697 u100 100),Z5700,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3670,(R Z7410 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1057,(R (R Z4576 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2131,(R (R Z5117 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2884,Z6159,Z2884,Z2884⟩⟩,⟨⟨Z378,Z3868,Z7775,Z378⟩,⟨(R u26 Z1291 26),(R Z4747 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2254,Z5294,Z2254,Z2254⟩,⟨(R u127 Z3062 127),(R Z6804 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z585,(R Z4076 u76 76),Z585,Z585⟩,⟨(R u96 Z1530 96),(R (R Z4863 u36 36) u100 100),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2525 113),Z5441,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3221,Z7077,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R (R (R Z7230 u18 18) u82 82) u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4312,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1980,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1980,Z1980⟩,⟨(R u113 Z2745 113),(R (R Z5772 u36 36) u100 100),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z3716,(R Z7519 u88 88),Z249⟩,⟨Z1091,Z4634,Z1091,Z1091⟩,⟨(R Z2159 u46 46),Z5167,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u49 Z2917 49),Z6543,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3907,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1361,Z4768,Z1361,Z1361⟩,⟨Z2295,Z5326,Z2295,Z2295⟩,⟨Z3108,(R (R Z6902 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),Z4124,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,Z4897,Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z5484,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),Z7127,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R (R Z7250 u18 18) u82 82),(R u65 Z68 65)⟩,⟨Z960,Z4448,Z960,Z960⟩,⟨Z2029,(R Z5054 u76 76),Z2029,Z2029⟩,⟨Z2792,(R (R Z5788 u36 36) u100 100),Z2792,Z2792⟩⟩,⟨⟨(R u102 Z288 102),Z3763,(R Z7560 u88 88),(R u102 Z288 102)⟩,⟨Z1167,Z4684,Z1167,Z1167⟩,⟨Z2177,Z5200,Z2177,Z2177⟩,⟨Z2965,(R (R Z6714 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u26 Z473 26),Z4002,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1408 26),Z4792,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u110 (R u102 Z2385 102) 110),(R (R Z5377 u36 36) u100 100),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u63 Z3140 63),(R Z6954 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z697 u46 46),Z4170,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1762 u100 100),(R Z4919 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2608 49),(R (R Z5588 u36 36) u100 100),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7157,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R Z7277 u18 18) u82 82),(R u65 Z128 65)⟩,⟨Z990,Z4494,Z990,Z990⟩,⟨(R u102 Z2072 102),Z5081,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2840 127),Z5858,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R Z7687 u92 92),(R u79 Z344 79)⟩,⟨Z1201,Z4724,Z1201,Z1201⟩,⟨Z2224,Z5244,Z2224,Z2224⟩,⟨(R Z3015 u90 90),(R (R Z6753 u18 18) u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4048,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1495 u95 95),(R (R Z4828 u36 36) u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5408,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3200 u46 46),(R (R Z7038 u18 18) u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4213 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1892 u38 38),(R Z4944 u76 76),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2658,(R (R Z5664 u36 36) u100 100),Z2658,Z2658⟩,⟨Z3328,(R (R Z7191 u18 18) u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,(R (R (R Z7215 u18 18) u82 82) u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R (R Z4276 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1962 102),(R Z4987 u76 76),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u49 Z2705 49),Z5706,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,(R Z7433 u92 92),(R u1 Z211 1)⟩,⟨Z1070,(R (R Z4580 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2136,(R (R Z5128 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2891,(R (R Z6195 u18 18) u82 82),Z2891,Z2891⟩⟩,⟨⟨Z386,Z3876,Z7818,Z386⟩,⟨(R u26 Z1298 26),Z4751,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2263 u36 36),Z5300,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3086,(R Z6826 u92 92),Z3086,Z3086⟩⟩,⟨⟨Z589,(R Z4096 u76 76),Z589,Z589⟩,⟨(R u96 Z1541 96),(R (R Z4867 u36 36) u100 100),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2529 113),Z5449,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),(R Z7089 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R (R (R Z7235 u18 18) u82 82) u92 92),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4340,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,(R (R (R Z5019 u36 36) u76 76) u100 100),Z2001,Z2001⟩,⟨Z2762,(R (R Z5776 u36 36) u100 100),Z2762,Z2762⟩⟩,⟨⟨(R Z270 u38 38),Z3726,(R Z7530 u88 88),(R Z270 u38 38)⟩,⟨Z1111,Z4644,Z1111,Z1111⟩,⟨Z2165,Z5177,Z2165,Z2165⟩,⟨(R u49 Z2927 49),Z6595,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3959,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z4774 u36 36) u100 100),Z1366,Z1366⟩,⟨(R Z2318 u46 46),Z5347,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3119 u92 92),(R (R Z6906 u18 18) u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z657 79),Z4132,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4901,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z5492,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),Z7132,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R (R Z7255 u18 18) u82 82),(R u1 Z90 1)⟩,⟨Z967,Z4458,Z967,Z967⟩,⟨Z2040,Z5060,Z2040,Z2040⟩,⟨(R u102 Z2796 102),Z5828,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z294,Z3769,Z7583,Z294⟩,⟨(R (R Z1177 u88 88) u95 95),Z4696,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u110 Z2181 110),Z5206,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u26 Z2981 26),Z6726,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z492,Z4020,Z492,Z492⟩,⟨Z1447,Z4796,Z1447,Z1447⟩,⟨(R u110 (R u102 Z2391 102) 110),(R (R Z5381 u36 36) u100 100),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u127 Z3154 127),(R Z6975 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,Z4178,Z705,Z705⟩,⟨(R Z1787 u36 36),(R Z4925 u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z5614 u36 36) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),Z7166,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z146,Z3635,(R (R Z7285 u18 18) u82 82),Z146⟩,⟨(R (R Z1019 u82 82) u88 88),Z4502,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2099,Z5086,Z2099,Z2099⟩,⟨(R u127 Z2849 127),Z5869,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z354,Z3830,Z7740,Z354⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨Z2236,Z5254,Z2236,Z2236⟩,⟨(R u63 Z3024 63),(R (R Z6757 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4052 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z4835,Z1500,Z1500⟩,⟨(R Z2477 u46 46),Z5413,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u110 Z3209 110),(R (R Z7042 u18 18) u82 82),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z731 15),Z4224,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1899 102),(R Z4948 u76 76),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2672 u36 36),(R (R Z5668 u36 36) u100 100),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3357,(R (R Z7197 u18 18) u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R (R Z7220 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4296,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1966 102),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2727 113),(R (R Z5764 u36 36) u100 100),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3691,(R (R Z7503 u88 88) u92 92),(R u65 Z225 65)⟩,⟨Z1075,(R (R Z4584 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2144,(R (R Z5149 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2902,(R (R Z6211 u18 18) u82 82),Z2902,Z2902⟩⟩,⟨⟨Z397,Z3881,Z7826,Z397⟩,⟨(R u26 Z1307 26),Z4756,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2274,Z5310,Z2274,Z2274⟩,⟨Z3093,Z6873,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z619 15),(R Z4106 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4887,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z5453,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R Z7094 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R (R Z7239 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z935,Z4354,Z935,Z935⟩,⟨Z2010,(R Z5043 u76 76),Z2010,Z2010⟩,⟨(R Z2776 u38 38),(R (R Z5780 u36 36) u100 100),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z275,Z3739,(R Z7544 u88 88),Z275⟩,⟨(R (R Z1124 u82 82) u88 88),Z4656,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u110 Z2169 110),Z5189,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u113 Z2946 113),Z6611,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3978,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1389 u92 92) u95 95),Z4781,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u110 Z2375 110),Z5351,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R Z3123 u92 92),(R (R Z6910 u18 18) u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z669,Z4144,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4905 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z5499,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),Z7144,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R (R Z7264 u18 18) u82 82),(R u1 Z103 1)⟩,⟨Z976,Z4468,Z976,Z976⟩,⟨(R (R Z2053 u36 36) u38 38),Z5070,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2806,Z5842,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3791,(R Z7660 u92 92),(R u15 Z320 15)⟩,⟨Z1185,Z4706,Z1185,Z1185⟩,⟨Z2191,Z5218,Z2191,Z2191⟩,⟨Z2992,Z6741,Z2992,Z2992⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4030,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1470,Z4801,Z1470,Z1470⟩,⟨Z2401,Z5396,Z2401,Z2401⟩,⟨(R u127 Z3165 127),Z6996,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u110 Z710 110),Z4186,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1812 u100 100),(R Z4933 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z5632,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,(R (R (R Z7176 u18 18) u82 82) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3642,(R (R Z7292 u18 18) u82 82),(R Z165 u36 36)⟩,⟨Z1023,Z4512,Z1023,Z1023⟩,⟨Z2110,(R (R Z5092 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2859,(R (R Z5963 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z365,Z3848,Z7754,Z365⟩,⟨Z1277,(R Z4736 u76 76),Z1277,Z1277⟩,⟨Z2241,(R (R Z5270 u36 36) u100 100),Z2241,Z2241⟩,⟨Z3042,(R (R Z6763 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z557 79),(R Z4060 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1509,Z4842,Z1509,Z1509⟩,⟨(R u110 Z2495 110),Z5417,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u110 Z3213 110),(R (R Z7046 u18 18) u82 82),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z736 15),Z4240,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1923,(R Z4953 u76 76),Z1923,Z1923⟩,⟨Z2682,Z5683,Z2682,Z2682⟩,⟨Z3378,(R (R (R Z7202 u18 18) u82 82) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R (R Z7226 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4304,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z4999 u76 76),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u113 Z2738 113),(R (R Z5768 u36 36) u100 100),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3704,(R (R Z7507 u88 88) u92 92),(R u65 Z237 65)⟩,⟨Z1080,(R (R Z4588 u36 36) u100 100),Z1080,Z1080⟩,⟨Z2151,(R (R Z5153 u36 36) u100 100),Z2151,Z2151⟩,⟨(R Z2909 u88 88),(R (R Z6231 u18 18) u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),Z3885,Z7847,(R Z404 u88 88)⟩,⟨Z1344,Z4764,Z1344,Z1344⟩,⟨(R Z2291 u76 76),(R (R Z5317 u36 36) u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3097,Z6891,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z630 15),(R Z4116 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),Z4892,(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2537 113),(R (R Z5469 u36 36) u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3242 63),(R Z7112 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,(R (R Z7245 u18 18) u82 82),(R u65 Z62 65)⟩,⟨Z949,Z4424,Z949,Z949⟩,⟨Z2024,(R Z5048 u76 76),Z2024,Z2024⟩,⟨Z2783,(R (R Z5784 u36 36) u100 100),Z2783,Z2783⟩⟩,⟨⟨Z284,Z3759,(R Z7551 u88 88),Z284⟩,⟨Z1130,Z4672,Z1130,Z1130⟩,⟨(R u110 Z2173 110),Z5193,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u113 Z2955 113),Z6667,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,⟨(R u26 Z1396 26),Z4786,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u110 Z2380 110),Z5361,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u63 Z3127 63),(R (R Z6916 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z693 u46 46),Z4160,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4915 u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2593 u82 82),Z5505,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3270 63),Z7152,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R (R Z7271 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z980,Z4484,Z980,Z980⟩,⟨Z2064,Z5075,Z2064,Z2064⟩,⟨(R u63 Z2824 63),Z5850,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3810,(R Z7671 u92 92),(R u79 Z335 79)⟩,⟨Z1192,Z4716,Z1192,Z1192⟩,⟨Z2214,Z5235,Z2214,Z2214⟩,⟨Z3005,(R (R Z6749 u18 18) u82 82),Z3005,Z3005⟩⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,⟨Z1480,Z4810,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5402,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,Z7026,Z3182,Z3182⟩⟩,⟨⟨(R u110 Z715 110),Z4202,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1817,(R Z4937 u76 76),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z5647,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,(R (R Z7185 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3661,(R Z7336 u92 92),(R (R Z189 u76 76) u100 100)⟩,⟨Z1048,(R (R Z4564 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2121,Z5098,Z2121,Z2121⟩,⟨Z2875,Z6095,Z2875,Z2875⟩⟩,⟨⟨Z373,Z3860,Z7762,Z373⟩,⟨(R Z1285 u90 90),(R Z4743 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2246,(R (R Z5274 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u127 Z3051 127),(R Z6795 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z575,(R Z4070 u76 76),Z575,Z575⟩,⟨(R u26 Z1519 26),Z4847,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2514 49),Z5436,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u110 Z3217 110),(R (R Z7051 u18 18) u82 82),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z743 79),Z4250,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1954 102),(R Z4959 u76 76),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2691,Z5694,Z2691,Z2691⟩,⟨Z3394,(R (R (R Z7206 u18 18) u82 82) u88 88),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R (R (R Z7212 u18 18) u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R Z4273 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z4965 u76 76),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2698 u100 100),Z5702,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z194,Z3680,(R Z7411 u92 92),Z194⟩,⟨Z1058,(R (R Z4577 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2133,Z5123,Z2133,Z2133⟩,⟨Z2885,Z6163,Z2885,Z2885⟩⟩,⟨⟨Z379,Z3873,Z7786,Z379⟩,⟨(R u26 Z1292 26),(R Z4748 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2255,Z5296,Z2255,Z2255⟩,⟨(R u127 Z3063 127),(R Z6818 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z586,(R (R (R Z4082 u36 36) u76 76) u100 100),Z586,Z586⟩,⟨Z1534,(R (R Z4864 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2526 113),Z5442,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u110 Z3222 110),(R Z7082 u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R (R (R Z7231 u18 18) u82 82) u92 92),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4320,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1983,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1983,Z1983⟩,⟨Z2750,(R (R Z5773 u36 36) u100 100),Z2750,Z2750⟩⟩,⟨⟨Z258,Z3718,(R Z7521 u88 88),Z258⟩,⟨Z1092,Z4636,Z1092,Z1092⟩,⟨(R Z2162 u46 46),Z5171,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u49 Z2920 49),Z6563,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3910,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1362,Z4769,Z1362,Z1362⟩,⟨Z2312,(R (R Z5342 u36 36) u100 100),Z2312,Z2312⟩,⟨Z3109,(R (R (R Z6903 u18 18) u82 82) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z647 79),Z4126,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4898,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z5486,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),Z7128,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R (R Z7251 u18 18) u82 82),(R u65 Z70 65)⟩,⟨Z964,Z4452,Z964,Z964⟩,⟨Z2030,(R Z5055 u76 76),Z2030,Z2030⟩,⟨(R u102 Z2793 102),Z5818,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3764,(R Z7565 u88 88),(R u102 Z289 102)⟩,⟨Z1168,Z4690,Z1168,Z1168⟩,⟨Z2178,Z5201,Z2178,Z2178⟩,⟨(R u26 Z2972 26),(R Z6717 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4010 u36 36) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1409 26),Z4793,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u110 Z2387 110),(R (R Z5378 u36 36) u100 100),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u127 Z3151 127),(R Z6957 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,Z4172,Z702,Z702⟩,⟨Z1765,(R Z4920 u76 76),Z1765,Z1765⟩,⟨(R u49 Z2609 49),Z5591,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3295 127),Z7158,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R (R Z7278 u18 18) u82 82),(R u65 Z129 65)⟩,⟨Z1006,Z4496,Z1006,Z1006⟩,⟨(R Z2081 u100 100),Z5083,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2841 127),Z5859,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,Z7696,(R u79 Z346 79)⟩,⟨(R Z1208 u32 32),Z4726,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2225,Z5245,Z2225,Z2225⟩,⟨(R Z3016 u90 90),(R (R Z6754 u18 18) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4049 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1496 u95 95),Z4831,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2454,Z5409,Z2454,Z2454⟩,⟨(R Z3201 u46 46),(R (R (R Z7039 u18 18) u82 82) u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4214 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1893 u38 38),(R Z4945 u76 76),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2665,(R (R Z5665 u36 36) u100 100),Z2665,Z2665⟩,⟨Z3351,(R (R Z7192 u18 18) u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R (R Z7216 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4282,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1963 102),(R Z4988 u76 76),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2706 49),(R (R Z5761 u36 36) u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3688,(R (R Z7489 u88 88) u92 92),(R u1 Z212 1)⟩,⟨Z1071,(R (R Z4581 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2138,Z5134,Z2138,Z2138⟩,⟨Z2896,(R (R Z6199 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨Z390,Z3878,Z7822,Z390⟩,⟨(R u26 Z1300 26),Z4752,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2268 u36 36),Z5307,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3087,Z6842,Z3087,Z3087⟩⟩,⟨⟨Z590,(R Z4098 u76 76),Z590,Z590⟩,⟨(R u96 Z1542 96),Z4879,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2530 113),Z5450,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),(R Z7090 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R (R (R Z7236 u18 18) u82 82) u92 92),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4344,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,(R (R (R Z5020 u36 36) u76 76) u100 100),Z2002,Z2002⟩,⟨Z2764,(R (R Z5777 u36 36) u100 100),Z2764,Z2764⟩⟩,⟨⟨(R Z271 u38 38),Z3729,(R Z7537 u88 88),(R Z271 u38 38)⟩,⟨Z1112,Z4646,Z1112,Z1112⟩,⟨Z2166,Z5179,Z2166,Z2166⟩,⟨(R u49 Z2932 49),Z6597,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3971,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z4776,Z1381,Z1381⟩,⟨(R Z2319 u46 46),Z5348,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3120 u92 92),(R (R Z6907 u18 18) u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),Z4138,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4902,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z5493,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),Z7136,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R (R Z7256 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z969,Z4460,Z969,Z969⟩,⟨Z2050,Z5061,Z2050,Z2050⟩,⟨(R u102 Z2798 102),Z5831,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z300,Z3771,Z7626,Z300⟩,⟨(R (R Z1179 u88 88) u95 95),Z4698,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2182,Z5207,Z2182,Z2182⟩,⟨(R u26 Z2983 26),(R (R Z6731 u18 18) u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z503,Z4024,Z503,Z503⟩,⟨Z1452,Z4797,Z1452,Z1452⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5393,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u127 Z3162 127),(R Z6977 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u110 Z707 110),Z4180,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1788 u36 36),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2622 113),(R (R Z5615 u36 36) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7170,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z152,Z3637,(R (R Z7286 u18 18) u82 82),Z152⟩,⟨(R (R Z1020 u82 82) u92 92),Z4506,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2104,Z5087,Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z5870,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z356,Z3831,Z7747,Z356⟩,⟨Z1261,(R Z4733 u76 76),Z1261,Z1261⟩,⟨Z2237,Z5256,Z2237,Z2237⟩,⟨(R u63 Z3025 63),(R (R Z6759 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4054 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),Z4836,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2478 u46 46),Z5414,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3210,(R (R Z7043 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z732 15),Z4228,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1900 102),(R Z4949 u76 76),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2673 u36 36),(R (R Z5669 u36 36) u100 100),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3359,(R (R Z7199 u18 18) u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R (R Z7222 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z4298,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R Z4994 u76 76),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u113 Z2731 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3696,(R (R Z7504 u88 88) u92 92),(R u65 Z226 65)⟩,⟨Z1076,(R (R Z4585 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2145,(R (R Z5150 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2906,(R (R Z6215 u18 18) u82 82),Z2906,Z2906⟩⟩,⟨⟨(R Z400 u88 88),Z3882,Z7831,(R Z400 u88 88)⟩,⟨(R u26 (R Z1309 u18 18) 26),(R (R Z4758 u36 36) u100 100),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2280,Z5311,Z2280,Z2280⟩,⟨Z3094,(R (R Z6884 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z620 15),(R Z4108 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4888,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z5465 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),Z7102,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R (R Z7240 u18 18) u82 82),(R u1 Z40 1)⟩,⟨Z940,Z4356,Z940,Z940⟩,⟨Z2015,(R Z5044 u76 76),Z2015,Z2015⟩,⟨(R Z2778 u38 38),(R (R Z5781 u36 36) u100 100),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3741,(R Z7545 u88 88),(R u102 Z277 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4660,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2170,Z5190,Z2170,Z2170⟩,⟨(R u113 Z2947 113),Z6623,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3980,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1390 u92 92) u95 95),Z4782,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R Z5353 u36 36) u100 100),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3124,(R (R Z6912 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z671,(R (R Z4150 u36 36) u100 100),Z671,Z671⟩,⟨Z1712,(R Z4906 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z5501,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3266 63),Z7146,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R Z7265 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z977,(R (R Z4474 u36 36) u100 100),Z977,Z977⟩,⟨(R u102 Z2058 102),Z5071,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2814 63),Z5843,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3793,(R Z7667 u92 92),(R u79 Z328 79)⟩,⟨Z1186,Z4708,Z1186,Z1186⟩,⟨Z2193,Z5219,Z2193,Z2193⟩,⟨Z2994,Z6742,Z2994,Z2994⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4032,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1471,(R (R Z4803 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5399,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),Z7000,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,Z4188,Z711,Z711⟩,⟨(R Z1813 u100 100),(R Z4934 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z5639,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3319,(R (R Z7177 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z173,Z3644,(R (R Z7308 u88 88) u92 92),Z173⟩,⟨Z1025,(R (R Z4558 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2112,Z5094,Z2112,Z2112⟩,⟨Z2862,(R (R Z6035 u18 18) u82 82),Z2862,Z2862⟩⟩,⟨⟨Z366,Z3854,Z7758,Z366⟩,⟨Z1280,(R Z4738 u76 76),Z1280,Z1280⟩,⟨Z2242,(R (R Z5271 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3045 127),(R Z6767 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4062 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1510,Z4844,Z1510,Z1510⟩,⟨Z2505,Z5431,Z2505,Z2505⟩,⟨Z3214,(R (R Z7047 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z737 15),Z4242,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1951 102),(R Z4954 u76 76),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2684,Z5689,Z2684,Z2684⟩,⟨Z3380,(R (R (R (R Z7203 u18 18) u82 82) u88 88) u92 92),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R (R (R Z7227 u18 18) u82 82) u92 92),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),Z4306,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1973 102),(R Z5000 u76 76),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2739 113),(R (R Z5769 u36 36) u100 100),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,(R (R Z7509 u88 88) u92 92),(R u65 Z239 65)⟩,⟨Z1085,Z4624,Z1085,Z1085⟩,⟨Z2152,(R (R Z5154 u36 36) u100 100),Z2152,Z2152⟩,⟨(R Z2910 u88 88),(R Z6395 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z405 u88 88),Z3886,Z7848,(R Z405 u88 88)⟩,⟨Z1345,Z4765,Z1345,Z1345⟩,⟨(R (R Z2292 u76 76) u100 100),Z5323,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3099,Z6895,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),(R Z4118 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z4894,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2538 113),(R (R Z5470 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),(R Z7113 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R (R Z7246 u18 18) u82 82),(R u65 Z63 65)⟩,⟨Z950,(R (R Z4432 u36 36) u100 100),Z950,Z950⟩,⟨Z2025,(R Z5051 u76 76),Z2025,Z2025⟩,⟨(R u102 Z2789 102),(R (R Z5785 u36 36) u100 100),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z285,Z3760,(R Z7555 u88 88),Z285⟩,⟨Z1150,Z4676,Z1150,Z1150⟩,⟨(R u110 Z2174 110),Z5195,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u113 Z2956 113),Z6669,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3992,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1397 26),Z4787,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u110 Z2381 110),(R (R Z5374 u36 36) u100 100),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3128 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4164,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1736 u36 36),(R Z4916 u76 76),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,Z5506,Z2594,Z2594⟩,⟨(R u63 Z3272 63),Z7153,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R (R Z7273 u18 18) u82 82),(R u65 Z118 65)⟩,⟨Z987,Z4486,Z987,Z987⟩,⟨Z2066,Z5076,Z2066,Z2066⟩,⟨(R u63 Z2826 63),Z5851,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,(R Z7672 u92 92),(R u79 Z340 79)⟩,⟨Z1194,Z4718,Z1194,Z1194⟩,⟨Z2217,(R (R Z5237 u36 36) u100 100),Z2217,Z2217⟩,⟨Z3012,(R (R (R Z6750 u18 18) u82 82) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z513 15),Z4042,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1481,Z4811,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5404,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,Z7028,Z3195,Z3195⟩⟩,⟨⟨(R u110 Z716 110),Z4204,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1871,(R Z4939 u76 76),Z1871,Z1871⟩,⟨Z2645,Z5649,Z2645,Z2645⟩,⟨Z3325,(R (R Z7186 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3663,(R Z7338 u92 92),(R Z190 u100 100)⟩,⟨Z1051,(R (R Z4568 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2122,Z5099,Z2122,Z2122⟩,⟨Z2878,(R (R Z6103 u18 18) u82 82),Z2878,Z2878⟩⟩,⟨⟨Z374,Z3861,Z7766,Z374⟩,⟨(R Z1286 u90 90),(R Z4744 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2248,(R (R Z5275 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z6798 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,(R Z4071 u76 76),Z579,Z579⟩,⟨Z1520,Z4848,Z1520,Z1520⟩,⟨(R u49 Z2515 49),Z5438,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3218,(R (R Z7052 u18 18) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z744 79),Z4252,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z4961 u76 76),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z2694 u100 100),Z5696,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3395,(R (R (R Z7207 u18 18) u82 82) u88 88),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R (R (R Z7213 u18 18) u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4274 u36 36) u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1960 102),(R Z4979 u76 76),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2699 u100 100),Z5704,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,(R Z7427 u92 92),(R u1 Z200 1)⟩,⟨Z1059,(R (R Z4578 u36 36) u100 100),Z1059,Z1059⟩,⟨Z2134,Z5124,Z2134,Z2134⟩,⟨Z2886,Z6167,Z2886,Z2886⟩⟩,⟨⟨Z380,Z3874,Z7807,Z380⟩,⟨(R u26 Z1294 26),(R Z4749 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2258,Z5297,Z2258,Z2258⟩,⟨Z3071,(R Z6822 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z587,(R (R (R Z4084 u36 36) u76 76) u100 100),Z587,Z587⟩,⟨Z1535,(R (R Z4865 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2527 113),(R (R Z5444 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u110 Z3223 110),(R (R Z7083 u88 88) u92 92),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R (R (R Z7232 u18 18) u82 82) u92 92),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4330 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1989,Z1989⟩,⟨Z2753,(R (R Z5774 u36 36) u100 100),Z2753,Z2753⟩⟩,⟨⟨Z261,Z3719,(R Z7525 u88 88),Z261⟩,⟨Z1096,Z4638,Z1096,Z1096⟩,⟨(R u110 Z2163 110),Z5175,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u49 Z2921 49),Z6571,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3911,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,Z4771,Z1363,Z1363⟩,⟨Z2313,Z5344,Z2313,Z2313⟩,⟨Z3111,(R (R Z6904 u18 18) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z648 79),Z4128,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4899,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z5487,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),Z7130,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3563,(R (R Z7252 u18 18) u82 82),(R Z87 u82 82)⟩,⟨Z965,Z4454,Z965,Z965⟩,⟨Z2038,(R Z5056 u76 76),Z2038,Z2038⟩,⟨Z2794,Z5819,Z2794,Z2794⟩⟩,⟨⟨(R u102 Z292 102),Z3765,(R Z7566 u88 88),(R u102 Z292 102)⟩,⟨Z1171,Z4692,Z1171,Z1171⟩,⟨(R u110 Z2179 110),Z5204,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z2977,(R Z6719 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4012 u36 36) u100 100),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1410 26),Z4794,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z5379 u36 36) u100 100),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3152 127),(R Z6958 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,Z4174,Z703,Z703⟩,⟨Z1783,(R Z4921 u76 76),Z1783,Z1783⟩,⟨(R u49 Z2610 49),(R (R Z5609 u36 36) u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3296 127),Z7162,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R (R Z7282 u18 18) u82 82),(R u65 Z130 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4498,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2083,Z5084,Z2083,Z2083⟩,⟨(R u127 Z2846 127),Z5860,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,Z3827,Z7722,Z349⟩,⟨Z1235,Z4728,Z1235,Z1235⟩,⟨Z2229,Z5246,Z2229,Z2229⟩,⟨(R Z3017 u90 90),(R (R Z6755 u18 18) u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4050 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u95 95),Z4833,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2475 u46 46),Z5410,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R Z3203 u46 46),(R (R Z7040 u18 18) u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4215 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1894 u38 38),(R Z4946 u76 76),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2670 u36 36),(R (R Z5666 u36 36) u100 100),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3352,(R (R Z7193 u18 18) u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R (R Z7217 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4284,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R Z4989 u76 76),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u49 Z2707 49),(R (R Z5762 u36 36) u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3689,(R (R Z7501 u88 88) u92 92),(R u1 Z213 1)⟩,⟨Z1072,(R (R Z4582 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2139,Z5135,Z2139,Z2139⟩,⟨Z2897,(R (R Z6203 u18 18) u82 82),Z2897,Z2897⟩⟩,⟨⟨Z392,Z3879,Z7824,Z392⟩,⟨(R u26 Z1301 26),Z4753,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2269,Z5308,Z2269,Z2269⟩,⟨Z3091,Z6847,Z3091,Z3091⟩⟩,⟨⟨Z591,(R Z4100 u76 76),Z591,Z591⟩,⟨(R Z1551 u90 90),Z4881,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2531 113),Z5451,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),(R Z7092 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R (R (R Z7237 u18 18) u82 82) u92 92),(R u1 Z36 1)⟩,⟨Z917,Z4348,Z917,Z917⟩,⟨Z2004,(R Z5032 u76 76),Z2004,Z2004⟩,⟨Z2768,(R (R Z5778 u36 36) u100 100),Z2768,Z2768⟩⟩,⟨⟨(R Z272 u38 38),Z3733,(R Z7538 u88 88),(R Z272 u38 38)⟩,⟨Z1122,Z4648,Z1122,Z1122⟩,⟨(R u110 Z2167 110),Z5186,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u113 Z2940 113),Z6603,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3974 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z4778,Z1382,Z1382⟩,⟨(R u110 Z2326 110),Z5349,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R Z3121 u92 92),(R (R Z6908 u18 18) u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z659 79),Z4140,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4903,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),Z5495,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7139,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R (R Z7258 u18 18) u82 82),(R u1 Z92 1)⟩,⟨Z970,Z4464,Z970,Z970⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5063 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2799 102),Z5834,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,(R Z7647 u92 92),(R u15 Z308 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4700,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2186,(R (R Z5212 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u26 Z2984 26),(R Z6734 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4026,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1468,Z4798,Z1468,Z1468⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5394,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3163 127),(R Z6981 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,Z4182,Z708,Z708⟩,⟨(R Z1789 u36 36),(R Z4930 u76 76),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2623 113),(R (R Z5616 u36 36) u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3639,(R (R Z7290 u18 18) u82 82),Z158⟩,⟨(R (R Z1021 u88 88) u92 92),Z4508,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2107,Z5089,Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z5871,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z357,Z3832,Z7749,Z357⟩,⟨Z1273,(R Z4734 u76 76),Z1273,Z1273⟩,⟨Z2238,Z5257,Z2238,Z2238⟩,⟨(R u63 Z3031 63),(R (R Z6761 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4057 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),Z4837,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2479,Z5415,Z2479,Z2479⟩,⟨(R u110 Z3211 110),(R (R Z7044 u18 18) u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z734 15),Z4232,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1901 102),(R Z4950 u76 76),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2678,(R (R Z5670 u36 36) u100 100),Z2678,Z2678⟩,⟨Z3372,(R (R Z7200 u18 18) u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R (R Z7224 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z4300,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z4997 u76 76),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u113 Z2732 113),(R (R Z5766 u36 36) u100 100),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3697,(R (R Z7505 u88 88) u92 92),(R u65 Z227 65)⟩,⟨Z1078,(R (R Z4586 u36 36) u100 100),Z1078,Z1078⟩,⟨Z2146,(R (R Z5151 u36 36) u100 100),Z2146,Z2146⟩,⟨(R Z2907 u88 88),(R (R Z6223 u18 18) u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z401,Z3883,Z7836,Z401⟩,⟨(R u26 Z1311 26),Z4761,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2289 u100 100),Z5312,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3095,(R Z6887 u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z621 15),(R Z4110 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 Z1648 96),Z4890,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2535 113),(R (R Z5466 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),Z7106,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R (R Z7241 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z941,Z4360,Z941,Z941⟩,⟨Z2016,(R Z5045 u76 76),Z2016,Z2016⟩,⟨Z2781,(R (R Z5782 u36 36) u100 100),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z282 102),Z3756,(R Z7547 u88 88),(R u102 Z282 102)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4664,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2171,Z5191,Z2171,Z2171⟩,⟨(R u113 Z2952 113),Z6625,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3982,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z4783,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u110 Z2377 110),Z5359,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3125 63),(R (R Z6914 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z688,(R (R Z4152 u36 36) u100 100),Z688,Z688⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z4908 u76 76),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2573 113),Z5503,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3267 63),Z7147,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R (R Z7267 u18 18) u82 82),(R u65 Z115 65)⟩,⟨Z978,(R (R Z4476 u36 36) u100 100),Z978,Z978⟩,⟨(R u102 Z2059 102),Z5072,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2815 63),Z5848,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3794,(R Z7668 u92 92),(R u79 Z331 79)⟩,⟨Z1188,Z4712,Z1188,Z1188⟩,⟨Z2205,Z5220,Z2205,Z2205⟩,⟨Z3002,Z6747,Z3002,Z3002⟩⟩,⟨⟨(R Z510 u90 90),Z4034,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1478,Z4808,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5400,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,Z7017,Z3175,Z3175⟩⟩,⟨⟨(R u110 Z713 110),Z4190,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1814 u100 100),(R Z4935 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z5643,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R (R Z7181 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z179,Z3645,(R Z7315 u88 88),Z179⟩,⟨Z1037,(R (R Z4560 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2113,Z5095,Z2113,Z2113⟩,⟨Z2871,Z6075,Z2871,Z2871⟩⟩,⟨⟨Z369,Z3856,Z7760,Z369⟩,⟨(R Z1282 u90 90),(R Z4739 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,(R (R Z5272 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u127 Z3049 127),Z6776,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z569,(R Z4064 u76 76),Z569,Z569⟩,⟨(R u26 Z1517 26),Z4845,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2509 49),(R (R Z5433 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u110 Z3215 110),(R (R Z7048 u18 18) u82 82),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z741 15),Z4244,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2686,Z5690,Z2686,Z2686⟩,⟨Z3392,(R (R (R Z7204 u18 18) u82 82) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R (R (R Z7228 u18 18) u82 82) u92 92),(R u65 Z27 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4308,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1977,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2743 113),(R (R Z5770 u36 36) u100 100),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3708,(R (R Z7510 u88 88) u92 92),Z244⟩,⟨Z1086,Z4628,Z1086,Z1086⟩,⟨Z2156,(R (R Z5155 u36 36) u100 100),Z2156,Z2156⟩,⟨(R Z2911 u88 88),(R Z6487 u92 92),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3895,Z7852,(R u1 Z411 1)⟩,⟨Z1351,Z4766,Z1351,Z1351⟩,⟨(R (R Z2293 u76 76) u100 100),Z5324,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3100,Z6896,Z3100,Z3100⟩⟩,⟨⟨Z643,(R Z4120 u76 76),Z643,Z643⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z4895,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2540 113),(R (R Z5471 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),(R Z7117 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,(R (R Z7247 u18 18) u82 82),(R u65 Z65 65)⟩,⟨Z951,Z4440,Z951,Z951⟩,⟨Z2027,(R Z5052 u76 76),Z2027,Z2027⟩,⟨Z2790,(R (R Z5786 u36 36) u100 100),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z286 102),Z3761,(R Z7556 u88 88),(R u102 Z286 102)⟩,⟨Z1153,Z4678,Z1153,Z1153⟩,⟨(R u110 Z2175 110),Z5196,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u113 Z2958 113),Z6683,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u26 Z471 26),Z3998,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1398 26),(R (R Z4789 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R Z5375 u36 36) u100 100),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3136 63),(R Z6949 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z695 u46 46),Z4166,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1737 u38 38),(R Z4917 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2597 49),Z5507,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),Z7155,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R (R Z7275 u18 18) u82 82),(R u65 Z126 65)⟩,⟨Z988,Z4488,Z988,Z988⟩,⟨(R u102 Z2070 102),(R (R Z5078 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2834 127),Z5853,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3816,(R Z7679 u92 92),(R u79 Z341 79)⟩,⟨Z1195,Z4720,Z1195,Z1195⟩,⟨Z2219,Z5240,Z2219,Z2219⟩,⟨(R Z3013 u90 90),(R (R Z6751 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4044,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1482,Z4812,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5405,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3198 u46 46),Z7029,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u110 Z717 110),Z4206,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1885,(R Z4940 u76 76),Z1885,Z1885⟩,⟨Z2647,Z5650,Z2647,Z2647⟩,⟨Z3326,(R (R (R Z7188 u18 18) u82 82) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3665,(R Z7340 u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨Z1052,(R (R Z4572 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2125,Z5100,Z2125,Z2125⟩,⟨Z2882,(R Z6123 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z376,Z3863,Z7767,Z376⟩,⟨Z1287,(R Z4745 u76 76),Z1287,Z1287⟩,⟨Z2249,(R (R Z5276 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R Z6801 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z580,(R Z4072 u76 76),Z580,Z580⟩,⟨(R u96 Z1528 96),(R (R Z4860 u36 36) u100 100),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u49 Z2518 49),Z5439,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u110 Z3219 110),Z7063,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z746 79),Z4264,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1956 102),(R Z4962 u76 76),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2695,Z5698,Z2695,Z2695⟩,⟨Z3397,(R (R (R Z7208 u18 18) u82 82) u88 88),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3434,(R (R (R Z7214 u18 18) u82 82) u88 88),(R u1 Z10 1)⟩,⟨Z758,(R (R Z4275 u36 36) u100 100),Z758,Z758⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2700,Z5705,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R Z7429 u92 92),(R u1 Z201 1)⟩,⟨Z1064,(R (R Z4579 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2135,Z5126,Z2135,Z2135⟩,⟨Z2888,(R (R (R Z6179 u18 18) u82 82) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z383,Z3875,Z7811,Z383⟩,⟨(R u26 Z1295 26),(R Z4750 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2261,Z5299,Z2261,Z2261⟩,⟨Z3085,(R Z6824 u92 92),Z3085,Z3085⟩⟩,⟨⟨Z588,(R Z4092 u76 76),Z588,Z588⟩,⟨(R u96 Z1540 96),(R (R Z4866 u36 36) u100 100),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2528 113),Z5447,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3225,(R Z7085 u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R (R (R Z7233 u18 18) u82 82) u92 92),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4332 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1990,Z1990⟩,⟨Z2755,(R (R Z5775 u36 36) u100 100),Z2755,Z2755⟩⟩,⟨⟨(R Z269 u38 38),Z3722,(R Z7526 u88 88),(R Z269 u38 38)⟩,⟨Z1110,Z4640,Z1110,Z1110⟩,⟨Z2164,Z5176,Z2164,Z2164⟩,⟨(R u49 Z2926 49),Z6579,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3927,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,Z4772,Z1364,Z1364⟩,⟨Z2315,Z5346,Z2315,Z2315⟩,⟨Z3114,(R (R (R Z6905 u18 18) u82 82) u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z656 79),Z4130,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4900,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z5490,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),Z7131,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R (R Z7254 u18 18) u82 82),Z88⟩,⟨Z966,Z4456,Z966,Z966⟩,⟨Z2039,Z5057,Z2039,Z2039⟩,⟨(R u102 Z2795 102),Z5824,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3767,(R Z7571 u92 92),(R u102 Z293 102)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4694,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u110 Z2180 110),Z5205,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u26 Z2978 26),Z6720,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z478 26),Z4018,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1414,Z4795,Z1414,Z1414⟩,⟨(R u110 (R u102 Z2389 102) 110),(R (R Z5380 u36 36) u100 100),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3153 127),(R Z6971 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u110 Z704 110),Z4176,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1786 u36 36),(R Z4922 u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2619,(R (R Z5613 u36 36) u100 100),Z2619,Z2619⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7165,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R (R Z7284 u18 18) u82 82),Z141⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4500,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2084,Z5085,Z2084,Z2084⟩,⟨(R u127 Z2847 127),Z5864,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,Z3829,Z7726,Z353⟩,⟨(R u26 Z1236 26),Z4730,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2230,(R (R Z5248 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3018,(R (R Z6756 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z536,(R Z4051 u76 76),Z536,Z536⟩,⟨(R Z1499 u95 95),Z4834,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2476 u46 46),Z5412,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3208,(R (R (R Z7041 u18 18) u82 82) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4216 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),(R Z4947 u76 76),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2671 u36 36),(R (R Z5667 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3353,(R (R Z7195 u18 18) u82 82),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R (R Z7218 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4294,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z4990 u76 76),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u49 Z2719 49),(R (R Z5763 u36 36) u100 100),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3690,(R (R Z7502 u88 88) u92 92),(R u65 Z221 65)⟩,⟨Z1074,(R (R Z4583 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2140,Z5137,Z2140,Z2140⟩,⟨Z2899,(R (R Z6207 u18 18) u82 82),Z2899,Z2899⟩⟩,⟨⟨Z394,Z3880,Z7825,Z394⟩,⟨(R u26 Z1304 26),Z4755,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2271,Z5309,Z2271,Z2271⟩,⟨Z3092,Z6864,Z3092,Z3092⟩⟩,⟨⟨Z618,(R Z4104 u76 76),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4885,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z5452,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),(R Z7093 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R (R Z7238 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z922,Z4352,Z922,Z922⟩,⟨Z2009,(R Z5041 u76 76),Z2009,Z2009⟩,⟨Z2771,(R (R Z5779 u36 36) u100 100),Z2771,Z2771⟩⟩,⟨⟨(R Z273 u38 38),Z3735,(R Z7541 u88 88),(R Z273 u38 38)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4652,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u110 Z2168 110),Z5187,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u113 Z2943 113),Z6607,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3976 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z4780,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2347,Z5350,Z2347,Z2347⟩,⟨(R Z3122 u92 92),(R (R Z6909 u18 18) u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z660 79),Z4142,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4904 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z5497,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,Z7140,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,(R (R Z7260 u18 18) u82 82),(R u1 Z102 1)⟩,⟨Z975,Z4466,Z975,Z975⟩,⟨(R (R Z2052 u36 36) u38 38),Z5066,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2801,Z5839,Z2801,Z2801⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R Z7653 u92 92),(R u15 Z309 15)⟩,⟨Z1183,Z4704,Z1183,Z1183⟩,⟨Z2189,Z5214,Z2189,Z2189⟩,⟨Z2986,Z6738,Z2986,Z2986⟩⟩,⟨⟨(R Z507 u76 76),Z4028,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1469,Z4800,Z1469,Z1469⟩,⟨(R u110 Z2397 110),Z5395,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u127 Z3164 127),Z6995,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,Z4184,Z709,Z709⟩,⟨Z1808,(R Z4931 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2624 113),Z5628,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,(R (R Z7175 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3641,(R (R Z7291 u18 18) u82 82),(R Z164 u36 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4510,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2108,Z5090,Z2108,Z2108⟩,⟨Z2855,Z5872,Z2855,Z2855⟩⟩,⟨⟨Z359,Z3847,Z7753,Z359⟩,⟨Z1274,(R Z4735 u76 76),Z1274,Z1274⟩,⟨Z2240,(R (R Z5269 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u63 Z3037 63),(R (R Z6762 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4058 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,(R (R Z4839 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u110 Z2491 110),Z5416,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3212,(R (R Z7045 u18 18) u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z735 15),Z4238,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,(R Z4951 u76 76),Z1911,Z1911⟩,⟨Z2680,(R (R Z5671 u36 36) u100 100),Z2680,Z2680⟩,⟨Z3375,(R (R Z7201 u18 18) u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R (R Z7225 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4302,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1969 102),(R Z4998 u76 76),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2733 113),(R (R Z5767 u36 36) u100 100),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3703,(R (R Z7506 u88 88) u92 92),(R u65 Z232 65)⟩,⟨Z1079,(R (R Z4587 u36 36) u100 100),Z1079,Z1079⟩,⟨Z2150,(R (R Z5152 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z2908 u88 88),(R (R Z6227 u18 18) u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z403 u88 88),Z3884,Z7846,(R Z403 u88 88)⟩,⟨Z1341,Z4763,Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u100 100),Z5315,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3096,Z6890,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z622 15),(R Z4112 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),Z4891,(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2536 113),(R (R Z5467 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),(R Z7111 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R (R Z7243 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z948,Z4368,Z948,Z948⟩,⟨Z2022,(R Z5046 u76 76),Z2022,Z2022⟩,⟨(R u102 Z2782 102),(R (R Z5783 u36 36) u100 100),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3758,(R Z7550 u88 88),(R u102 Z283 102)⟩,⟨Z1129,Z4668,Z1129,Z1129⟩,⟨Z2172,Z5192,Z2172,Z2172⟩,⟨(R u113 Z2953 113),Z6655,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,⟨(R Z1393 u95 95),Z4784,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5360,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3126 63),(R (R Z6915 u18 18) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z692,Z4158,Z692,Z692⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),Z5504,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3269 63),Z7151,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R Z7270 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z979,Z4482,Z979,Z979⟩,⟨(R u102 Z2060 102),Z5073,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2821 63),Z5849,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3799,(R Z7670 u92 92),(R u79 Z334 79)⟩,⟨Z1189,Z4714,Z1189,Z1189⟩,⟨Z2212,Z5221,Z2212,Z2212⟩,⟨Z3003,(R (R Z6748 u18 18) u82 82),Z3003,Z3003⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4036,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1479,Z4809,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5401,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,Z7020,Z3177,Z3177⟩⟩,⟨⟨Z714,Z4192,Z714,Z714⟩,⟨(R Z1815 u100 100),(R Z4936 u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z5644,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3321,(R (R Z7183 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3649,(R Z7320 u92 92),(R Z188 u76 76)⟩,⟨Z1038,(R (R Z4562 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2115,Z5097,Z2115,Z2115⟩,⟨Z2872,Z6091,Z2872,Z2872⟩⟩,⟨⟨Z372,Z3858,Z7761,Z372⟩,⟨(R Z1283 u90 90),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2245,(R (R Z5273 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u127 Z3050 127),(R (R Z6794 u88 88) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z574,(R Z4069 u76 76),Z574,Z574⟩,⟨(R u26 Z1518 26),Z4846,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2510 49),Z5435,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3216,(R (R Z7050 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z742 79),Z4248,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1953 102),(R Z4958 u76 76),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2688,Z5691,Z2688,Z2688⟩,⟨Z3393,(R (R (R Z7205 u18 18) u82 82) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R (R (R Z7229 u18 18) u82 82) u92 92),(R u65 Z28 65)⟩,⟨Z811,Z4310,Z811,Z811⟩,⟨Z1978,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2744 113),(R (R Z5771 u36 36) u100 100),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3710,(R (R Z7511 u88 88) u92 92),Z247⟩,⟨Z1090,Z4632,Z1090,Z1090⟩,⟨(R Z2157 u46 46),(R (R Z5156 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2912,Z6515,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z3903,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,Z4767,Z1356,Z1356⟩,⟨(R (R Z2294 u76 76) u100 100),Z5325,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3105,Z6900,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z645 79),Z4122,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),Z4896,(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,⟨Z2541,(R (R Z5472 u36 36) u100 100),Z2541,Z2541⟩,⟨(R u127 Z3249 127),Z7123,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R (R Z7249 u18 18) u82 82),(R u65 Z66 65)⟩,⟨Z952,Z4444,Z952,Z952⟩,⟨Z2028,(R Z5053 u76 76),Z2028,Z2028⟩,⟨(R u102 Z2791 102),(R (R Z5787 u36 36) u100 100),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z287,Z3762,(R Z7558 u88 88),Z287⟩,⟨Z1154,Z4680,Z1154,Z1154⟩,⟨Z2176,(R (R Z5198 u36 36) u100 100),Z2176,Z2176⟩,⟨Z2961,Z6685,Z2961,Z2961⟩⟩,⟨⟨Z472,Z4000,Z472,Z472⟩,⟨Z1404,Z4791,Z1404,Z1404⟩,⟨(R u110 (R u102 Z2383 102) 110),(R (R Z5376 u36 36) u100 100),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3137 63),(R Z6953 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z696 u46 46),Z4168,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u102 Z1755 102),(R Z4918 u76 76),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2598 49),Z5508,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),Z7156,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R (R Z7276 u18 18) u82 82),(R u65 Z127 65)⟩,⟨Z989,Z4492,Z989,Z989⟩,⟨(R u102 Z2071 102),Z5080,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2837 127),Z5857,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3817,(R Z7685 u92 92),(R u79 Z343 79)⟩,⟨Z1198,Z4722,Z1198,Z1198⟩,⟨Z2223,Z5243,Z2223,Z2223⟩,⟨(R Z3014 u90 90),(R (R (R Z6752 u18 18) u82 82) u92 92),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4046,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,Z4826,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5406,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,Z7030,Z3199,Z3199⟩⟩,⟨⟨Z718,Z4208,Z718,Z718⟩,⟨Z1886,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1886,Z1886⟩,⟨Z2652,Z5651,Z2652,Z2652⟩,⟨Z3327,(R (R (R Z7190 u18 18) u82 82) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3668,(R (R Z7399 u88 88) u92 92),(R (R Z192 u76 76) u100 100)⟩,⟨Z1053,(R (R Z4574 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2130,Z5101,Z2130,Z2130⟩,⟨Z2883,Z6139,Z2883,Z2883⟩⟩,⟨⟨Z377,Z3866,Z7768,Z377⟩,⟨(R u26 Z1289 26),(R Z4746 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2252,Z5292,Z2252,Z2252⟩,⟨(R u127 Z3061 127),(R Z6803 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z581,(R Z4074 u76 76),Z581,Z581⟩,⟨(R u96 Z1529 96),(R (R Z4861 u36 36) u100 100),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2524 49),Z5440,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u110 Z3220 110),(R Z7070 u92 92),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z747 79),Z4266,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1957 102),(R Z4963 u76 76),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2696 u100 100),Z5699,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3399,(R (R (R Z7209 u18 18) u82 82) u88 88),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35325 ok35325)
