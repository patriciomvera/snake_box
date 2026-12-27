import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s29512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 954846689524023320) (lf 10805813401) (lf 10805813401)) (node (lf 16107815056) (lf 76974940848136) (lf 16107815056) (lf 16107815056)) (lf 13724918087124272316500)) (node (node (lf 5033517067) (lf 954870333855924252) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 8043735265026314502172) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135254360342678) (lf 8707854071681992327180) (lf 135254360342678) (lf 135254360342678)) (lf 68727329366077)) (node (node (lf 12013707411) (lf 1117005970372755534) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 1080983764853276712) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 108864805060676) (lf 1892547) (lf 1892547)) (lf 3293443)) (node (node (lf 3959660571) (lf 9150539902853831098384) (lf 3959660571) (lf 3959660571)) (node (lf 57729259987013) (lf 954865381221695546) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408036) (lf 120959567364166) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 107215269134371) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427527) (lf 9298239960631389061144) (lf 127005338427527) (lf 127005338427527)) (node (lf 133605361361107) (lf 134149546344456) (lf 133605361361107) (lf 133605361361107)) (lf 8121147447)) (node (node (lf 42333143965709) (lf 119859854393384) (lf 42333143965709) (lf 42333143965709)) (node (lf 2007189) (lf 1080959575597105192) (lf 2007189) (lf 2007189)) (node (lf 990912328639266970) (lf 7305793440084505690132) (lf 990912328639266970) (lf 990912328639266970)) (lf 141304224653501)) (node (node (lf 83418980732527781374738436) (lf 7084234350616960499728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2072765) (lf 9150422825756193669166) (lf 2072765) (lf 2072765)) (node (lf 16577798375) (lf 127557442535506) (lf 16577798375) (lf 16577798375)) (lf 3490065)) (node (node (lf 33537050976269) (lf 819738698689347608) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 927847081589702720) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 127557442535506) (lf 16175194347) (lf 16175194347)) (lf 3457357))) (node (node (node (lf 11208417415) (lf 1135014318145765392) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 7822203199355556839452) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158293) (lf 8560036924712169029644) (lf 64327135158293) (lf 64327135158293)) (lf 8121147497)) (node (node (lf 9731956871) (lf 878307492936286266) (lf 9731956871) (lf 9731956871)) (node (lf 4362526745) (lf 1116994970222805032) (lf 4362526745) (lf 4362526745)) (node (lf 6241820701) (lf 127554489745446) (lf 6241820701) (lf 6241820701)) (lf 1720445434587955310)) (node (node (lf 1237015) (lf 864770297587630096) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 9298086850338686091310) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 8117450201319434911804) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227943)) (node (node (lf 121506572181645) (lf 7895990173451506008088) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132458688581) (lf 9150548936441364922432) (lf 51132458688581) (lf 51132458688581)) (lf 1657395039200706664) (lf 3375457))) (node (node (node (lf 79791760605869319544422404) (lf 954870333587488792) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1360147563759878182) (lf 7822284264148849655836) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 134704470204565) (lf 8117450174931155845132) (lf 134704470204565) (lf 134704470204565)) (lf 8255332411)) (node (node (lf 79724190736521) (lf 1080969471201927232) (lf 79724190736521) (lf 79724190736521)) (node (lf 11584825526706189451290) (lf 113254932774952) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1135028616763703452) (lf 127554758180906) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8657969217)) (node (node (lf 14429905047) (lf 9150404794865009737744) (lf 14429905047) (lf 14429905047)) (node (lf 47834058006599) (lf 9150485880549023481910) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 111063828348996) (lf 7181262891) (lf 7181262891)) (lf 3309875)) (node (node (lf 1319055) (lf 9150422813661565763608) (lf 1319055) (lf 1319055)) (node (lf 1504245711217672206) (lf 1080980466318344268) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 16443662547) (lf 3178861)))) (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 12953329817) (lf 1116976278525280280) (lf 12953329817) (lf 12953329817)) (node (lf 50033618231379) (lf 8707493781512778776584) (lf 50033618231379) (lf 50033618231379)) (lf 136905641320661)) (node (node (lf 13624254603) (lf 107214597963816) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 9150566931048665137180) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278219) (lf 91269397528596) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658288700)) (node (node (lf 12013756563) (lf 1080980471888609364) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 1135039055815114792) (lf 12685107357) (lf 12685107357)) (node (lf 133056612319426) (lf 127556503011396) (lf 133056612319426) (lf 133056612319426)) (lf 3383707)) (node (node (lf 6107389979) (lf 702645107438092312) (lf 6107389979) (lf 6107389979)) (node (lf 1477220814650114056) (lf 9150539925943575281722) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16980484331) (lf 8707854103567829532742) (lf 16980484331) (lf 16980484331)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 107212047712272) (lf 4630683653) (lf 4630683653)) (node (lf 126455515504774) (lf 837755296490520604) (lf 126455515504774) (lf 126455515504774)) (node (lf 133605092909203) (lf 8707745983091911983112) (lf 133605092909203) (lf 133605092909203)) (lf 16712130803)) (node (node (lf 86321394720907) (lf 136352529055784) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691307031) (lf 864791188308672552) (lf 3691307031) (lf 3691307031)) (node (lf 1810525) (lf 115458653700116) (lf 1810525) (lf 1810525)) (lf 139104127525053)) (node (node (lf 10182981046451145187332) (lf 8855121781696298680336) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1441222253865304096) (lf 7600923345159537033262) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 16040911015) (lf 1933420) (lf 16040911015) (lf 16040911015)) (lf 3293461)) (node (node (lf 85837127537679366701088780) (lf 83567984312344) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291179273090748661770) (lf 1080969471202000960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 127558113624156) (lf 16040943823) (lf 16040943823)) (lf 3457359))) (node (node (node (lf 1122313) (lf 878301993096364056) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 7084369465202851627036) (lf 15771984011) (lf 15771984011)) (node (lf 64327135043605) (lf 111060070252556) (lf 64327135043605) (lf 64327135043605)) (lf 136905775554793)) (node (node (lf 13892706443) (lf 954870335869190202) (lf 13892706443) (lf 13892706443)) (node (lf 8120623129) (lf 927847081589604392) (lf 8120623129) (lf 8120623129)) (node (lf 68725718556749) (lf 8707908129171172032550) (lf 68725718556749) (lf 68725718556749)) (lf 2056439)) (node (node (lf 5838675991) (lf 963849490866176016) (lf 5838675991) (lf 5838675991)) (node (lf 46734412161093) (lf 9150666020136072118318) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404873) (lf 8117477222917199183932) (lf 132506789404873) (lf 132506789404873)) (lf 3195179)) (node (node (lf 8117414157133615939732) (lf 6863008534118911098904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 51132458688525) (lf 9150666030031676768320) (lf 51132458688525) (lf 51132458688525)) (lf 141303419347177) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 1080971123154092056) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384971431) (lf 9150449837458353291292) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 108861046964236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019)) (node (node (lf 9731940489) (lf 1116999922857476160) (lf 9731940489) (lf 9731940489)) (node (lf 103916399648939) (lf 131948912148520) (lf 103916399648939) (lf 103916399648939)) (node (lf 193522637176864) (lf 1458226) (lf 193522637176864) (lf 193522637176864)) (lf 17249050817)) (node (node (lf 2214797321) (lf 9150422809263519252496) (lf 2214797321) (lf 2214797321)) (node (lf 98531217821732469624815622) (lf 9150666024534118629430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 115461874925636) (lf 15906726059) (lf 15906726059)) (lf 3359035)) (node (node (lf 87971266216078) (lf 7600923333064909127704) (lf 87971266216078) (lf 87971266216078)) (node (lf 13893198023) (lf 1135026961187029068) (lf 13893198023) (lf 13893198023)) (lf 16846315731) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 9150539907251877609496) (lf 352291) (lf 352291)) (node (lf 63227623530515) (lf 97865662087176) (lf 63227623530515) (lf 63227623530515)) (lf 16443662549)) (node (node (lf 13624369291) (lf 107215269134376) (lf 13624369291) (lf 13624369291)) (node (lf 1548467) (lf 9298275991627431346204) (lf 1548467) (lf 1548467)) (node (lf 12765696388745191309338) (lf 107762072190996) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 139105067245789)) (node (node (lf 1220629) (lf 1135024766928781398) (lf 1220629) (lf 1220629)) (node (lf 139100906021021) (lf 7822239238048180518958) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 127556637229126) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 14698127515) (lf 7084252369413516525592) (lf 14698127515) (lf 14698127515)) (node (lf 15638012103) (lf 9298276008120105762874) (lf 15638012103) (lf 15638012103)) (node (lf 7584211051) (lf 120959835799626) (lf 7584211051) (lf 7584211051)) (lf 3424585))) (node (node (node (lf 4764803079) (lf 864770297789153296) (lf 4764803079) (lf 4764803079)) (node (lf 7046766631) (lf 927827290380107804) (lf 7046766631) (lf 7046766631)) (node (lf 8929206032956583854226) (lf 120955406614536) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577880279)) (node (node (lf 85771571798154) (lf 878307492130979886) (lf 85771571798154) (lf 85771571798154)) (node (lf 135801968418983) (lf 1080963973643681832) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869853) (lf 134150351650836) (lf 6241869853) (lf 6241869853)) (lf 9445872513899808129212)) (node (node (lf 10537312403) (lf 6420169578360718196752) (lf 10537312403) (lf 10537312403)) (node (lf 140750441906336) (lf 9298023799943902789678) (lf 140750441906336) (lf 140750441906336)) (node (lf 9076870068535266164902) (lf 134155183489116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391773)) (node (node (lf 86322065875085) (lf 1080947480969150488) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416439435) (lf 8855365002464456196160) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 134155988795496) (lf 16040714415) (lf 16040714415)) (lf 3408215))) (node (node (node (lf 22541129293829) (lf 878307490654584856) (lf 22541129293829) (lf 22541129293829)) (node (lf 1941675) (lf 7379535384781250838556) (lf 1941675) (lf 1941675)) (node (lf 134705007206611) (lf 129751768203276) (lf 134705007206611) (lf 134705007206611)) (lf 140754200477940)) (node (node (lf 7600842263877932630150) (lf 105558217064483) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120508441) (lf 1080969471201902632) (lf 8120508441) (lf 8120508441)) (node (lf 139103053766869) (lf 111062083518506) (lf 139103053766869) (lf 139103053766869)) (lf 2105473)) (node (node (lf 10268893331) (lf 1134986279256391696) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 7379562420672666271798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033582792) (lf 127555966140476) (lf 131957033582792) (lf 131957033582792)) (lf 3326251)) (node (node (lf 270359) (lf 7822239225953552613400) (lf 270359) (lf 270359)) (node (lf 59928551661581) (lf 1117002666804346952) (lf 59928551661581) (lf 59928551661581)) (lf 1153054011731837160) (lf 3195235))) (node (node (node (lf 109961364447366) (lf 85766403588124) (lf 109961364447366) (lf 109961364447366)) (node (lf 130853629116558) (lf 9150485866255372320796) (lf 130853629116558) (lf 130853629116558)) (node (lf 1540295949585891398) (lf 8707773006888699510796) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 16846315707)) (node (node (lf 1204243) (lf 116561319460940) (lf 1204243) (lf 1204243)) (node (lf 1126003273486450842) (lf 1080977167783411752) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 827427) (lf 108864268189756) (lf 827427) (lf 827427)) (lf 1157563659344281792)) (node (node (lf 720660063086346376) (lf 7822284257551779889168) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127008023060679) (lf 7600923351756606799930) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 129755526299716) (lf 16846250155) (lf 16846250155)) (lf 3350935)) (node (node (lf 4362346525) (lf 8855301930079440338968) (lf 4362346525) (lf 4362346525)) (node (lf 13893165199) (lf 9298140914424935563348) (lf 13893165199) (lf 13893165199)) (lf 2007157) (lf 3457393)))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 8855419023669752184856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020455122562727954) (lf 1114120) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980549845)) (node (node (lf 15944059559947) (lf 13086851112) (lf 15944059559947) (lf 15944059559947)) (node (lf 2007219) (lf 900815587817930792) (lf 2007219) (lf 2007219)) (node (lf 138003542139083) (lf 127553281785876) (lf 138003542139083) (lf 138003542139083)) (lf 139105067049149)) (node (node (lf 46731190542357) (lf 684626310882066448) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559197) (lf 837765193303277614) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 127556905664586) (lf 7047274535) (lf 7047274535)) (lf 3293453)) (node (node (lf 14698111115) (lf 8855139800492854706200) (lf 14698111115) (lf 14698111115)) (node (lf 13490495625) (lf 7896107289032050409536) (lf 13490495625) (lf 13490495625)) (node (lf 7449960527) (lf 8560280153176907939914) (lf 7449960527) (lf 7449960527)) (lf 3293515))) (node (node (node (lf 11208302727) (lf 963877532305375248) (lf 11208302727) (lf 11208302727)) (node (lf 10994520702000933650442) (lf 1116978477548240924) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327672045651) (lf 81373255860236) (lf 64327672045651) (lf 64327672045651)) (lf 16577650871)) (node (node (lf 3154255887) (lf 878307492667850806) (lf 3154255887) (lf 3154255887)) (node (lf 135252212596886) (lf 900822184887795752) (lf 135252212596886) (lf 135252212596886)) (node (lf 51133398229021) (lf 107763280150566) (lf 51133398229021) (lf 51133398229021)) (lf 1056879)) (node (node (lf 117108525703317) (lf 9297861653864642740240) (lf 117108525703317) (lf 117108525703317)) (node (lf 581699) (lf 1080959575597350958) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 103366038880306) (lf 66528037642313) (lf 66528037642313)) (lf 3490079)) (node (node (lf 88521223348365) (lf 7084333434206809341976) (lf 88521223348365) (lf 88521223348365)) (node (lf 981897982089117834) (lf 8855392024062220468288) (lf 981897982089117834) (lf 981897982089117834)) (lf 13577380161132323242088) (lf 3440987))) (node (node (node (lf 40134926016521) (lf 107212584878104) (lf 40134926016521) (lf 40134926016521)) (node (lf 1941645) (lf 9150422815860589019164) (lf 1941645) (lf 1941645)) (node (lf 134704470319253) (lf 8117414146134136815628) (lf 134704470319253) (lf 134704470319253)) (lf 2056315)) (node (node (lf 1224988445433233416) (lf 954870336271843392) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1531963) (lf 954873077803057192) (lf 1531963) (lf 1531963)) (node (lf 138553297944788) (lf 127554758180906) (lf 138553297944788) (lf 138553297944788)) (lf 8658067521)) (node (node (lf 12282159251) (lf 8855220860888101011472) (lf 12282159251) (lf 12282159251)) (node (lf 13423386818) (lf 9150449851752004452406) (lf 13423386818) (lf 13423386818)) (node (lf 8255283307) (lf 7748524331441874059332) (lf 8255283307) (lf 8255283307)) (lf 3162419)) (node (node (lf 188431) (lf 7084387477402337886232) (lf 188431) (lf 188431)) (node (lf 12249124504285601153036) (lf 9150539933640156676168) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7852679219) (lf 3178857))) (node (node (node (lf 1812045835) (lf 878307490923020316) (lf 1812045835) (lf 1812045835)) (node (lf 63225878437907) (lf 1080949679992700956) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104419007622332438) (lf 127552744914956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9298289549712696230074)) (node (node (lf 5570256915) (lf 138551552344140) (lf 5570256915) (lf 5570256915)) (node (lf 68723839311931) (lf 1080980466318344232) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 120958896275516) (lf 942187) (lf 942187)) (lf 3219847)) (node (node (lf 87971199107208) (lf 9150485859658302554128) (lf 87971199107208) (lf 87971199107208)) (node (lf 8486430125394151096454) (lf 9298023806540972556346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722712141) (lf 8707908145663846449220) (lf 62129722712141) (lf 62129722712141)) (lf 3522881)) (node (node (lf 270361) (lf 8855337958876459368472) (lf 270361) (lf 270361)) (node (lf 16174932113) (lf 9150666042126304673878) (lf 16174932113) (lf 16174932113)) (lf 68727597867109) (lf 3178869))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 963853888912982040) (lf 10805813393) (lf 10805813393)) (node (lf 131955221397648) (lf 7231754255613330292744) (lf 131955221397648) (lf 131955221397648)) (lf 13724936101522781798484)) (node (node (lf 9597722763) (lf 1080971123422527516) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 8855392004271011168284) (lf 12550856883) (lf 12550856883)) (node (lf 135254360244374) (lf 8707908114877520871436) (lf 135254360244374) (lf 135254360244374)) (lf 68727329235005)) (node (node (lf 14161191059) (lf 1135020368882270286) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 1117012562409111592) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 111063828348996) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 6107144219) (lf 9298113855443775946768) (lf 6107144219) (lf 6107144219)) (node (lf 40136939708425) (lf 1080966172667117626) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749317144652) (lf 127556637229126) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3260741))) (node (node (node (lf 4630585349) (lf 13086851107) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 9298275989428408090648) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410819158163) (lf 103363220307976) (lf 120410819158163) (lf 120410819158163)) (lf 7986896951)) (node (node (lf 9887580933094851559428) (lf 131948911853603) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134153036513428) (lf 1116988373152940072) (lf 134153036513428) (lf 134153036513428)) (node (lf 1126020867820241050) (lf 107762072190996) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 141304224522429)) (node (node (lf 10182981046451145187346) (lf 684626313297985552) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16980091037) (lf 9297996778346138517550) (lf 16980091037) (lf 16980091037)) (node (lf 15638257863) (lf 134154512400466) (lf 15638257863) (lf 15638257863)) (lf 3522833)) (node (node (lf 51129237020685) (lf 837753097467265048) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081294923) (lf 954868679756578880) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 129756465823826) (lf 16175194343) (lf 16175194343)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 878287699444989976) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 8855220867485170778140) (lf 15772016811) (lf 15772016811)) (node (lf 64327672045637) (lf 97865930522636) (lf 64327672045637) (lf 64327672045637)) (lf 8658034805)) (node (node (lf 11745239183) (lf 900827140340645946) (lf 11745239183) (lf 11745239183)) (node (lf 8120705079) (lf 1135009369000722472) (lf 8120705079) (lf 8120705079)) (node (lf 8389369933) (lf 134151559610406) (lf 8389369933) (lf 8389369933)) (lf 2105595)) (node (node (lf 1677910035) (lf 900799095143464976) (lf 1677910035) (lf 1677910035)) (node (lf 1663171) (lf 8855392014166615818286) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 8707746011679214305340) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260711)) (node (node (lf 121508719730837) (lf 8855220865286147522584) (lf 121508719730837) (lf 121508719730837)) (node (lf 59928551710789) (lf 8855419045659984740416) (lf 59928551710789) (lf 59928551710789)) (lf 132507192107241) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 963877532842246168) (lf 84122371432583) (lf 84122371432583)) (node (lf 1360147563759878158) (lf 7896071240443822080028) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1098999269653364932) (lf 8560172032700990390284) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8255266907)) (node (node (lf 9731956877) (lf 1080971125838446656) (lf 9731956877) (lf 9731956877)) (node (lf 11585104750433446281242) (lf 116553870311464) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 138553297895580) (lf 103366038880306) (lf 138553297895580) (lf 138553297895580)) (lf 1056833)) (node (node (lf 1253401) (lf 7084387473004291375120) (lf 1253401) (lf 1253401)) (node (lf 43435608825863) (lf 9298059833138968330294) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040960235) (lf 8117477227315245695044) (lf 16040960235) (lf 16040960235)) (lf 3326259)) (node (node (lf 1269911) (lf 9297996766251510611992) (lf 1269911) (lf 1269911)) (node (lf 1504262753983479822) (lf 1117009263874179148) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16443662515) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 1134990677303197720) (lf 12953329809) (lf 12953329809)) (node (lf 47834460741651) (lf 81372987424776) (lf 47834460741651) (lf 47834460741651)) (lf 16712114419)) (node (node (lf 11476787339) (lf 107214866432040) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 9298140883638609985564) (lf 16308986035) (lf 16308986035)) (node (lf 12765696388745191374922) (lf 93468420816916) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 114852675792889672121417788)) (node (node (lf 14161240211) (lf 1117009268907638868) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 1135043453861691432) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 129755526299716) (lf 7315726437) (lf 7315726437)) (lf 3178761)) (node (node (lf 10537361555) (lf 6420169582758764707864) (lf 10537361555) (lf 10537361555)) (node (lf 1477237857281687560) (lf 9298113878533520130106) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16980517101) (lf 115462277578826) (lf 16980517101) (lf 16980517101)) (lf 3211591))) (node (node (node (lf 1105927) (lf 878301992559493136) (lf 1105927) (lf 1105927)) (node (lf 126456052375686) (lf 864776894657396764) (lf 126456052375686) (lf 126456052375686)) (node (lf 133605361344659) (lf 108860778528776) (lf 133605361344659) (lf 133605361344659)) (lf 16712130791)) (node (node (lf 9731940491) (lf 138546786926627) (lf 9731940491) (lf 9731940491)) (node (lf 7986405415) (lf 900819985864507432) (lf 7986405415) (lf 7986405415)) (node (lf 6241869909) (lf 8707809040083765051412) (lf 6241869909) (lf 6241869909)) (lf 9445872513900345131228)) (node (node (lf 86321931657363) (lf 9150269686876188377104) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953551008) (lf 7822284274044454305838) (lf 12953551008) (lf 12953551008)) (node (lf 16577781959) (lf 1998964) (lf 16577781959) (lf 16577781959)) (lf 3326229)) (node (node (lf 85837127663781805736280084) (lf 927825091356852248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233316286277107722) (lf 1116998268757835840) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 129757136912476) (lf 16040943791) (lf 16040943791)) (lf 3539279))) (node (node (node (lf 13745036271623) (lf 878304192119652376) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944579064422538) (lf 7379517370382741323804) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12544200348022960848916) (lf 1146892) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 141303956283625)) (node (node (lf 11745222791) (lf 981891933633462330) (lf 11745222791) (lf 11745222791)) (node (lf 4362412057) (lf 954868679756480552) (lf 4362412057) (lf 4362412057)) (node (lf 51132995575837) (lf 103365502009386) (lf 51132995575837) (lf 51132995575837)) (lf 2056431)) (node (node (lf 3691175955) (lf 981863889644093456) (lf 3691175955) (lf 3691175955)) (node (lf 55531042086981) (lf 9298239972726016966702) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835915977) (lf 8707773033276978577468) (lf 136904835915977) (lf 136904835915977)) (lf 3244331)) (node (node (lf 8117414157133615939724) (lf 7084369463003828371480) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 59928551710733) (lf 9298239982621621616704) (lf 59928551710733) (lf 59928551710733)) (lf 16175177961) (lf 3514795))) (node (node (node (lf 83572548509830) (lf 1116999920173121560) (lf 83572548509830) (lf 83572548509830)) (node (lf 96218677297294) (lf 9298023790048298139676) (lf 96218677297294) (lf 96218677297294)) (node (lf 1098999269653250196) (lf 111060070252556) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980599003)) (node (node (lf 10805715085) (lf 1135014321366990912) (lf 10805715085) (lf 10805715085)) (node (lf 138001260109995) (lf 136347495530536) (lf 138001260109995) (lf 138001260109995)) (node (lf 193522637176864) (lf 120958225186866) (lf 193522637176864) (lf 193522637176864)) (lf 17249018097)) (node (node (lf 10330320810210796666888) (lf 9297996761853464100880) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 118211393167559) (lf 9298276005921082507318) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 8117513256112264724548) (lf 16040943819) (lf 16040943819)) (lf 3391803)) (node (node (lf 1318945) (lf 7822284261949826400280) (lf 1318945) (lf 1318945)) (node (lf 16040714443) (lf 1135043453861691468) (lf 16040714443) (lf 16040714443)) (lf 16846315699) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 9298113859841822457880) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 103363220307976) (lf 50033618214931) (lf 50033618214931)) (lf 139104933028053)) (node (node (lf 13624500363) (lf 109964249595944) (lf 13624500363) (lf 13624500363)) (node (lf 12685041813) (lf 819750793317302312) (lf 12685041813) (lf 12685041813)) (node (lf 121510733439179) (lf 108861583835156) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245757)) (node (node (lf 15944596496403) (lf 1117024662070427760) (lf 15944596496403) (lf 15944596496403)) (node (lf 1581245) (lf 8855256906177794457646) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 115462277578826) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 12550627475) (lf 7379400274593406222360) (lf 12550627475) (lf 12550627475)) (node (lf 13490512009) (lf 900825483691229248) (lf 13490512009) (lf 13490512009)) (node (lf 7584211047) (lf 127556905664586) (lf 7584211047) (lf 7584211047)) (lf 3457353))) (node (node (node (lf 4765048839) (lf 878307490117713936) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 954848888546983964) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 127552476479496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577880247)) (node (node (lf 1171471) (lf 954870335063883822) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 1116992771199516712) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294605) (lf 8707854076080038838292) (lf 51133398294605) (lf 51133398294605)) (lf 9335178535360133824700)) (node (node (lf 117108525670547) (lf 6862891436130552741904) (lf 117108525670547) (lf 117108525670547)) (node (lf 17181450400) (lf 7822320302841473335342) (lf 17181450400) (lf 17181450400)) (node (lf 1908841) (lf 129757942218856) (lf 1908841) (lf 1908841)) (lf 3490077)) (node (node (lf 103914386186389) (lf 1116976278524985368) (lf 103914386186389) (lf 103914386186389)) (node (lf 129206509461643) (lf 9150512907644345892928) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 134156257230956) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424599))) (node (node (node (lf 40133315338245) (lf 900827138058944536) (lf 40133315338245) (lf 40133315338245)) (node (lf 15906201741) (lf 837755297698627612) (lf 15906201741) (lf 15906201741)) (node (lf 121510330785941) (lf 134149814779916) (lf 121510330785941) (lf 121510330785941)) (lf 136905708437736)) (node (node (lf 1187857) (lf 105558217089088) (lf 1187857) (lf 1187857)) (node (lf 1405158271735889944) (lf 1116998268757737512) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 121510733455517) (lf 115460130095146) (lf 121510733455517) (lf 121510733455517)) (lf 8658067577)) (node (node (lf 10268893319) (lf 7084333429808762830864) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115941660810297348) (lf 864791189114060854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355080093896) (lf 129754989428796) (lf 136355080093896) (lf 136355080093896)) (lf 3359023)) (node (node (lf 270351) (lf 8855256894083166552088) (lf 270351) (lf 270351)) (node (lf 59929625468941) (lf 1135017065582264392) (lf 59929625468941) (lf 59929625468941)) (lf 1990771) (lf 3228003))) (node (node (node (lf 109961364504713) (lf 107212853018652) (lf 109961364504713) (lf 109961364504713)) (node (lf 1071952929991475342) (lf 9298059818845317169180) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1540278906820018198) (lf 9002920912068589207564) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16846250203)) (node (node (lf 3422724115) (lf 117660831105100) (lf 3422724115) (lf 3422724115)) (node (lf 1126003273486385306) (lf 1117005965339246632) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 876647) (lf 111063291478076) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 720660063086346376) (lf 8855301925681393827856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 118210990497927) (lf 7822284280641524072506) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 134153572876356) (lf 15772246187) (lf 15772246187)) (lf 3375425)) (node (node (lf 270365) (lf 9150449835259330035736) (lf 270365) (lf 270365)) (node (lf 1071970524325265550) (lf 9150666041026793046100) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 68727597867123) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 9150566928849641881624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410953392339) (lf 120955406614536) (lf 120410953392339) (lf 120410953392339)) (lf 1135043461982863572)) (node (node (lf 42332338626571) (lf 113262784528424) (lf 42332338626571) (lf 42332338626571)) (node (lf 16443138197) (lf 95662612267048) (lf 16443138197) (lf 16443138197)) (node (lf 121510733373595) (lf 129752305074196) (lf 121510733373595) (lf 121510733373595)) (lf 141304224719085)) (node (node (lf 46730922074117) (lf 6420151563962208682000) (lf 46730922074117) (lf 46730922074117)) (node (lf 16980123837) (lf 7600896323561772761134) (lf 16980123837) (lf 16980123837)) (node (lf 7449927751) (lf 134153975529546) (lf 7449927751) (lf 7449927751)) (lf 3326221)) (node (node (lf 14698373275) (lf 9150287705672744402968) (lf 14698373275) (lf 14698373275)) (node (lf 128106595131529) (lf 8855337980866691924032) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960495) (lf 8707908148962381332554) (lf 7449960495) (lf 7449960495)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 981891930814890000) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 1134992876326158364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995624981) (lf 7305577262904345001996) (lf 51132995624981) (lf 51132995624981)) (lf 9150697582724241866934)) (node (node (lf 5301739535) (lf 107214598144054) (lf 5301739535) (lf 5301739535)) (node (lf 135252212498582) (lf 102259682132008) (lf 135252212498582) (lf 135252212498582)) (node (lf 68725718605853) (lf 115459861659686) (lf 68725718605853) (lf 68725718605853)) (lf 1007735)) (node (node (lf 14295441557) (lf 783705503087001616) (lf 14295441557) (lf 14295441557)) (node (lf 614467) (lf 1116988373153185838) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 127555295051826) (lf 66528037642281) (lf 66528037642281)) (lf 3522847)) (node (node (lf 103914654638229) (lf 783709903146827800) (lf 103914654638229) (lf 103914654638229)) (node (lf 1053955576127045770) (lf 9150539929242110165056) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1657386792662171752) (lf 3473755))) (node (node (node (lf 40134926082057) (lf 927848735823216664) (lf 40134926082057) (lf 40134926082057)) (node (lf 129754989936780) (lf 7379562406379015110684) (lf 129754989936780) (lf 129754989936780)) (node (lf 134705007206597) (lf 9002857861673805905932) (lf 134705007206597) (lf 134705007206597)) (lf 8389615707)) (node (node (lf 1224996691971784716) (lf 963877535526600768) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064487979) (lf 1080973869248479272) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510666338460) (lf 134151828045866) (lf 121510666338460) (lf 121510666338460)) (lf 8658034801)) (node (node (lf 14429642899) (lf 9150368766067990708240) (lf 14429642899) (lf 14429642899)) (node (lf 116561655931074) (lf 9298023804341949300790) (lf 116561655931074) (lf 116561655931074)) (node (lf 7315742795) (lf 108864805060676) (lf 7315742795) (lf 7315742795)) (lf 3195187)) (node (node (lf 1288047087359016974) (lf 837753098675372056) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 12249124504285601103884) (lf 9150566955237920948296) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7718199347) (lf 3211625))) (node (node (node (lf 2885787659) (lf 900827138327379996) (lf 2885787659) (lf 2885787659)) (node (lf 11289668611578869858322) (lf 1116978477548535836) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804116164807) (lf 129751768203276) (lf 135804116164807) (lf 135804116164807)) (lf 2072701)) (node (node (lf 5570453523) (lf 954876383787122766) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 1117009263874179112) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 127555966140476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227907)) (node (node (lf 87971199090824) (lf 954842291477512208) (lf 87971199090824) (lf 87971199090824)) (node (lf 8486466154191170060422) (lf 9150485882748046737466) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930661) (lf 9003074065242245660740) (lf 68727060930661) (lf 68727060930661)) (lf 3547567)) (node (node (lf 4362346513) (lf 9150485864056349065240) (lf 4362346513) (lf 4362346513)) (node (lf 16174882961) (lf 9298276025712291807322) (lf 16174882961) (lf 16174882961)) (lf 68727597867093) (lf 3195253))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 981868287690899480) (lf 12953329821) (lf 12953329821)) (node (lf 16107765904) (lf 76974940848136) (lf 16107765904) (lf 16107765904)) (lf 13724936103172250566740)) (node (node (lf 10403029131) (lf 1135014318951071772) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 9150539909450900865052) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 9003074034455920082956) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68726792364093)) (node (node (lf 12013723795) (lf 963886881576763476) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187741) (lf 1135026961187029032) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925315) (lf 1605700) (lf 1925315) (lf 1925315)) (lf 3326211)) (node (node (lf 3959644179) (lf 9150666003643397701648) (lf 3959644179) (lf 3959644179)) (node (lf 57729259986953) (lf 1116994970222952506) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590604) (lf 129755660517446) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3293509))) (node (node (node (lf 1409392645) (lf 878285499884830736) (lf 1409392645) (lf 1409392645)) (node (lf 100067236438150) (lf 783712100156768284) (lf 100067236438150) (lf 100067236438150)) (node (lf 133605361377491) (lf 7453367386077380771848) (lf 133605361377491) (lf 133605361377491)) (lf 7986798647)) (node (node (lf 9887797105876965343236) (lf 131948912074792) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 1135002771930857512) (lf 1499191) (lf 1499191)) (node (lf 1126020867820175514) (lf 7748524305053594992660) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 139104664527069)) (node (node (lf 10182981044251920580612) (lf 7822104113566684741648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091037) (lf 7379562416274619760686) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 1802332) (lf 15638257831) (lf 15638257831)) (lf 3178773)) (node (node (lf 51131384569877) (lf 864774695634141208) (lf 51131384569877) (lf 51131384569877)) (node (lf 58829174317131) (lf 963875879145537600) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194319) (lf 134154512400466) (lf 16175194319) (lf 16175194319)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 107212584583192) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 9150368772665060474908) (lf 12550758539) (lf 12550758539)) (node (lf 51132995510293) (lf 103363488743436) (lf 51132995510293) (lf 51132995510293)) (lf 8121131113)) (node (node (lf 13892722831) (lf 107214866579514) (lf 13892722831) (lf 13892722831)) (node (lf 3691323417) (lf 900825483422728232) (lf 3691323417) (lf 3691323417)) (node (lf 6241755165) (lf 103365233573926) (lf 6241755165) (lf 6241755165)) (lf 2105591)) (node (node (lf 1677910023) (lf 79169937801232) (lf 1677910023) (lf 1677910023)) (node (lf 1728707) (lf 9150539919346505515054) (lf 1728707) (lf 1728707)) (node (lf 108807751456828358694338600) (lf 108864268189756) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309863)) (node (node (lf 6936696433977169445004) (lf 9150368770466037219352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 42336231399437) (lf 9150566950839874437184) (lf 42336231399437) (lf 42336231399437)) (lf 16175194349) (lf 3440993))) (node (node (node (lf 110510650499207) (lf 1080947480969109528) (lf 110510650499207) (lf 110510650499207)) (node (lf 1360147563759845390) (lf 8043645193033766928412) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 990909030104334484) (lf 8707745985290935238668) (lf 990909030104334484) (lf 990909030104334484)) (lf 8255135803)) (node (node (lf 9731956873) (lf 1116998268757737507) (lf 9731956873) (lf 9731956873)) (node (lf 11585104750433446215706) (lf 117653516156968) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 23623368796) (lf 107764085456946) (lf 23623368796) (lf 23623368796)) (lf 17249050873)) (node (node (lf 1677910025) (lf 837748700628860944) (lf 1677910025) (lf 1677910025)) (node (lf 47834057990151) (lf 1116992771199696950) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 8560199085085080240196) (lf 16846266603) (lf 16846266603)) (lf 3178809)) (node (node (lf 1269903) (lf 7379562404179991855128) (lf 1269903) (lf 1269903)) (node (lf 1504262753983447054) (lf 1135023662652096588) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 16577880275) (lf 3260781)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 864779649611399312) (lf 9150512885654113337368) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 63228026200147) (lf 8707610875103090622472) (lf 63228026200147) (lf 63228026200147)) (lf 139104664576213)) (node (node (lf 13624270987) (lf 105557411561507) (lf 13624270987) (lf 13624270987)) (node (lf 133602945163411) (lf 9150666010240467468316) (lf 133602945163411) (lf 133602945163411)) (node (lf 12765561280206010400794) (lf 97866467393556) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 114852675792886373586534460)) (node (node (lf 14161436819) (lf 1135023667417153620) (lf 14161436819) (lf 14161436819)) (node (lf 12685107357) (lf 7084369475098456277038) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 134153572876356) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 10537361547) (lf 6715317487938654404632) (lf 10537361547) (lf 10537361547)) (node (lf 1477237857281671176) (lf 9150666026733141884986) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 138554573168874) (lf 8560235117180634153034) (lf 138554573168874) (lf 138554573168874)) (lf 3293511))) (node (node (node (lf 1543577607) (lf 878304191582781456) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981531652230) (lf 900805692213231644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8929206034056162730178) (lf 111059801817096) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130775)) (node (node (lf 10537246859) (lf 138546787147816) (lf 10537246859) (lf 10537246859)) (node (lf 7986405399) (lf 100060658843688) (lf 7986405399) (lf 7986405399)) (node (lf 6241869901) (lf 127553281785876) (lf 6241869901) (lf 6241869901)) (lf 9445872513900345131196)) (node (node (lf 10268876947) (lf 9297843639466133225488) (lf 10268876947) (lf 10268876947)) (node (lf 17181450428) (lf 8855301942174068244526) (lf 17181450428) (lf 17181450428)) (node (lf 16577781927) (lf 127558113624156) (lf 16577781927) (lf 16577781927)) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 954846689523728408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385788735498) (lf 1135012667535753280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 134155183489116) (lf 16040911055) (lf 16040911055)) (lf 3162451))) (node (node (node (lf 22541129293831) (lf 864774695634100248) (lf 22541129293831) (lf 22541129293831)) (node (lf 1548459) (lf 819740899189112860) (lf 1548459) (lf 1548459)) (node (lf 12544308438262509764628) (lf 120955675049996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1153058410315284712)) (node (node (lf 13892706439) (lf 1135014320964337722) (lf 13892706439) (lf 13892706439)) (node (lf 8120705065) (lf 963875879145439272) (lf 8120705065) (lf 8120705065)) (node (lf 68725718556701) (lf 107763548586026) (lf 68725718556701) (lf 68725718556701)) (lf 2023663)) (node (node (lf 5838659603) (lf 1080943082922639376) (lf 5838659603) (lf 5838659603)) (node (lf 97926681115943860034904130) (lf 7084387493895012302902) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 136905372803273) (lf 115461338054716) (lf 136905372803273) (lf 136905372803273)) (lf 3260715)) (node (node (lf 8117414155484147122316) (lf 7379517368183718068248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59929625468997) (lf 9298276011418640646208) (lf 59929625468997) (lf 59929625468997)) (lf 17248952557) (lf 3539297))) (node (node (node (lf 900803498022609030) (lf 1135014318682636312) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130853629149350) (lf 900805692481929244) (lf 130853629149350) (lf 130853629149350)) (node (lf 47834326425623) (lf 8117477196528920117260) (lf 47834326425623) (lf 47834326425623)) (lf 16980598971)) (node (node (lf 10805715081) (lf 954873085252239432) (lf 10805715081) (lf 10805715081)) (node (lf 846779546229620890) (lf 138546787221544) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 23623368736) (lf 127555295051826) (lf 23623368736) (lf 23623368736)) (lf 17249018049)) (node (node (lf 84122774184073) (lf 7379562399781945344016) (lf 84122774184073) (lf 84122774184073)) (node (lf 127007486189767) (lf 7379562422871689527354) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 120959433146436) (lf 16040943787) (lf 16040943787)) (lf 3522875)) (node (node (lf 2214830105) (lf 7896071238244798824472) (lf 2214830105) (lf 2214830105)) (node (lf 13893197967) (lf 9150666037728258162766) (lf 13893197967) (lf 13893197967)) (lf 16309182643) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 8855401009271242670104) (lf 1368103) (lf 1368103)) (node (lf 63228026183699) (lf 107761266884616) (lf 63228026183699) (lf 63228026183699)) (lf 16980582645)) (node (node (lf 7453250302387237781643) (lf 5100601379) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443220147) (lf 837765192095219752) (lf 16443220147) (lf 16443220147)) (node (lf 138003542139091) (lf 1212436) (lf 138003542139091) (lf 138003542139091)) (lf 139105067180253)) (node (node (lf 46730922074131) (lf 1135039060579942512) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953559197) (lf 9150404811357684154414) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 1654858) (lf 7852564549) (lf 7852564549)) (lf 3178765)) (node (node (lf 14698111123) (lf 702645109854011416) (lf 14698111123) (lf 14698111123)) (node (lf 128106595147913) (lf 7600959383852160712768) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211023) (lf 129755928952906) (lf 7584211023) (lf 7584211023)) (lf 3162443))) (node (node (node (lf 9597689991) (lf 927848735286345744) (lf 9597689991) (lf 9597689991)) (node (lf 7046766601) (lf 981870486713860124) (lf 7046766601) (lf 7046766601)) (node (lf 1744981) (lf 129751499767816) (lf 1744981) (lf 1744981)) (lf 16577781975)) (node (node (lf 1140973579) (lf 864791188308672547) (lf 1140973579) (lf 1140973579)) (node (lf 100617260679318) (lf 1135007169977434152) (lf 100617260679318) (lf 100617260679318)) (node (lf 51133398294557) (lf 97867675353126) (lf 51133398294557) (lf 51133398294557)) (lf 9445872510601273245884)) (node (node (lf 14295408787) (lf 7084252365015470014480) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 9150485876150976970798) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 134155988795496) (lf 62129454243881) (lf 62129454243881)) (lf 3522845)) (node (node (lf 121506572230805) (lf 1134990677302902808) (lf 121506572230805) (lf 121506572230805)) (node (lf 129207314768011) (lf 9298086860234290741312) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974385) (lf 9003056064037875679324) (lf 1974385) (lf 1974385)) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 83567984271384) (lf 22541666230281) (lf 22541666230281)) (node (lf 1548429) (lf 7822257242551085383708) (lf 1548429) (lf 1548429)) (node (lf 134704470319301) (lf 9002812825677532119052) (lf 134704470319301) (lf 134704470319301)) (lf 140754200477928)) (node (node (lf 9346855575561) (lf 107215269232704) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405189058061467672) (lf 1135012667535654952) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 139103053766813) (lf 1392682) (lf 139103053766813) (lf 139103053766813)) (lf 8658067569)) (node (node (lf 12282175639) (lf 7379481334988652527632) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115943859833552900) (lf 7822284278442500816950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355549880520) (lf 134153036005436) (lf 136355549880520) (lf 136355549880520)) (lf 3506479)) (node (node (lf 221207) (lf 9150404799263056248856) (lf 221207) (lf 221207)) (node (lf 12249124504285601153092) (lf 9150512912042392404040) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8255348851) (lf 3309923))) (node (node (node (lf 1138699) (lf 864776894657355804) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 954848888547278876) (lf 1466419) (lf 1466419)) (node (lf 1540295949585891350) (lf 115458116829196) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16846250171)) (node (node (lf 5570207763) (lf 119859854393420) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 963886874261880872) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 115461338054716) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 87971199107220) (lf 9150449830861283524624) (lf 87971199107220) (lf 87971199107220)) (node (lf 8486466157489772093634) (lf 8855301948771138011194) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9224444023324234301610) (lf 8560280149878373056580) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408193)) (node (node (lf 2214797329) (lf 9298023787849274884120) (lf 2214797329) (lf 2214797329)) (node (lf 16174932169) (lf 9298239993616737894484) (lf 16174932169) (lf 16174932169)) (lf 66528306159701) (lf 3506545)))) (node (node (node (node (lf 106662426919046) (lf 3506559) (lf 106662426919046) (lf 106662426919046)) (node (lf 100617059360903) (lf 9298140881439586730008) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 127552476479496) (lf 133605092925651) (lf 133605092925651)) (lf 2023543)) (node (node (lf 15944059559941) (lf 116561319460904) (lf 15944059559941) (lf 15944059559941)) (node (lf 1548437) (lf 927837185984806952) (lf 1548437) (lf 1548437)) (node (lf 138003407855819) (lf 134150351650836) (lf 138003407855819) (lf 138003407855819)) (lf 141304224719069)) (node (node (lf 46731190509573) (lf 6715299469142098378768) (lf 46731190509573) (lf 46731190509573)) (node (lf 139101174472861) (lf 7822257252446690033710) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 1720402) (lf 6912794663) (lf 6912794663)) (lf 3375377)) (node (node (lf 8043618171440365453450) (lf 9297861658262689251352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638012041) (lf 9150485886046581620800) (lf 15638012041) (lf 15638012041)) (node (lf 7449927727) (lf 9003074068540780544074) (lf 7449927727) (lf 7449927727)) (lf 3375437))) (node (node (node (lf 11208351879) (lf 1080971122617221136) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 7084333436405832597532) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135158341) (lf 81373255860236) (lf 64327135158341) (lf 64327135158341)) (lf 2039929)) (node (node (lf 5301985295) (lf 954870335600754742) (lf 5301985295) (lf 5301985295)) (node (lf 1107986125593821334) (lf 954865381221548072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820749) (lf 1359910) (lf 6241820749) (lf 6241820749)) (lf 1007727)) (node (node (lf 14295474325) (lf 819734300642836496) (lf 14295474325) (lf 14295474325)) (node (lf 680003) (lf 1135002771931103278) (lf 680003) (lf 680003)) (node (lf 62129453998121) (lf 7453367414664683094076) (lf 62129453998121) (lf 62129453998121)) (lf 3162407)) (node (node (lf 121506840682645) (lf 7600842268271616311320) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173196812426) (lf 9298113881832055013440) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1657395039200723052) (lf 3490139))) (node (node (node (lf 79791760533807327459983364) (lf 954846689523687448) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 864776895462899740) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 7453367388276404027404) (lf 121510330671253) (lf 121510330671253)) (lf 8389615675)) (node (node (lf 1224996691971784712) (lf 981891934036115520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33539064422427) (lf 1117002666804314152) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135028616763703452) (lf 103365502009386) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1056889)) (node (node (lf 12282159239) (lf 9297942718657935556624) (lf 12282159239) (lf 12282159239)) (node (lf 14228693186) (lf 900819986133090358) (lf 14228693186) (lf 14228693186)) (node (lf 7315742763) (lf 8117459212916736180292) (lf 7315742763) (lf 7315742763)) (lf 3227955)) (node (node (lf 1319067) (lf 7822257240352062128152) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 9150666034429723279432) (lf 1695823) (lf 1695823)) (lf 16577896691) (lf 3260777))) (node (node (node (lf 5033271307) (lf 107212853313564) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357227327522) (lf 1134992876326453276) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135254360342726) (lf 134149814779916) (lf 135254360342726) (lf 135254360342726)) (lf 70926889361469)) (node (node (lf 10134659219) (lf 963883583041880142) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311901) (lf 1135023662652096552) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 129754989428796) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 1269787) (lf 1116971880478769168) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 9298059835337991585850) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722662989) (lf 115462009143366) (lf 62129722662989) (lf 62129722662989)) (lf 3178821)) (node (node (lf 270353) (lf 9298059816646293913624) (lf 270353) (lf 270353)) (node (lf 16107815112) (lf 9298276037806919712880) (lf 16107815112) (lf 16107815112)) (lf 66528306045013) (lf 3228021))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 1080947480969445400) (lf 10805780625) (lf 10805780625)) (node (lf 1728595) (lf 8559919828922833928200) (lf 1728595) (lf 1728595)) (lf 139104933028083)) (node (node (lf 11476770955) (lf 107214061027368) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 9298113862040845713436) (lf 16308953267) (lf 16308953267)) (node (lf 1794139) (lf 91269397528596) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419804)) (node (node (lf 14161207443) (lf 981901280086278228) (lf 14161207443) (lf 14161207443)) (node (lf 1548475) (lf 1117024657037197352) (lf 1548475) (lf 1548475)) (node (lf 1990851) (lf 120959433146436) (lf 1990851) (lf 1990851)) (lf 3482023)) (node (node (lf 6107127827) (lf 9298275985030361579536) (lf 6107127827) (lf 6107127827)) (node (lf 57729259970569) (lf 1135009369000869946) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177963) (lf 134153707094086) (lf 16175177963) (lf 16175177963)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 878287698908119056) (lf 4630618117) (lf 4630618117)) (node (lf 126456052433063) (lf 819740897712603164) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410953375891) (lf 107761266884616) (lf 120410953375891) (lf 120410953375891)) (lf 7986667575)) (node (node (lf 9887797112474035109892) (lf 131954482479144) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3691405351) (lf 837769590141796392) (lf 3691405351) (lf 3691405351)) (node (lf 1126020317460381850) (lf 111060607123476) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 139104664395965)) (node (node (lf 10182981046450943836164) (lf 8043465042451602014224) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 864786791067549742) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1900648) (lf 16040911047) (lf 16040911047)) (lf 3195157)) (node (node (lf 51131384569869) (lf 900803493189976088) (lf 51131384569869) (lf 51131384569869)) (node (lf 50032947060747) (lf 981890277923455040) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194287) (lf 8560280157574954451026) (lf 16175194287) (lf 16175194287)) (lf 3440975))) (node (node (node (lf 7305658333200028598407) (lf 783709901133471768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 9297942725255005323292) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045589) (lf 107761535320076) (lf 64327672045589) (lf 64327672045589)) (lf 13872528070710259515496)) (node (node (lf 11745222795) (lf 927848738104918074) (lf 11745222795) (lf 11745222795)) (node (lf 8120623145) (lf 105558217064488) (lf 8120623145) (lf 8120623145)) (node (lf 8389369885) (lf 120957419880486) (lf 8389369885) (lf 8389369885)) (lf 2105583)) (node (node (lf 3691192343) (lf 927820693310341136) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 9298113871936450363438) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 111063291478076) (lf 136905372803303) (lf 136905372803303)) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 9297942723055982067736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59929625469003) (lf 9298140903429819285568) (lf 59929625469003) (lf 59929625469003)) (lf 16175194345) (lf 3473761))) (node (node (node (lf 110511187370119) (lf 1080947480969371672) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218744414351) (lf 8855301932278463594524) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098995421161226388) (lf 9002893890470824935436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980599027)) (node (node (lf 88520417976457) (lf 1116998268757762112) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104749883086422042) (lf 119852807847976) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 23623073824) (lf 115460666966066) (lf 23623073824) (lf 23623073824)) (lf 17249050865)) (node (node (lf 1677893641) (lf 8855274904083629555728) (lf 1677893641) (lf 1677893641)) (node (lf 98531217785703672605851654) (lf 9150539923744552026166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 9002920942854914785348) (lf 15906726091) (lf 15906726091)) (lf 3211577)) (node (node (lf 1237135) (lf 864774696439644184) (lf 1237135) (lf 1237135)) (node (lf 12322920480632667160590) (lf 1117012562409111628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16577880243) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 8855392002071987912728) (lf 319523) (lf 319523)) (node (lf 50033483997203) (lf 93467615510536) (lf 50033483997203) (lf 50033483997203)) (lf 16980549875)) (node (node (lf 11476885643) (lf 105557613084712) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322962) (lf 9298239962830412316700) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12765696388745191374874) (lf 103364025614356) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139105067245805)) (node (node (lf 7748434236364146507923) (lf 981902379597906006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 819750794793762862) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 1622086) (lf 7047258181) (lf 7047258181)) (lf 3227913)) (node (node (lf 12550643867) (lf 6862891440528599253016) (lf 12550643867) (lf 12550643867)) (node (lf 13490512069) (lf 9298239979323086733370) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 8707809069770579001418) (lf 1957999) (lf 1957999)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 864770297587589136) (lf 2617319431) (lf 2617319431)) (node (lf 2751782921) (lf 85767007567900) (lf 2751782921) (lf 2751782921)) (node (lf 8929188018558074372242) (lf 8707773004689676255240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16712130743)) (node (node (lf 10537279629) (lf 138551552344104) (lf 10537279629) (lf 10537279629)) (node (lf 100617327796375) (lf 954863182198259752) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 129752305074196) (lf 8389369947) (lf 8389369947)) (lf 9445872513900345000124)) (node (node (lf 117108257235091) (lf 702640709391581200) (lf 117108257235091) (lf 117108257235091)) (node (lf 140750441906336) (lf 9150449847353957941294) (lf 140750441906336) (lf 140750441906336)) (node (lf 15503777959) (lf 129757136912476) (lf 15503777959) (lf 15503777959)) (lf 3375389)) (node (node (lf 85837127663781805736230924) (lf 981868287690604568) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 7822347334334842257472) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 129757942218856) (lf 16040911023) (lf 16040911023)) (lf 3424597))) (node (node (node (lf 13745036271621) (lf 864774695835664408) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400973) (lf 9150404801462079504412) (lf 1400973) (lf 1400973)) (node (lf 121510330785989) (lf 127552744914956) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315284712)) (node (node (lf 13892968591) (lf 900827140743299136) (lf 13892968591) (lf 13892968591)) (node (lf 8120705049) (lf 981890277923356712) (lf 8120705049) (lf 8120705049)) (node (lf 68725718491165) (lf 108863060230186) (lf 68725718491165) (lf 68725718491165)) (lf 140754267586798)) (node (node (lf 5838921751) (lf 1116971880478474256) (lf 5838921751) (lf 5838921751)) (node (lf 97926090784102505085681668) (lf 9150422830154240180278) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355549880550) (lf 120958896275516) (lf 136355549880550) (lf 136355549880550)) (lf 3309867)) (node (node (lf 8117414157133615890572) (lf 819738700165857304) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 51132458639373) (lf 954873077803089992) (lf 51132458639373) (lf 51132458639373)) (lf 17248952553) (lf 3162467))) (node (node (node (lf 109960827576454) (lf 85764591607836) (lf 109960827576454) (lf 109960827576454)) (node (lf 130853629149326) (lf 8043681221830785957916) (lf 130853629149326) (lf 130853629149326)) (node (lf 65426780905495) (lf 8560199054298754662412) (lf 65426780905495) (lf 65426780905495)) (lf 16846315739)) (node (node (lf 720655664502898824) (lf 113262784528460) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1126003273486450858) (lf 954876376337989672) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 876645) (lf 107764756545596) (lf 876645) (lf 876645)) (lf 17248952513)) (node (node (lf 88520954912905) (lf 864770298393133072) (lf 88520954912905) (lf 88520954912905)) (node (lf 113812943986823) (lf 864793388137316410) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 127556503011396) (lf 16846250187) (lf 16846250187)) (lf 3277117)) (node (node (lf 2214830097) (lf 8043645190834743672856) (lf 2214830097) (lf 2214830097)) (node (lf 16040714439) (lf 9150566961834990714964) (lf 16040714439) (lf 16040714439)) (lf 9224480056519836713138) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 9150548914451132366872) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438002440724053245970) (lf 111059801817096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712114389)) (node (node (lf 1155085) (lf 5100822568) (lf 1155085) (lf 1155085)) (node (lf 1466517) (lf 864786790262095912) (lf 1466517) (lf 1466517)) (node (lf 121510733439131) (lf 120956211920916) (lf 121510733439131) (lf 121510733439131)) (lf 139105067180221)) (node (node (lf 46731190509587) (lf 5756068777307456864272) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980123837) (lf 7084387489496965791790) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 120959835799626) (lf 7047274567) (lf 7047274567)) (lf 3244301)) (node (node (lf 12550627467) (lf 7822122132363240767512) (lf 12550627467) (lf 12550627467)) (node (lf 15638012101) (lf 7822320312737077985344) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 134153975529546) (lf 7584210991) (lf 7584210991)) (lf 3244363))) (node (node (node (lf 10134560903) (lf 954870333050617872) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 1080949679992406044) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 8707908112678497615880) (lf 51132995625029) (lf 51132995625029)) (lf 16577781943)) (node (node (lf 1140973575) (lf 864791188510081078) (lf 1140973575) (lf 1140973575)) (node (lf 135252212596902) (lf 864793387331960872) (lf 135252212596902) (lf 135252212596902)) (node (lf 68725718605901) (lf 103365233573926) (lf 68725718605901) (lf 68725718605901)) (lf 1056891)) (node (node (lf 10537345173) (lf 9150287701274697891856) (lf 10537345173) (lf 10537345173)) (node (lf 565315) (lf 981880382318805038) (lf 565315) (lf 565315)) (node (lf 62129454227497) (lf 134156257230956) (lf 62129454227497) (lf 62129454227497)) (lf 3359007)) (node (node (lf 121506572230797) (lf 6715398552731947221016) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173398212802) (lf 8043735284817523802176) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 62129856946281) (lf 3391835))) (node (node (node (lf 40133852274697) (lf 83567984533528) (lf 40133852274697) (lf 40133852274697)) (node (lf 1941693) (lf 8855274910680699322396) (lf 1941693) (lf 1941693)) (node (lf 117112149942421) (lf 103363488743436) (lf 117112149942421) (lf 117112149942421)) (lf 140754200461544)) (node (node (lf 10035172900632860393480) (lf 927848738507571264) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1405189058732556312) (lf 109956263641128) (lf 1405189058732556312) (lf 1405189058732556312)) (node (lf 139103053717661) (lf 120957688315946) (lf 139103053717661) (lf 139103053717661)) (lf 1056893)) (node (node (lf 14429659287) (lf 783705505100316688) (lf 14429659287) (lf 14429659287)) (node (lf 116561655931074) (lf 8855301946572114755638) (lf 116561655931074) (lf 116561655931074)) (node (lf 1925227) (lf 8707854098070271393852) (lf 1925227) (lf 1925227)) (lf 3522863)) (node (node (lf 221199) (lf 9297978751853001097240) (lf 221199) (lf 221199)) (node (lf 12249052438445024641036) (lf 8855392028460266979400) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7852679251) (lf 3342691))) (node (node (node (lf 1006739467) (lf 864776894858919964) (lf 1006739467) (lf 1006739467)) (node (lf 63225878470707) (lf 981870486714155036) (lf 63225878470707) (lf 63225878470707)) (node (lf 1540295949585793046) (lf 120955675049996) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 16846119099)) (node (node (lf 3422740499) (lf 136352529055820) (lf 3422740499) (lf 3422740499)) (node (lf 35738222026781) (lf 981901273039798312) (lf 35738222026781) (lf 35738222026781)) (node (lf 843811) (lf 1540156) (lf 843811) (lf 843811)) (lf 3195139)) (node (node (lf 84122707067016) (lf 9298023783451228373008) (lf 84122707067016) (lf 84122707067016)) (node (lf 7896134315035445444742) (lf 9150449853951027707962) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 8707854102468317904964) (lf 1941613) (lf 1941613)) (lf 3506497)) (node (node (lf 4362346521) (lf 7822320290746845429784) (lf 4362346521) (lf 4362346521)) (node (lf 13893181585) (lf 9298276022413756923988) (lf 13893181585) (lf 13893181585)) (lf 68727329415253) (lf 3539313)))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 9150666008041444212760) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211795902611) (lf 129751499767816) (lf 118211795902611) (lf 118211795902611)) (lf 8121147479)) (node (node (lf 42332338626565) (lf 117660831105064) (lf 42332338626565) (lf 42332338626565)) (node (lf 2007229) (lf 954858784151683112) (lf 2007229) (lf 2007229)) (node (lf 1126020867820241098) (lf 103364025614356) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 141304224653533)) (node (node (lf 10182728842672787832836) (lf 6862873421732043227152) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548445) (lf 8855274920576303972398) (lf 1548445) (lf 1548445)) (node (lf 16040927463) (lf 120960372670546) (lf 16040927463) (lf 16040927463)) (lf 3457297)) (node (node (lf 1286173) (lf 783709901133512728) (lf 1286173) (lf 1286173)) (node (lf 1044945627757707400) (lf 9298059838636526469184) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449731119) (lf 120960372670546) (lf 7449731119) (lf 7449731119)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 1116999919636250640) (lf 13355835527) (lf 13355835527)) (node (lf 12550791339) (lf 7600842270470639566876) (lf 12550791339) (lf 12550791339)) (node (lf 46734814781461) (lf 91268860657676) (lf 46734814781461) (lf 46734814781461)) (lf 8121147509)) (node (node (lf 9731956875) (lf 1135014320695902262) (lf 9731956875) (lf 9731956875)) (node (lf 4362526761) (lf 1080966172666970152) (lf 4362526761) (lf 4362526761)) (node (lf 8389369941) (lf 120957419880486) (lf 8389369941) (lf 8389369941)) (lf 974959)) (node (node (lf 954848893111279762) (lf 837748699420753936) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1614019) (lf 9150512897748741242926) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 107764756545596) (lf 66527500509225) (lf 66527500509225)) (lf 3211559)) (node (node (lf 121506840682637) (lf 7822203197156533583896) (lf 121506840682637) (lf 121506840682637)) (node (lf 8634058124478159274122) (lf 8855401031261475225664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1657395039200723048) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 954846689523949592) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1360112928808026126) (lf 7600923335263932383260) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 134705007206549) (lf 107761535320076) (lf 134705007206549) (lf 134705007206549)) (lf 8255332443)) (node (node (lf 1224996691971768328) (lf 1080969471201902627) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 67624059232299) (lf 1135017065582231592) (lf 67624059232299) (lf 67624059232299)) (node (lf 138553297944732) (lf 107763548586026) (lf 138553297944732) (lf 138553297944732)) (lf 1056881)) (node (node (lf 14429642887) (lf 7084369458605781860368) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 7822320307239519846454) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 9002902928456405270596) (lf 7449960491) (lf 7449960491)) (lf 3277107)) (node (node (lf 1319063) (lf 8855274908481676066840) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 981901273039798348) (lf 61028197556295) (lf 61028197556295)) (lf 16846332147) (lf 3309929))) (node (node (node (lf 2885902347) (lf 927848736091652124) (lf 2885902347) (lf 2885902347)) (node (lf 11289920813158002606098) (lf 9150512887853136592924) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211594469526) (lf 8560280119092047478796) (lf 118211594469526) (lf 118211594469526)) (lf 68727329366109)) (node (node (lf 10403094675) (lf 981897981551394894) (lf 10403094675) (lf 10403094675)) (node (lf 1423205656064114716) (lf 1080981565829988392) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1990887) (lf 134153036005436) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 1946378259) (lf 8855391997673941401616) (lf 1946378259) (lf 1946378259)) (node (lf 1646665) (lf 927843783054819386) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 8117513257211776352326) (lf 68727060930637) (lf 68727060930637)) (lf 3195205)) (node (node (lf 532513) (lf 927825091357147160) (lf 532513) (lf 532513)) (node (lf 13826064528) (lf 6124949611188743929864) (lf 13826064528) (lf 13826064528)) (lf 112434676557187077582389332) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p29512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec00f855d0a1608f43a7874b0f7e201438087d30e82003c27d821b0296188c0ed86c102fa19641794e1b8b2e02e4131431d863a386637483309c2f1b7c2754e1584160cc2001c0af015a000c01e801c9c27311c12a8cee9c2337cc37286ce8eb3020411d417b90161d620bbc17703be05ea707c13b08d5383608684329c171c343bf4e0980460d42703c341007e033c1be428d803a375c14682b89c0b02241dc4e0390321d4a700c4eb035237fe3e18dfd90221cc26fcc15702f137ce33486670a1137c604483ba9bdb1bb41994de78cd613543584dcb830612426dbc5970b7d346604483bc9a031354678c325043133663bb87c98f961f22667c66503120b8a64dc6750b421b3a0e7c6130d5d07360e681dd039d313e27d8c4f0b09324e16582c516a50da628e803306d1203610381788e1b20343864c5b81d20e740374c5581d202c232bc66d0d9d194e32b86c50ca5314e37386aa989f1f8440587ce9887156c2c14c3b840205d259bc3510ff716143f6c7810fc720143f146ff8dfe1ffc30147db8c72058415c47a182de05b40f447958a2a00a422483548f1b110407a81268f1718e40b084808f1307cc0ed84e90e6e20643e0475b8f2a202c38a47498c92192c367473f8b4e09c237cc66b094503f61a180fc8d6b010411540fd8ae6024c1dd40538cea0bba003c0ff01fa07a2000c001000e096469440098eb2202c3fc4001801202e40298051009e02ec0698001000d1ace2d883f2800706c40dc80ad03d203f400142198d661b0c35a4003816200740d881b91b6d000601082190002325412a824f067e15dc1ae813d0005157e0aa81708003008c1278ccd0f161d2437c873f00021d6a10cc0210abe08646fa8c988433157c19f835d027a08623b2c7bf0f19157e2bb802304aa093c6f8855f19991d7636085bf102e1d1e40c87ec8deb202c3ca45438dea1e2210cc13b1311001e00f8c4a8003001c000851904310d6e3f987a085af0cfc6f9423990161d1a004c35b0472067c05c805300a2013c05d80d30042002400082d70eb60cfc12c8255049e000c64d8c8b0f160d643a4838f0df21d7464940039a52142c3b28543067e02c41ae808908ba1184698800319b6346c34286f50aba0f1c6fc45438d02142c19f80b106ba022421a845d00061bd432285428007002400187470f2a1e2c6688cd70ab60f1c1d4478b800e000c2ae823a8ecb0cfc004800700060004665855d04760d643a4838f0df233c43aec78b0e791d6e0118021000e000c6488cb904b2093c6858ccd0aba08ec3a387490dea1be43b2878b0eb634043ae82a11a191d9e1e38d068ebb14bc6e782a50eb91d7e0ab81e88ebb191416a45438fb21fe42a142d786b60b5c66c475b8012000439ec51706cd0b5e19f8051009e007c0108c3905420a5c14e8c531886311428685d90c8a0b5c300843506b90b5e003800505ad1c0e2a286fd8df21f6a2a1c54509ea17fa16bc7f90ff61bd437c87590ece0a0417b82d686b702e40298051009e034c059819f004600841ad854304b209546f8855f067e37d4058835d193234cc042808908ba115c2308d191a5a348425083c70d0a122459b8be91b961ad22afc0230042001c00280031a1632442ae823b0e960a8414b86fd1a1a33943ae82db0bb20a021adc023003e00846238c4f067e30e41cb835a85a71bfc3af427b8df21e2a11cc0b900a6014402780bb0472157c28c80090002001c10c87450e061e341b3802304f6093c6668def199d09ee28c80090002001c10c87450e061e341b3873f0df21d6c39e86f50fb21d9466c833f003e008413d8ded187509ee28c829705420a746f38c5b18aa001c00282a705a60bdc13d4de78a1a19142a24cd98046007c623455f8046379c2a1c24f199a37d466c435b86b604ec4d342398172014c02881d3000e000c00082390a32086439e873f0dea1be43ec8749047613bc2ae855f0a86151436d8dfb8b7a1c1e3f887070f8e13b26fcc7e10b0937de1d487990e9d34463ca880b0fc108e611c80b900a2008c00380031bce0964688873f0df21d2411d855d1a1637d46994d11804600840038001043214746888df519ca0a5c6484d119a1237bc6884df199de37d467d4de7803e008c6f344f3901a1cfa11cc0b900a6014405980070006000427982190e7e1be43a4823b0472157416d8df104aa096467e4df1803e3146622825718a113ce10a8007000613cc27a851d04761d2c37e875d1be137d619f839706b137ce230835c9be308dc011801f000e00146f882db050137c66f8825519e209ac67d8391153137c66278c47072e09ac54c4def867e37b61c783588f331c0c3cc4deb90161cf26f4c73d10161d926f3cc47067e0d641cb8c789bcb1d746f1c8050e9537860fc805509d6377e06f8ddd8f8e376e3f9871e9bb3056c0af801c9baf05740ac801c9bab054c0a8801c9ba719ac0c884a29ba302e406e4dcf808a08aa182c3051b9b081419847098b2e1b7c05c81fd09d61f043e387090e0e1ed438f87f10922036c1e585bc9b971b1c6e4c24104dd371e0ef81e303953716100815502f1370e1a1833f1b86352c1e88d3c9b870f2c1e28d429b8306d40de81e89b7f07840f281ca98570e041c38c2a9b7b1b0c12282f29b771b0c6dcc18f05e136de02081e898ef31dc63d83cf1b5531de1e883cd18ed) (ReplayFast.packedGroup 6 0x3b660aa81749daf02ec1f14ed5835a37fc2754ed39cd201ba3fac7c90fe93b46061823f1d9f169c1374ecd8b6209ba765c59f04c9348e2928e42995332a46914ec983ce05e2763c4e91d8b1a2c761c7ff0f853b0675a8ebf9bba037275ec7850e713aee3a8873a9d731c143e04ea1840a0cca734c035006e07a272cc7010e71393e10483329c4304440b84ddf9bbe3ad2704c1db0fad1fde06d85bd0e471c8c3fb4e01802201aa6fbc5151d4137461b584829b9f196c6e54b37817603724eac6d7098e13a2435c7f10b79207e2d3826c903b1db43e6481b8d12144434541d1896a074240cc3431cb1205e1088e4e8e3f12c438f4811866e2cda384c4ad0e11203e0f98e0090171b74274480987963882402c0811bed1fce734886a8f9726844ea47bf866e373a3dec3371c111d662b087588e7b0ce439e41cf8dca073a11ec211047908ee108823a875b0cec1d6477b83f6374210dc20f04350ea619d83a88503084c140427d842609f21a8c33706a10d3619b834c86ab0cdc1aa4417867a105a1b3c33906cd1cde3bd87368ef31dec3bc476d8ef61db23abc77b0ead1c8e3bd872283b71f2c0ed47338f961cca3b8c7cb0f791c863e58720801f1dc4007471b8ee21c6a389c7710e251d8e3b887628e031efc38047198f7e1c623f8c7f30fe11ea63f987a88f271fcc3c947af90121eba3d9c8090f651e4640487908fff204440747b790221eda3cfc8110f3d1dae408876a8fa320643e8470590321c123dac8190f691e8e40c87a28ed320643b447eb8fd61ffa3b7c7eb0edd1e5e40287968e2f201438b47cf90161f3a379c80b0de51eb640587ac8d83207c36047d7903a1b023eac81b0d811f4640b86c089f71f4427d47cf8f9e13ea39dc7d709f51ce63ea84fa83b71ce40ed47378e76076a382c73703b5003e382800e8e031c0400746fb8df6003a37bc6f7001d1bce379800e9d6f117475943ab86760eaa20cc33d0831392e1a28e4a9d6b07f470b4e1d8ac23872702c3431c0938362f68e0c9a330d0c68c4795866e1e526f8c3431be10da619c83689ba713546e9435d86860d721acc33f06b13ace19f835c86af0cfc1ab43bf86860efa1dcc34307710ede1a183b6885b0d142164433868a10ca1bdc34106f50df61a0837c86f30d041bc437586820dd21bbc34106ed0eee1a183ba877b0d0c1de4431868a10c2749c3411d250c76102831c9d631f14396c8090e593abe112822b0a5209ba756c623045614941cf4eab892e07a2394c7bf0e520492754c03d03d13a9e2d385d09d4b08fc1764ea380aa304a750c6011d3f0d4c400c78510013a7610483309d371f4c4004e99807a3a3c1144e9783321be274ac039008a0e7a749c0450a5e0df2748c66d0cce0a3a747c0cb018e00721a9c33706a53a36280801504513a2e3178e8982aa0ae2740cc9719f206846264dbd832e36f24e5c6e3098204644e58dff1d013a1e17b8e84995332a4220843d194532a665484491ad1273674389cd134e0b0455549cd85962732743c9e516a20b14562442f868a10ba742c4c11cfd3a0e061873e9cbb055c72e4e8183e20bdc3d8c18103551cbe0cc80bf03d107460c08e7d08121ed43db881910221cbc3d881ab03a211d239ac77b0e6939fe0ff8e569cfb06243328e7b8812123a73cc20702e139de33682ee991314942a94c3f991233140d08c3e9ceb35bc65684451b5139ce2d185a10a1139c60aa82b49cdf07cc2608e6d8dba13a43238e6b8f8a201e4048806939707cc26084e89343272c73589a505862682735c2cf05922aa24e5c2d1058e0b344e54e699cd2211416788909cd30b4416688509ccf02bc0e64e658a4a153a639c3c307a231ca726c337005204943a08352885f17b421749d59c9a2752731c345067e119a730c18d015a071272fc6e70b161ab272ec63506e2120a72dc6350905348e6868c9d087e348a217c10d085d39661cf83e906f921ae45488e9059621aa72bc6e309d23364194448d830610242464e55868615cc2844e538a0200541154e51807201aa727c55d00f613ec11d87d70ea31dc43a84e4d9c9a0b2c1608ab29c9b2b4c1628b5893ab27544d982bf13e5392e08184309c9339047214e47827e3916009806a9c8700e41154e418a5a14a43674e3f847e0bba13fc21304fd38f6100817097132a145c482f7177538ee1a28103085d38e633682f0970b2eac53d82f7170938de1a2842e939b273415f89e49c6b162428447df8fbe1c463df87109c670aec0aa815d00e138c629282268ea7082418b832e8e8f1d1c3a94e2f81720992716c66d05e538ae102832a9c5309b42d7c5af0b5614221a7c337069d3206108807b047931c61cf83ef06f931966328d6f070a356a632c3870706360a630c1671879317662e8c6518c20f0c6404c6598ba31c41e08c6498e30f1c62ecc7118da0f3462e4e278d921b0c32a4e258daa1a22711c157090137de19d85611bee3872710c3c9078a35da70fc1dd03c605ca70ec211010208f26e7c51306a91e163df8784999f07740f181788fa71efc394474b85a218023a0c7870e571dc4395473189fa13fc33c471f85ee07c40c487c10f86206440887690e62333c0d5827502220a8a311c52f1b9d052e0fe86df0b2e02e416c87c10f8e20643f987370ea6205c38f87f11c36099406d80dd0b7a16fc11b8519005e)) (q (ReplayFast.packedGroup 6 0x3d42eb8e58a0c71b7c75a90618fea16fa82fc7170df541763f587dca0b7071426d4e0d868a383282cc03b06ed1a3636b868ca0af2a1c2578a80a0ab19dc0cd82f2a0a70bf417d89d89e2f1b6432d8f169e67156c2c1c5130b0531267998c489dd301147745051861638e2827c6eb0ca9195e3738656a09b148c1bc504b8cd6127a824c48917bd411e2b383baa08b15cc1de40f9867a03e403c86f2a08713640c884e2a0830644253503b80fa156c81d503f8a2e0e1401883669f0f14647c3503d8a2e0e142a2503b87960ea281cc72b024940de1e883509f7718e47dd5035848a065c1764f5583e23d52819c3c30ab61612818c00d050140be281861aa05b005c058458386aa1fb42c1502b85f62d32300c43d0c0140a63228600a04f01f41d447198e9e1c647fc50258bc238da811c7650e71408627e858ca03f0c842c6501d8c36406e281858c96cf0afc5b350198ace37c280bc03100c14056043824aa0270f0c62150118ae6024c1254f6f9ede1512384c1890cca1c22807c91d05862482806c52f008a08b2805c54d0c9940262b38d18a00f0044058500580760dea801c07d014d40062f0861a9fff0e6c1ab4ffd88b63aca7fdc10d0bda0a3a3e9c5670b191d866f282808e9717640798ffb04fe1d840bd87d30ff21d2c0924ffb858a0b1c0928e9b0c013fe603d80a69903157464044178bb603ec20b4ff787360d627fac5e11c953fce09d81749fe300e41124fef8b2e16f27f6c65d0fa11c8637081fb0e4117ae21484848bcf17ac2f34feb8cba1a2a6e4c01d1d1e37227f4c60d0b5d3f9e379872502493cfe05e8f3e9fcb0f446514fe38d8a1b342e84fe18c3e052423b4f8183fa02ec7c084ec9fbf08241954e0b9c160d3a7eec19b0cee128a761c6d71d853f6e05f80c100393f660c6818b1faf018c00e42e3830219741714fd5861e38b27e9c63705793f4636b84af09d53f3e3718fca9f9b07f47a94fcb83fa13b27e4c4c703591cd626787349f8f15fc4d4473585f61cd27e2c3131c29207640e84e89f87375c00e828505713f066ec848298bb1144253480998ba202463b8d609f7f00e40384fbd8bf639b27ddc16109093ee610583130655042e0c581c4820f042c08381e89e8b108c26f4c7b9b2a3d1463d4fb7898613142568a8a9f6b0e640384fb39f66130c26389949f67282c262899c9f6304f40e24faf98ee35b27d6ce8902aa0a4c0ba4fab873a15527d4c4c3098a12f45434fa784160c4c1984fa5862e38627d1c18f061207127d0c18f03d13e7e0c782f29f3b19c433a85089f3712fc73f476b8ed61dd27a3c3111e8d3b760ff8edc9de71994779486b899e15fc36a81f313aa21ac7634f9983de1b540508f209f2f02840f789d51f2b377406d4f4f831e3d3a7c9c23f05e53e46065821d04e13e3e097801c9f1b07f47c5cf0f01b9106e20d84809f13052475c84ec9f0f00bc10d4f798b623de27c2c65b0d153e0e26384c314f53e061f181c78f521f1a099c18b0266071a7bfc16109053b0e2748ec30d112cfe05d80b9167d3b1e36b8ec69efb3a3c1384f7b868a0d0c2504f79819e09c2789cf130f4d1eae39b87aa9eef06540f447358302197439a81ac90d71f1c35e886a9eeb015475f4f7382ae37427b8c7690e0a0b8c0a0827505713dbe37e84fa9edb06141714f1986063c627b5c23f1d9b033c7664f698e361e1a7b3c23d005e1c043a74f658cea091c1794f639cd200727b0ce6900d53d7e76184e89ebb1ecc3e24f5b823206a27acc7b70f853d5e02a80dc9eab0ca40d687338e661dda7a9c0bb01b53c862bf87f69e333c8411f833103ba078478c4f518d96205270ac6ef1c293d3e11f8e2c85cb06041724f4d8316063400e4f4b82ae120a172c2fb05c938661058e189e93085415d47a58f6e1e927a3c18f1c59313636286c90d6131266268c47078231227a2c3c51a153d0e31886ce9e830e8c79fc59f07c53cf633882f10bcf179c3674f3b840a3ce637783309e6f1b1c1384f1b831e3c6a79ac027014d3cce79983cf0792340a799cd07078a345a798c67505e53cbe10081789e5b15dc12d47f78172165c3fb4f2b847e20540f28e2c9e530bf436c83289e4f07bc4ea862585f61892792c0b901b53c8e36b84ea9e4308fc36186c705e6079440a4f1f8f8e1fc46ed87c11c0602e42cb8db71c5e08cc06e4f1d846e386a78dc23f1e33205436582f285cb19741724f1786521a2c3ff87748f271e4c3e34f1582560072789c7b308ed3c4602b80df1e1f37742764f0d9c061c72785c66507461242784c2430ae93c1e6eb82ba9e0b108c37c4f03817a0f92780c677094d3bfe055801c9dfb129c252841b09c5206e31387e1829e11da312c65d0302131c36b81f30f821f0c3b48dfd0ffe0b9417181ab035a1a2c344881b00f615742ec80f30142160c3f0823902f61f3c11d827f0c4a16743e84efb840e03ba76bc5951dad3be605c872186521c8406d4ef78186205611f826e8ee315fc36a84cf0306196c1d1868b0ee2124239ac68b0e6a205277ac1890cca0b92779c18909213bc60aa82ba9ddf00e41144eed8a4a08a2775c19109493ba6297837a9dcf060c25d88138cb612423b8c77110253b960cd86770949170608c81aa8b77170435c85ba9dc707c4770c6e106511c8639087769dbf030c1374edd8dc60ca276dc0c31d9d) (ReplayFast.packedGroup 6 0x31f41e58d969dab02842628ed4a33300cc10d5161894a45841cf48b5916a18945a64f719ee21f028cbc13d0399170626685c0926724cc49a82fb12c546562bf8feaa327149c2d9493385f20bf449951918ac616328c7c30705e544060fe9100a31b12bc532518b83fe13b28c4c6cb0d8e096412a86aca30f1ffc3434c83990613aa8c2c6cb22ae39ca8c1cdd502f146061b58f7ea2ff0434218517d8d961b34183914d85064534178500fa2fa403c16782c912bd45f64ba892b058225828bdc6d7214945e6593857f166145de1b78046a2eb0a1c2f75173863e04c40e2507f830241fa637c3c1079e31ba8b8c307050640d2082c105185d45be186825a8f27091404a438b8f260e2a877c57f21dd41be2588ba694a70be45294f839f062fac7c1906ea2db040c09f4d4798ae351c1e28d3e94a30be45285169a2d2129a8b5c57f1d8d45a6252842309c5459e0608046a2cb007c0108c3ca2c715fc5d54d8183fe07cc0fc8990986335b461883831b01458627184df089e129a84cd09907f9457e10180af01dd43460ef90d0a2bb03040ae8046a2b72f2c53382fb16e9456653584b1178d455e190860f1cbd3f0688f8fc0a297178c8a54c7198e2149c1cf515584b60bc412541af83e606ba898c501226108b636586c70459454e2b583baa2a3021404181e8807f00fc1bc514f898a2b8a116ce41045905c66ea8171003941461419051229b078c15c514ba23a119a8a4c3871809451e00b813ea28b19146d644e9898613a23c4c4b103061e226dcc4c5101d0c26184828b1b71450e8a18fbb068216ba8a1c3450b5d450636386cd201544f61b0913d09d944fe28f8550a27b071c78141d185ee07420b8c12d02e144ee27f85030b6544e615c82b702ba08a289bc1dd066144d609b8176a267185432851318a0a16ca897c18f061244b614182f0a2570d1c1cf512985221ab2849c51f0a9d16b62d69092a24f17c4233512585160bc2891c4c10232139c758ceb102d5448609d8176a23f0d141a0847ca23b0d142f68508a2370a1c15c511982aa203288bc2871d1144563328189091d388e1be839e883b10747114fe5995e3f9461e5113883a1e2a885c6d7221544462fd8688a21f07cc49a510d8d8e393a885c4c309c941fe83f84e6a1ef120c87b847ca213071c7a047a59e161e947a04f13817a053c1b086271e251a3626181f90d19441e264910586920f6a881c4d51dd5417e82f80a6a2031b7427650ff850624fa87ec2830fb543ee1e58c349ebf0c5479d468d9ebe1a3287cc14f08e941fe6ff907e9e273c4c1f24d6389660e8c6b150ed83f243b287bc15b086143d614190508e1b1c3437b50f3894a127c0ca8e36a1e31b7c2764c658dbe1392615cc65185543be29c90ed8dbe36742764c2f821207a2604d0ed185e0f1460450ed878630b26cdc19b032610c26bcc1610575320e6ee80d68f6f366c64183c51af11dd63db8774a1d7041c21850e98f6a3c2a0d7c4c713aa37fc0d74e079d26381c13550e7858e2d5a872cad105862ac2871c2d113e143864d88ad105822ac286fc045045130ae6198c2b184d43762d883fca1b71b1c3668654a1b3004403842bd807200dc15e50d78dba43560fc84eca1a73a5411547bd87861ef21b4c7450eca0da23c9c79309d943460f380eea19f1b1c366864ca19b0a5c74450cb8336129a864c39500764132863c39d00e539ae73584eca18b0fbc1fe50c3818609aa6cec7c70fe216e26bdc1dd03ca03ba642cd7b1b3a0f1464250c18406071285fc3eb1be142f601d8378a17703cc83d478388821e0a7c4c1f91f113c460fa8f10851b141c14648118a262042857c631215d40a62869028a10312ac84045ff8a2217fa838c02920e13cce1e18f329f9307cc7e44ef983f63be285cc51f2141425e0f99096a12307f484850838962420a1aac02706a940ce28990329e8302f47a04f1b861a3c6a785c1891e1542de0fd8f249caf07f472b448d896a12327fac6ef06653e1e1198f868bd718c42f542e385f60b8a7a7c30f1e9d3ca60f88f2893ab07cc4ea475984221d6222cc4591fe91d4e3748752a16b01ec859c55d047542c624983bca15f141c6ec801d06e6120a7bfc6391efd42b628f85210d9d42ae18690a9847e4152853c087010609ba852c4eb038e0f92244cd931b5212246d050a380860dda850c5630a11427e2938378a13b00fc0f4509b81760f8284cc0c503d1425e25884e890c7218c2844d3d9a7a0f341e18d489a7b35041e38d3ca12b15cc04984d50779424e2d48508a12302e47ca8eb4a11f02ec2ca83e48937024424d83bca11b1b943264f77840e1cbc7bb8fd6a1171bb47275089895a3ad2843c6170ca542162ca9062a107060c83f50819cfa3d6427341ab83e606aa83fc1f3035941f62278eb2a0f7176413f507989120f2453b5077895e282a83ac5e1086541ce11f8fd498ab021c62a5071887e0d52393c70d0e4d412621b83c12091377e0fe8ddea0df12b45fd45ff8cfe17fa7b4cf6906a1105637984150f9d3e362588a7a8f571eac1f14e9b81763e323eac7f50b791e5e32388070fa91e36019851d06cd1e0e2eb8e9b0f191bee37d879720751bfe37f878286ab0f141aa506d87320d62835c503086540e681c8786877f024c2b983bea0d31ae42754e9b9d36180a833d06109d51d063a08120a0cb))) (q (q (ReplayFast.packedGroup 6 0x44a617c8a28a237410c86084e29f6b068c0d38c8e986f2ae451682f715892dc652f8b7105f62ed2547ca2b15aa0bec55b452985f22a3a0b0c6df0dae2f2a032c52906423ed410386c70d961ab4032816100c60fbc61b861906ae147c8de8fa51f5914a6190816100ca3ed403183ef06b2147c8de8fa50d9a14a47788faca22f081c09b8fd903892b6e1228adaa22707048eb51038cce455a86fc63322353c0e2cf8f02a1bb18cc88b43098ce20c2285fc66b22051076318841c9af318e46bc509f8a5e437a2f5c56b217d10560ad85ea867b0cf420a4c71a36e31c27dac0650642147c8de8fa502c21b347da912900e20af43e54fb580ca05847d2858b0642147c8de86cd07fa16c464e8e330f95147e36586c70a3e3a7c86586ac9f5b47345554c378d961b1c3668e8902aa3eb40ba829b0d592d9661b8b651f6a2eaa5b2c2bf059a2d927dac2c716a53e368e490f09e6700a47994aab95562d865b082c7059a2d425b0cb61057e2e72294c5c50a52437477743ef87de427a74fc5c3227d3a5e30c8eb29c930b2c1668a1080cb01940b0913300d23e9436687cb0fe646a48948c9d056d2b768508add23ea2eaa56ec2cd05a2279a032c16115ba44cc0348fa50d9a019414c914280cb1b1c0b08add0c321a9430780650d9639248f085b11d2d2b762c581612266424c032806906fe3e9433d86cd1f6a2b743e582b7052e3a7a56ec16100ca01a407286c704a21b2c19086af22663e9472482590d9a1fcc56e91131f86078c04a849323413ac60fc8eb09d3f470474f4be79f1a2f9a8fac2cb141147ce0098070970747cc5174a7997522e0c17b8a78a3e72aec17b8ac6a3e315ac1db51af821206728aad1af0b5d3a7e6958c950c0a341274bceb30ac61b2c1c98f7f01ca03b48ba8e97076e412264ec03923c12b6e0cb918e8c0b145401484491d3e1812223c447193a110c6484447888e1114686487b8bb221ea0b0c6cb02c22b6c2d085a70b8a35ec1909185225200648aa51318642397a879c2c3155d3a5e8799047002e38dc74b50c5854205da56dc16115b644c40b090c515b503be06180eea2870adc3e54adba2862b6c89f83fd0d9a230c7d287f3046616c436691e123d616b4020911aa3df07e43ea51eb8a52089a75dcb57058a27c273cc5611d761d623eac6df0fa92b6e0b091eb218a47ac89f83211f4a058436586c70d9a46f456d86ad22520a8473c4adba3d60d6456d51ed952e3cfc56451eba286058489851438642058436586c723d61ab430c8615212646dc8d48eb3228615b412d51eb82c243448998fa515bb1b343e587f322360aec2948e3495572b1456e82c31555269e5628add059e269a862c207213335ec868909895b744fc2bb858f218a30ac56d5131840e03bc05f80c1018644c40b851e9955a0b044d451e7850639da6cec6df1b3a13aa8ecd1d915a139e68688e79180f0ae43e54bff980e08c45ff4cc993522b1c1608aac986f2bac56382c3155930366648c3704623032664c235045e3322894c6cb0d8e0a648944dfba1a220322d9c52707de16ca56dcadb1bf6269a8f2c20721a205ca8c9c1ff03e628aa8bac1071c6d21ee2218df682c321ec1fd8160a14326a457582cf158d05863668fa5231218540b082a105320adc0bb87ca84a703d421f8e4c82c31b1c19086cb04a61ac48c486152126186475980af02c221ea129d1890c2a424c30c8eb310f6158c12990a12186450a850c6152126183c29491b72141450e1cf83f72325444e36586cd0a5208ac8f091750b5d058629491b71d2a31c407180eb045647840b091432226136a8f1c8a911120b0c44851e18a5208a28efcd0523bb34ac2248c94a3af114c8b651cb8fd640562eb860290f721ec80a851f0d960c8472f90cb8c2a154a80ad13f10f53aae6878d050706306243dc2591f4a405419080af23ae0d6461583210d96397c30c824f05424614755887aa02b09648ee8fa50d961b1c19080af0d5a1ac430c83fd09b616c42d483eb23be405486591caa3bf1b2c36386ad0c323aac15091cb10f705dc43d51dda18a476e6878c19070a349a119cc191a4e08cc65e51d9957e0bdc51b51d78682474a8eac2cd1725474e36586c70d5a183c73951c585ee47128e8d0e5160d23b636f906691871854846487b9186214c47688cf139621ea899c6c70d9a44ca8e7cdb3087a368a8bfc029089237da2f6c5ed22fd432e1a290caa39b343c68283811a4d472e36586c70d5a183c2d6513187ee44c28e4c6df20c1471e0e38f3e97bf12c45ef51c583023d52755c6cb0d8e0c2c82a86ad0d62186426d4dfb8dbe07e46fd41618f16058475541ab830612c40d550499a4a341468a90491a39470e63287f58fea16ea8e0cd270c8a34aa8dfc6df1bf51f563ea84e69dbb07b47ad4cd983fe1b8c2768cd91db946f636386cd0c2a193a8a2d1451b5146ee6aa86451aa146e630f8470a36f0d0419f839ea36b043423351b3847e46c60c7830d05e546be190823f051639da8d6c1030bdd46ae3cf87c2a3530c8436586c70d5a183c2d7441b8836137a8b4c19522d12e465c882f905fa29625c8ca9105ee2e428d3c42109c5379e1928de6a34b24cc4bb51a383c6079c04a8dd4a34315ac1f583b6a33f1344355519d822205da76ac1fd1da9466e0f982e5103b131c36b881c9d8717ec25f8ec29b2f) (ReplayFast.packedGroup 6 0x22f697e886125fe2364909890b117a36ec6e648bd85060b2445e52ffa5fa352443052fd840204dc0e44d49859622720c4cdc7039a072c09b820510c223640c488c9059e0b0448588bd1a830a0c9314c59867e0d0c62c41899ef6241c19f834325fa06244868c59895e31646a08d49078a23c20c4c1cb040a23643718203106e073409b886103d636fc7bd8189120d4bf60e5820511b21b8c1018837039a04dc43081eb1b7e3dec48382f9121a06260c48615059e242a482c8bd1f7624120c4c66503120d041a182190b1623c44848f590e124bee47d92f98d6622ca97bc4ff0a8e497297ac18b02620722907c54d241d0c56102831503914bce2bf87d49f4308047d052f185a20b344fa4a9195220b444ce52ef8312284224ec6cf093a10c2976c69f0d2a1b3a20dc41b09c5393e3778e4e8863487c21852eb8a5618e48024793832e1e4a540c4ad098a12f454052e9898e07cc76352e7807601c2972c4c3097a2bf21c4c349071111a624e8468a5c72a5c7818ac890bf1bb442f45638ac6159436752e1807601aa96fcad315820be458552dd8b5e14242b4826ea5b70c7c0e6515b84a23b7a52bc5630ad23b7a294d15b0a52295c17e8b8e8a530bdc294441f9ef2454c20f52d983c21b1c137441f81fa09b20adc41f02b64ac296bc6070a114b560968174a0eb080483a8174a5a707840ba52d19ef203f21bec52b0c5a0df2967c29f0ca54b3627184df2597124c2334f459e8a138a8b4d16909bd4aae28192aaa593078413852c786263f7a962c2850fb510a609b8c3a86e30d041b8815b090210a428452c3815a451a960c31325154afe4a082c312794af695e8cb1053a355295ec2a1053e327a95dc25d213d4ae66d8829f1aa127ae42e89eaa0630b6c818823ca56f427c3118ecd0fb63a4a95acdaf256736c43408d50a56318b424047078a7a1b7c38352af8dce3a9a956c1550d691c6638c8c80a557090c71452a9853a096a953c56f09320ef2952c3e9244d4a8e8228ecd07714a8604683ed07714a7e1158e31007a09ba94ec45d06ad4a6e3178ef0a5330a0c745529783de02843fb529585ee3b8a0d6c18105f606b2949c6ed1d394a462e5858c8f7713fc2a947a98bce0a3a0e9c3a30cca06247858a110f76074c3d483e2a51f11ac8588466a51b065421184a081bf0c1c85440d981b2074c06f5289828e1cda942c1e305e112ee36c818309763d52390c0bb0e413d6625683a3142313ac7ac84908ecf0f0c3b3485d8626217450889dd8dda0cb242ec85d250e284a42fc313065921767dc89250632265c942885d251226fa42ecfb9124a0c644cb885f10ba3c6479389dca50b0c644cb84c7135a3ee4492853b250a1fd2945c6ef06594a2605c8f97140144963389124a50f0c6c91851958daa4652942c57f14011fd63fa8eb48633081418c832aa507033c90f90eaa503085c05c85971c5e3c3406e527f8c2a194a93ec62f0ca949ee2cb90618dbe4184903527991aa007242cc859003909fe07d827ea4ef1b3464e82baa4eb1b2417852739afa1632938c50f0a2a36c2871c2cd21c549be50f82cb179149b61658a229afb13f42a74d5b9afa356a935c5010a9d49a6282858ca4cf0c7c12d52659efe427c6bc4c2f82b230bc931c62f0571498614282b4a4bf3d340e2525d9ce617427f3c20f005e059c7f3525b842e2d4a92cc0250342029a920c2fb16dd368e6578d71087e368a789c59f1e253ed671a86ac988b18549204c398aba16120d2cfb518720694622501594ea131c5f24801869a20048144d87887a0d5440090149afb361c21e8d7c883303d422085d70831495e0ca810ea4ab1bbc2e852538c121422928c203015e072a927c52306e949362f084550c35492e14c82f0a49319cc91b84a4a48f1bac373861a8417082c195524589c63f72921c19b0cee0bc26e8c62d1ba148de1a19236a4831b94328523f8332065400e523d8cd6129a780c19b1e0119ce33786730a1148ee29086310a1148e604480b0a46f159c284520f8dd6483a91ac013027d48ce081801c80ff08e403f823d030a1bca13fc5db04fd48c6374832c9ebb018c40643ab8ab60eaa23bd0f11eba11da917c4c705fa395a73cc2111cf148b631786cea457161c284504581264112913c045244d48a62a3850898d3317c634838118f1489e2978378a44b13f42a9522384561cfa910c0fd018e0eea90fc5e90bca1b3a90ec6310d9e17a424240c7818e09ba90dc525045548662ef85dd0d9d485e0988e8e9d9702f476552158c5618a428452138dda3a82908c5950b79483e316864ca41b15348274fa78dda3e9a383c7071b6d482e2a58df2a413184c84652078dbe3f2a902c3b107e5480e37286aaa4030e4c8fa51ff8db63f2c3e287c7100e1fc432386bf0b7d47f6303908ca3f718b4241442b8856129a1c3cc191a4e0e1c68251f98a561b3a83ac12b1d1e07a40c68f149aff0074747803904e11196235907508c90ca60fd8328994b32946bf84451ab147de2f0842c807f13fc01f4447888e341c6988449192d47d601d806e9a433484684843f1931347e6838d1f087e325a8b9c1e103ca02bc8b98fdaa3af15bc1db51c989ae08628dec6cb0d8617428dbc5491be546a636186c90c99455e30a812986420862091c5471be500160948005024544ce29183950aa1419e36f81f320cd)) (q (ReplayFast.packedGroup 6 0xcb40ee81df03c23dec9318ecf0d9e0c5c174867888c7122441584630c5e1bb4328832d0636218462c448988c61224845882489130b144144463a4d620fc41e84630a7620a2231c83f08c620dc283833f068a242c6d38d75087a36d4943861a88c720f436d88fb106a165419f8341068a118c2f8848910723eec478882b05922092244c343068a187c2448797104220ea485c4c10956209c405883a87bf0d2c1ef8f5f12150f7e1a5801901620f7a62cc50710be186a430c33f068a185c23148218cb2127a3ecc6c306610f7e1ef88fb0fb2162c20047e186860d1482547d9a58249a22a0c65d25d1146e32e82fb25d1102e2ca91be87bf23ec19f8343101221f4200833f0686202441183350b6a3c6446292871e4e23e21a5c34b0b4e242a1b1c23f04b50d2e41988fb11ae2354283833f06820d0c1a281fd18b212a41b188dd1e0223041a5851b11d61b5c32e84eb0f8637f43ff854107be102c47486b910f2134c46c861b0bf61a1c1e18d5e8d7302840d6440b91f6242c205854d07fd102e485834b11f6235c2a083df0d7e3164254883303fa146c47586d709d61f0c3ff87c50f660d141a1836311ba3c0446086b911721f8420546b98c5e1f622a0cc59095220cc47d88d703fa146c47586d709d61f0c3ff87c1068a0d0c1b188dd1e02230448580bb22f63fb430e854111d21ae446d8361119e15343ecc6eb0fb215dc75347d98cba1a1c2f8864e8d73187488f454186820d14310861f11723eec46d451b868a0d0c1b188dd1e02230462c84a9106607f447d88d711aa242c05d86e71ba619ac26888790d9e129c46c80a1030207740f1851b11d21b74641880f0092044408c817310a1146e916862d1172236c0a78eb909cd0d2e62c84a9106607f447d88d701760d2c35c83e30f461f04273434b906623ec46b88d518b212a405d81fd06b60d2c1ec857707ae0d8c46e890b00320d0c1a284eb19061f043e187a31bfa426c1f183830d7e233c28d88eb1ba602c4635451b868a0d0c78088c1095206b443c84d3208223643618ea70a6615347de88e8869723ec46b8833017623540fe8c5909520d6c1b188dd1216208419f8343068a028443c90bf09a6410447588d90cb21b5c27587c10f861e8c3ff909b07c6146c2cc834b07a2340a1a5c5b5066a0d0c1a283d50d0e0d241a5843d0bf617dc3e78d8f0fb2172c2a08d8c86c73164254883303fa23ec46b88d5121602ec4108335090e0e8c430857706b60f641ea809b013e162c47584d90dae3f4432d84350f821f0c7ac87a30f6a1ffc0c3909b07c6122c343851b0b32175c28a87390f0a1c041b1835286b71e741ad87a30f8e41a41f1486191f6235c46a8c59095220cc0fe890b017621841ff8ca109d631b43e04ca18da21b74753854d11d131b647d88d707461e8c3da83e31e161af44608dcb047e45bc43c486198b212a441981fd11f6235c46a890b0176006404b80b1038231b475383ff0a9a0e7447486dd190605dc4304c59906623ec46b88d5121600641a18c590162202c46e84ad07463642636c4ad11f6235c36886c309d646cc3e090e91181316647d88d7067e0d0c4048c5911ba12b41d18c6d014221e412b82511b7e3b3a62cc343068a3c044058f7b093e230443c81e50cd63b3c47582372335243e40588dc91ff23ec46b83451ba63d3c46e88c1095a074a205c8ff11b505360a6840b08e9243617d8fea921723ec20049098142377a483c57f24f123ee2d888fa920b230432d8f0111b923ee1a08343019e0fca45ec62f209d22ce0f181df03912186419885100aa22420c4c18910c210ee45988bd11f6202c09b92fd03ca23f421d48fb86fe005419f834100e230c245ec8bd11f623fe316911e91fb0d041a185a507e523ee4598507067e0d1430d88f59b3e35b421e8dac91e30d041a288c982ae11fa45ec58b0dce086435886cb117a0dfc1a0834307fe0fcc0f281e10542072245ec2a11ccd22ce40584bd095623d2430c861031122061a48d6c90c3218425e887c90c30cfc6b6834910f910ee19f834510c20d2421d888111fe23f425984091ad522061a4833f06860d846b1890e88770cfc1a083451aba356421d8ca090c30cfc1a0834511ea23bc479840906c23292405c1911ef5062644088b3039a06240c8890703ca07740be8905106e07f440588c911b20c7448684af026e3ce44308909117a3ae475a48c9831207944828837116623c40c88907031e2324332817d121623ec48648f1867e0d0c40488f091f715dc37181fd06820d0c2c588f1121212b447d4905916606240c88907031e232433281e502fa0cfc1a0834311e212b44048577120a23640ff86e3121624342c5890911f73d6447d83f30b1e1f52485c2f918b1241670a8fa524d122ce0c48191120e063c46481e502fa241446c88b3015e20da459c6e303fe199445988fb1eb223c2459c34106860fcc2d885a51166242438488f0920b3cec484818903ca02bc41b818f119206444838341068623c4200870925f1202e1a08343017202ec97d4189a5fa21840c4831d101522f61a08345028e05244824189a5fa21840c4890b2426202e6a488d883133dec483890d095e4bf443081f91016062416788d883131f043da88bd11923dec483890d095e06241a08343040a02bc79c88f1106e2424785870911f622cc359c0cf0d65) (ReplayFast.packedGroup 6 0x22c41a181fd09d61f043e187a30ffe3d0434488d705ea23f40f281e10912071422f8d96891309c443c834b09a6237446a81d311621b5c0fe84eb0f821e8c7a088d7031215fc47183f5119e02e404b8c8308c70164448434b83120cc62bb86d704e221e40e988b1067e0d04405831711ba025c1c68833017207f48488c8309d6238c02487c10f4623547a088d707ea30c4467418991aa130c19888e30dae09c443c82e503a622c41a5880b11ba442c3e087c30f461ffc7a0868b11ae0bd41fc83f511fa20cc46780b303ca07846df81fd0312072404b81391906015c428434b8cf60d2c24384d911aa09c443c910b027a130c36b82e5067e0d143e187ff224e1a1a1a5c8d509861b5c138887905ca0d0c1a288dd1e02410426986c90d8623641a584eb1d8e1f0c17a879f0ffe1a1c2f885fb0bee23a41c48097038244141ed917f087a096465543898cf6074c00c85050496096c948864e8697130c19888e30dae0b940f581fd03f220cc42883fb119e13943e1879f0ffe441c345809704e221e40c882f5026e0712198c3890952074c4588597066247bc42843318cf616d493488d5071212a40e988b10b2e1b5c138887905ca16f43f787ff06621a1c09c834a871b09c40578878871316d413888790cf6202c46e84af071249a405783168713074c458859710660d860fe87d4866323641388879067e0d0c1a28da3038231ea0a3c8b9028e2142172c343068a197448242718cf609c493488d506620fe447e883301663e5a138c2e5066209c41fc88e2866307cc36b88d5099e074c4588343068a235c27587c10f861e8c6fe87ff1e823cfc46e8f01118206b41e5890c85cb07cc36b88d5099e067c33d8019067e0d0c1a288330162202427584df0f863c046fe86b9118109c60f986d711aa133c0cf867b03a622c419f834106860d142cb8f990afe385c4198d9d0f860fdc3ff88cf121a230478084df1b120e046bb41d385ca0cc40e98fb910f223ac1b088e3071209c4460865d11aa15fc97442718712074c17283311f7223ac1b088e311f6235c43c801b002a00641a183451e0209c446e438985ca0cc40e98fb911d621e406182f505f6230477b823f04d61b2c17782831ca50d8619882e503a63ee443c8edb046e23ac8cd8ed111810d2e2f88e6284e31dc493c41d385ca3ee40e982e500ca456a0e9c01b002a006493c88fb03a60d2c13888e286970cc443c84c503e60b941a588c111f6235c27387c10f6a3c2c46e87e109a2236419080650cd61b9c7538e5f0d9e14cc2f887490c3a39bc47442718b6a0ff20e9c8fb11ae0cc443c84c505ca0d2c460818103e6030c00a850106820d0c1a283fb11c6165436f8e170f8637f40e988dd0fc219ac26884a711b20774032827104563eec46d836101de012403488510292448a1b0c1f3012e03a44078f5b0222157c428434b80ca3bda198c2e5018623ec1a182031f72235c05780ef1e36230419890bf11ba0d2c18b88d509523c2c3da87c106c20fec03488e310a207e470b436185ca3ee40618f1b11820d0c19890bf11ba0d2c46a88fb11ae02bc18b84a91e161ee43c884d711b2080c0778049119e0ff41a486e71d4e14cc1c6434b91f60b947dc88d70662162c471859511aa1b7c47f433185ca3ee4475833124d20b947dc834b11ba23ac19888e30daa23ec46b859501863c6c46080af062e12a40e988d486970b947dc88eb0662080c05780ef11f60d0c1a2904107fa0e740348e270fe50cc61728fb901863c6c4608203015e03bc02488fb11ae0d0c1a283fb11aa233c261910b0f8a1f043c887b51e162374405904109a61b2446c838906c2447c46d4317867e0d0c40488d485d307d47ab42e585ca0d2c174846309520cc428386e9062e23ec9608489065d141e96085071106229c90982d11225141e47d850710fe226c90982d11201141e283876d063221ca3b6c0bb03ea015406e86219bb61f1c27545078da21b547508884891307d4102887f10e6220c05d80551d810cc61a582e506624b1c421433186320d2a172c34b05d2118c254848905ca0cc478c88fb06820d142838903119a22fc05d81811f764b0448889150dbe3e22283c50706260bec32e81ef25d227548cd85770f8608dc6fe825b012e06b2283cf1903de23ec46380bb11163dd44ea433185ca3c6423181ef095223ec00a850106860d1415281470626141c31088c7017627543e0870502fa060c46584a70d861b2c198822b2591188617d8cf68a0f0c4c0f78903119a02ec0c092890f9a3ad4945891485cb118c47d82e501764b1c42d42e59e32118c0f784a905ca4b1c43688491096197417d818106264b0419688690d8a3dc475a42e59e320b940c092c710950b9617287cd258e275443642e5854a3c640f78507002a14142808341068a1db439b8141029e08ac31092c71096218c1728485046e1b34136462190da23c44884489a50e0d2a231c319104e118c41e8489250e2102244cf19105a466c11b8ecf0626078479c446388c6217c41f44638dbe12a418c882703e623ec41a84eb0f9216541a083451e3220b423187d70c42187c4158fbb1071118e1a183450cb21974332884110761ba418d9137094d0f7e36e84e485d30d2c1ef82e9107e118c727882505a220a2174c46305d200542808ff503c2488a174c6ef0b4e141c282862f1bda)))) (q (q (q (ReplayFast.packedGroup 6 0x10fc68e432398960e3412c844b197a34a411883231131112e127850f066a0d041a183451d1a09746878d1d1a2a335428b8e790bae176c695843b853233a21c0c33f06820d146ad83811b4210f46d84417801e1e6c1d6438d867e34120e9cc7b03a635841e58c5e86cb1b5c3c4414b9e3e052a1a7c0fb069e1df437a87ad0de60ea41b2841683a70f0c0e9434b80ca3b7a0e9c3d118d50626289901280370a0c15b82b50d924a1200cc01918320cfc1a08eab003503e61e28c4a8037224c00a8501046a08bc6938cbd0aa2154c746822b0dd6074c317865105960a64744885280330cfc1a0834306fe062400c8c191a0a343c68a8031004608bc65e8e8d04ba074c165805d0e161c4c11c87870eb233541288d290a261ef200cc1891832015419f8d0500460d046878031068634541a28d1d06960e7c1bf801b002a0064411885911e223cc236838d07ea15342e588ef11ee34a40fe91010176144c3e087c70f7a1c146ed877d01f2036a1c6c0150696006c0c48c1900aa006442c8341067e0e7c935838d211622ec15f80c486970cfc1a18d051a2a0c8c1e28d2904b2312a191c33f0686074668283c31a2906261a0833f073e14cc0c483fb0a9a20a445486dd22021f1440381d10c3a1b2432385f122624b0445787f30bf605dc09d889c83a30d0419f839f0a9a0d2c96087f3219a05da0c4c341067e0e7c299926b114e0c8c0e8862f188a49a40c48d2883a30d0419f839f018a49ac44482c1108a23c40bb8ccf113e04441508297026e04ec14e862710e622740e883e58d921b0c32841d186860d1425382f111420744445438d86820cfc1cf926b22324a6c20088fb1d190d2e96091e286470c9c376908b03a63a8442288870b2e0c8c7d2818921d90c8e4398899003220a405881c38142312a0c4c8990afe22ba0a7c51d2331051e19f83451951035e36486ac818b006c00a801924f2053c43c81f301ae062447581d311620d041a184c509ce1f043d1814711ba3d0406288d6828f051c1bf80d7031223ac2808341068619ac22681e500ca0c841f983fd0dce162c72f86150aa617420a7c34101ae053c46b8343031223ac062c0c500ca0fca0a7c343031223ac85f88dd01ae080c0a3837f03a622c41ee8323118219b4188818f038623541fe84d7029e3d040578e5f11b21e9c3d7843a8647074c4588343031223ac85f88dd0036005400c9279062f12b43d241c38622063c928414f828e062447584d711b20d2446a414781ae006c00a8019119e0fdc93c80d7031223ac0e988b1068a235c2cf80bd038623746e987e109a2113443c84a911b205f40ee81f309ce1f143e087c30f5e1e8c3828dfd07ca0f8c0a388db029211b40a78851117201a42af811103520f14225414786820d147dd88f1028d070e46b80d703a622c42568f410f461f041fd8c6511c5035e0c488eb062e1f8446e81c3012e074c06b88e3116220cc00d8015003242442569278862f070c04b80d711c620cc0e988b1095242420e1c0d711c620cc0e988b1038612a48488833031223ac1a2832311ba374c18b432390660c8c24381d31162035c471883309523ad43e08e031c3608dc0c488eb11aa136c3848f4711810c8e0c488eb09ae0c5e46a80a110f1070e41981fd03a622c406b88e30b2e0c5c2bb91be81af006c00a801924f2062447581d3116220cc05c81c3069612a40fe838d11ae23f41fa81e503c2079c46784e70f8e376c226832311b2135c43c80a108c6035a226c343068a48f2191c18911d612a40fe84e70f8a1ebc1a4843b086a0d041a288dd09b60c8c0e2844d02221b2422584850812236a191c4db03120c8c475444d8312397c475443b886a12a41a183450be21a44353844d094e044482d438d906607f41a584a90386062447586e703a622c42c5838d11ba3d043d287a311821f04336830f09d61ab436e861511d10e360c488eb0b1607f425481d3003214141a183451e02374c12588c110f2028412d82f520fd0d2e0e1818911d6162c18b41c3831223ac419801901620c942c581c311b2135c172c6190431070e0e188e90686062447590bf11ba12cc04b81d3116202e436e827183fa3e5427541c3831223ac2c5833f068a455c30a81c1195106260e988b104e221e436b81890aee0d2c172868111aa13943e3831f1bb6370c0e1838d10660e2605c833183fa036a0e1c27110f20cc40e1834b05ca134c46c831f0bf623a41a1834520821b0c3648f010be20e220e1c189038610ec46b83f90a0d10ee46e81d31162122446a41c388760cc40c4834b05ca1a042f8857704e221e433d833f068a235426c845f0386119a22fcdc318ad10ee1a586d7106607f427587c71bb6074c45880b90b790cc60c48331069709c443c84a9095e243a172c1890aee1b5c138887905ca074c458834b11b2117c405831711ba025c1c6883303fa424427588e30f821f0c3d187ff0d120bd421d88cf11aa3d041fa88d688bf1b5c0e988b1099e20cc05c81fd09d61f1c6ed845f0b7b025c06d45078036005400c890711c5133e1c6845f869606242bb86d705ca19ec0e980190a0a0d0c1a288d509b23c04885824b0f86096c3ff82f50d110d2e0c4827110f2074c458834b09a6235446e857f11c6117c41983f911ae1226884910a88bf06241388879069623542bf88e309a6237436b82e503a6) (ReplayFast.packedGroup 6 0x23ee008806e91f341dc502479d8f3a29f42578a768f3b12c42638be8892312442608bde892329dc2558a7487c7060c1d183d70f3a1e8c3da83e30d7a124247bc5b1250511a624c846891e723a432848f194a2296a313d053131e0be44c8432f8c4e43e2169c2d3229a0ae4361832e91df1bb4197926291d70a7c92548e98c161422471cfc50f9523762ec85110d02157430187f9047205ec81848db8b2e21fa46cc3d31a15235e2618e7e91ab1b542bf8fee919f1c547fc48cd8c5a1942465c6df0b7d049e2628126918f1e340b9404380864272462c54b0a1123060cd8677060e44b245fc4c31c2d22ee80483bd0ade1ac245cc2011c3e0712458c0cd003922be35c81ce915307f476148a786420b92450c2470a1111be269819108dd227e0568788913b060c0f98a10913707f47604899a0460d9a449c5250a462246023801c911716f4339819c911319ac3564887a19e1742442c6d50afe3e12441c4531c7521fe26192f286d30c940e6414f86d2053a43ec5250c961d2490c85710a1121e6292839d0aa1149e29391f8802b005483a4873802a4b72436c01525ad21a600a92f690c700547be4861802a4aaa42dc0152465216600a925290a700549244851802a3ed2339c0150ce5212e00a923a9093005492e4845802a48fa421c01524bd210600a8d7e907f00547a6483d802a45ca41dc0152415048e00a81229073005490a4837802a485a41ac0151e0d20ce00a91b6905b0054914482b802a48aa414c0152305209e00a9116904b00548e94823802a468a410c015230905c600a81708b5b00542d6481d802a3dda408c0152171202e00a8fe8900700547eb4801802a3f623fbc0151b911fce00a8fda8fdf00547e147e9802a3c523f2c0151f1d16be00a85ae8fc300547ce47d9802a3d8a3dec0151dfd1ee600a8e988f63005473947af802a38a23d5c0151c69000e00a80028f4f00547084797802a37ca3c8c0151bad1e3600a8dd48f1300546ec401d802a0072284c0150a111e1607e92a323e2031a3c0c5e9092a10ca3bdc02910211d1e3a38db68ee31b5479040fb896e03ea3b6c30f1e5512ee17e84ba8e0f07e4383476b8cd6467a3b3c6e323151d960a98f5c885705649304195832a10aa3b0c62923f90586371816086170c2c8f34759802a3a3a3a1c1fd19051d0627f914a8e3707b4891468d8dae1a322e0c1ed0b811c4e2ca90ec851b18cc1464711819a45da386cecd1c0d141636f850488df080409c81c887cf1e8c7f6870508de0f9a197c1df065d166636b84ec8a3b14ec2df44fb8c2a1f2a279c15723f5133e2628e7e874b0bb40ee87d905dd0e0e0f6881d05c50b4e36486c5060244dc178427d802a4552107c4cf1f9d05a62ec83830a3a14540118337005e083c153814f0e8a1d0c27987650e221e1416984fb0f1a405c02f835120f609f42cc83a5017605a40b281850f551c2601485150e951ae600a86130d92482c846468b838248e2344c5c50b9a4862343cee925d63bc2300c62b0a61176e01480f50e820d4a2dec0150ce219d491441a5834a3a022cfc1f3098a02846414561894e128433584e28ab7059c60c45078a2a0d4a282c1fd0fed1406375900a86ab189c1aa44f18ef63c3471744ef8d961aba267cddd0ef512ce31782ba89130c047ef44858cda0c3c72f446d9a5e1d9c68b444d9c56082c05843c99aea318c1e48d64887b32146398d670796319a1c6cd3d1a96350c1e08d5687031c340304355881243e21a7c0650ba10d162d285d0868707f475f4341898e39fa19fc59f22790cd617d87b08647461c3e140a58bb60292140c201038a084e0f18174828f165c3ea41278142424207dc3a31b9d03163b582e2806714542ec827f0ec6200c30040198c5e0ada00ac38d002a0d0c68a4015824e005407d825104ae00cc00c8323078a009c280821306aa0d440a3837f052e03142a84213824e0054128803300320c8c03e83c5004e0d143be878704721c6c68e8d2b19aa387405382fb1b0d049e00a825104ae00cc00c8323066a0d041a28d551a9a351466e85d7087a08442b083550efa08e43e787590a3a09747468cc481f70c8c1e2801900660cfc1a08345239a349c68e8d2b087a175c4004033853e17c400c832300fa009c04b833506820d1414c82a101f64af46a68d451a7203d421f907104261df43c3817b0de61cac13f8033024e0a947298c3e81f70a8400c832300fa0f1407d871b0f0e11341aa40fb88da0c8a062d28b0b16031447c82fd05f221f422f88c4814b03ec16d82811bca387200cc323004e0f1403e8381069e005400c839d014911b692c8c94869f143c27884ef066a0d041a292711b42360c1508299195a34ec21f834e8703005419f834106fe4734052c5010b96154200ac0150a2634a200acd2908da0dfc191807d078a009c00c80150a0201bc06980a50e361e1c3f48355188616d42a8838105421132236c55b064601f41e28027003201241a8877d0f0e1e0437a871b0fc60ea405280a7188607bc05d80dd08c7376c3e392068647005400c8c4b18b6118c625825504b20c8c19f8343068a35bc6c98da11b5e4ad49388db1206610f48e587e488c7312c127832306860d142f882a10532118c6c98da1257233846568d3b01ea0b6c70e85db0ec1118e00c801518b5117e0c782ec889b0d1464a838d0897)) (q (ReplayFast.packedGroup 6 0x20366fd87ca832f065c07280ed1f8a43a43e580631ef6209c7ce8b651fc60fe41fd8359101a055c3af841b2095203682c91cc86f32b5c5c94197832e4344874880d11c50dde65b823119f5065e8748f9506b2161c7e287cb1f3a081c3b283f90b9a03947bd91cd06ee42f41bc875f09fe065a64ec15719393e568748fc51f292a3e54790cca1db2adc55382c3158143a68728bdaa1cf3f5c4fa5075859641d44f14e159c2a26d2872c5871a752a3e54782fd05ee2b0a866ca3b225228aa85fc28905d90a2e14582ee9113086444484da8c9b174432685a10b4623a2685cd0b202142ee3c4848096fb0bdc5be44158f62105285cc4bf175942be0fc89e697ab162c1a748698dce21a42e885a117a94276597821716b139361038efb21a202fc0608e4ca0e33ea4838507f8c2220aa413c31f104d3cee79d846aa0ef2d4c5938ba517263c4c5d0449589c612542335071a0e2405283ac2f7133941c625f84c114f941be26184c514d520f641e915e9d8f3b1c97481f913293b1636b8ec5221541a669e85d086471b5c19184ea9ccf446c733505b898612f45de50538ce61ec4367504b8122202281cc0ed01ca07a231ac6350d9d40ce3758868a06320e490450298dce1ac2811c5a723d5405e41c8da70d1e1b3a809c0910771402e5f482289d33064474c50098cda3caa7fcc6cb0d613a66367818f1d313fb6096801c9f1304ec7594d3d8b42168c69e4f859c82089a24ec6cf093a487c2348f8493f73e244f282cd13f53fae56f84c71459128642284a09fd3078c04a8790946b12b42628a349fb73f845664199885e32a20cbc199032e19e27ecc01d208e06527ebcad5058a2d6a7e7cacb05822aba7e1ccd917452a061418e8889232a042484fc19f8228bc25e8a329f8313048a74fbda432186a64ed21d1cb614225aec5a719392b5e56b82bf16b93eee2fd8aca9f6f28e451382c314552a2e2558a8a820f001c08384669f6b13fc30d4f9d95563e5603487ca9f1f0b441658a689f130b441658b9c9f0b15bc33c4f7d907220b490c86509ef71e3400e800702e93dde5e891d515ad3dd62848dc30bce44e27b8ccd915893d8e75589cc95cb336456a4ae1955a2b8454d8f1315c93d7666c8ac69eb722242714f5982760d5a7a6cab515aa0b0c5854f4797a629b42638e7f17253d0e14882b89e771e042334f398a4218ea79bc20702e12676313899c9e571b9c3564d0ba24a39525edcfe3209d2f5643690ce801332546938cbd1a560024674450f8a1e142c68547a596f62cd45ed87a517a93c8616882c912793c566e182b89e1b370c7444f0b83ce4b4a482c449120910562ba850886e342bc1b884149e0f469c26f4f018cea19c44624eff99123f4a768c467195221726cac08907e50f061e08d949d8718b46224ec18d9a1b1c3284dd98a46396a64dc6cf1936376275cc13500393a763648e9c9d6303840738801015236fa754c4c723193a762ba8dc29d33158c33c4e8f8dce1742280c8390a013a3629885089d03168442c914098fb487c71b48878dd6221a1a7c6e7069d31e663c864518f939e61ac8c2a94a329444044e7381d6038c0f44e6f83c231642af4e639b861b3a72fc8e90c9d394e01e822a9abf00446af4e4d8fca05ca71ad169003938a631788c29c3b169c37588390d9d38561608ab49c232b54703c9b5059e2c2a6f9ce4104552ede5db84ad17450f8e25c83e29bcb043c00e4dd98ce2142231acf430c6a14226ebc1d70b3d37561cf83f51d25373e0fc89209b9b0dac1cf4c6198c230126e5d21f22e9372684384e286f3149c1bc4dc38c6e18cc2844dbf8f1a07a26ddc845094936d62b786ce8d433ac486a45698ad2142234bc6970d421b3a6d6c6cd0d8e36b26d7c7971ad51ea63d482a29b5b16ac4794da79072193a62fcc792292317a6cfc32b065a078479b4d919ad61b244614d8f81fa074a6c6c6e710661ab26c4c1d315b920de0f281e1106e07126c3c6e7104a17426bfd0871d6535de2f382b10ac614226b6c56109b535ae30a8d678dca1ab26b2c22b107e358e3c881e89abf004c4204d5d83ca356e0f081c89ab306fc0db81e89aaf3b342004d4d8dde3a726a5c2010ebd352641c87a69a870fcc20047e18fc20bca69ec8e9219d34ee41c904e9a070a2400e4ce1907e07a235dc101003911c633f868519fd07563e287c10f661ed423884730d7607542474c3b8f1a30ea66ec0650f4d32ae04a801c994b3e9c7e28554994321644c74c85812202343d0488b802600442a3888a99074a6c2a985211de131ee09d82a298e719cc25245bd8b7a1b3a537c4c7095e29ba636c19718d7064c00e4a0582da05bc8a88a05016206c47344c67a38e2752632c15503d1318e82a85ec98b304b43ac4c5790963f02169c28306020b4a621c84503d128168a887e9016113362668a04987f439416690e69863055c0ba4be980823aa25efc45123ed2d9e0188235070a059c010806094ef023c0f44a5187760ee42b784a2940b1b4c888498f90721942021c04306f11e767db879c922b03a4863491380723bb2488c4ff0aa1243e28a8e4c8013176415390bb001240a2486c2cd1721242e22d8356920f14942a8472789fa3bba090c727024123c64788a72920b1e54014903892070b345b34901a0de297218ac13d062923fe5d384af175923f657684af15cd) (ReplayFast.packedGroup 6 0x1d8430a86170b1a13f452b8eef04ae0a8414c80191cce138c06081a5145d1d867e9839d0ca5158e7e987610c162a1c324864b0ac62312543cfd30ec2182c2af90db25c239440358601006a2a1a834c6b30801419e6958d050886349280bc6e5202d41360868ffb048a00723b0c39d07263f4c2af90cf1ca201ac3008035150e140c3b0858c950f14242b38d4294ab295454382f914c13f4e56e8fb91fa53f9e7fd82a29fa701ac01d8add0626157c943832b03c246443e98d4293f70b3c58349a793f6269a7e7cf910fed3f1629e853915a53ea62638a209f3b00e47f880c31d5d3df610f85089e6f370c41a4f138f220ad277fcb8514f214ec5c14ec5a13e14bc3864199886a06622afc04300e60fd42af80fd07323b148638bdb03a63b6e9608adc9d8b09442afc043218e157c37590690abe010c86390e48abf010c8638e011d8a157c12d83130086431c7008edb0f95157e76d82570abd3b6e41a8ec78c6618dc4158fe281f3345407c8d049d8b010c7284e819106384244ec1df038916f637585bc910b12c444e45db887e176a3a0c5a31d0112de25b88848e13112438446718a061d02145c671051506563378194882f0cec20b421180423f9a03fc21100fd3a0e26290669ce706fc0db8f609c6720ac3d885309a172c9c92d8ac6998f2eac5d685fb1745324e7d9906f098a130c1658a3a955f0b444ba49ff8fb6087c88e49cf827a02c2481c2011cc230ea416c0ad0039200623382a31ff64154706455fa5161f2a1fdc90316aa0b1c5dd4171987602c2084cc591e15030664989ce8087030402188bd02110306021817102ba05643de804302e204242a6815d01823a2c03890d082e3042402180c124c50426084825907f60304021810901561e440b88fe30579106e5d684c714b90fe636e86d717990af63c882b882130af486880c1008604242c38f1482130af402190d1018204247f182b8857b0af41fc85870086030478643f9857a010c08480c11fc63a2215ec10907f6030402190d900e23efc3c882bd1fa63f8c319882a869f0f548d584ea83d31df41a941098182010c08490d107f605c677f85528213010c1fd8109155e244c641410987f64894060804300e2370c15e40c182e2106c06080430c5e02bc07180ab0f2203ac0f481090f7a2f6c37585c713fd05c6060841b17b6010c060862f0dd6106c2e386cf0bce20b42b8829104b5030620d8043069e20047f18283040e030407482970abd030610383f91df6030405f817087f305541fc8f4304b520061fd834f00861e066448c8287f3039481c881d011e20048d7434f87f2010c66380ab0f220d3c07482850fe6224c1fd8552869f010c66380ab0f2202bc20d83fb1ce60d3c14b835905321e042358d0a9bf70b3c5154d979b860aea663c3fb1f8a106c1ac829104b603f46c44803876e0ee427e872f802208a224acafb15960b3c4d6441b84b2010c20d820702aa161c6e1858b21ba0a14141882b0f623bc411185cd0d9e19e439788031e6d106e02185871b86162c12b828705061ec41fd85cd0d9e19e4663883d052e0d6414c84950836342e8388d24998f0fec0218fbf1c652bd616682cb138927be16682cb1419220e7628ec68f03138c26f849708cd106e8688d7b052e11ac23390c1021a106c3c0480d9b2e36ca2c0c4a7110631ca227c4a7089e31ca234c9ef13b226e418b89e881db1fb42c040439f8a03b43e5820708d2010c2c58fc501da0d3c5b2832107f2203457a825a97ab2bec8798aca95c30c846b54aaf9d060fec6444a0384aa36ba076c0ed00861b9c09185c70d9e010c07681230c9244c2076cbd500873f1402187cb040e03b4234c0ab01d220a20cbc2cb0c4e41d2021c19701da02bc1fc85c701d611a4021854d06b202ac7e28eab10522732021c5470a9a1bac927904d008618b44ffc88b0d9d11a607480ed9f8a03b4234880c904f276c505919b132911a607683fb1f8a37ec4e681970b96171c2e78f7d08d238c42a383f921a235ec41e89ff04b6342c1ac82490ae21b3c316924f22ce00748b48809104e2aba4ffc359049a273414f829d0ca20f943168575249e4b342358a0320ee2abc16589fe88d3090c76d40ed81da065c2348ae11fee096c7e283f901fa2bbe0e98b6486f33f3c4d640ed832e11a4570825b1a463a0c2a680ed07f243247e288f30492331c1bc8aaf19262bbc1bc807113fe00dc8fd4cc788d22b8412d819707f22bd607e8ff703a52bbe401878d25a923ce2a386eb11e52b862e58196904f324c4ff4469832e3f1441387cb040e0fe403482571fee173c2e39225063e2d943e5824d053e0a742a981750a42208c36792cd076e11a4501cfa91f5d273e4f382bf139d27fe50189ff139e3c4c4dd4aaf955a2b1c57082c11f39209e7e281970a9a348c74188270dd60fe417a829f0ca218b466c9076904f065c14e829f049a0c7c12b86eb07f215347fb8d231d063f1432883e50d9a18b431488390aea03b407292cd08d62abc41383b509223eba557c46b23e6273471b8ca9198e2bd45778aaf1e262a7a663c9d120de2d545958217198d274616582bf13a1412e37586509f3b13cc4d44f958a8e17242c388f3907223ca56bca2d15be0bf4562482780c63dea0cbc827032e02ac8748fc501d620a43e548e394d20b1c524482781d2065e8748fc5032e))) (q (q (ReplayFast.packedGroup 6 0x217c819854d0c2e18543a486730bb627342a28379097e348426c8880997330541178cb89d071bac1f28651245a20e488f82268bb718bc00c82990ca10a562ed87bb244a4b043e58c890f62370c8828d7908560adc14b82990b9e398c1ac8e8285270a4c14a8e82a24704c40014e8383323cec24a41d183a234a22edd2c115ba0e5c1fa804306fe176a702c089049215d22edcd290e12341428983c3079a34546928e0501121a2c24980b10ab6325468e819f0bb5212e0af847f0b4e3a0c362847b10953a0e0af8e830c46439e2d38f9121cd03b628980ed06a5212e4258f7f02be447e12190cc9d073dfc74150e78fde005c3fb4fe78b4e218a690cac7128a2a6c4d48057041d2e4626d8c7d0ac11e0e340878290971424425921f08f9278e09e899d9fce119a313c627133a27d417b89e2913b2e4444e4545a1ce34842a245718ae219e21bad22706e944262608e56a0a715b447448cd8dd6442222cc6eb02ee055c31692b1119a17848298458a237010c1ff51198d9218a420a51178722350a764c1e11d91444695f894ea2133a2c317829b0ca1441660c822f1979156e2ad8c94a1f3033477650f385e63fea874d0ad0a11428e94380c086eb35e41ba90a30a560aea86ccc23045e3312867c919129e0b3c4a04c419e6214225ffcbff046a08bc62050cd8a4a4a7a864cfb31cfd431e6e182b6a17b44e4718405d8046017243dc02710f541de462856d8ada15c43a4506b9ad61b246224f9d89a23832741c6b50905396e2cb8e8297d32fa4776447f8f16188c23e847f0a5a1ad20afd265044a427c113815f1cb53a662cb91be9d1b2a3c2948e990a762272545c4c1097e2a2a5e9cf0105dd227644e8b7705f62f325c3d17118d60bb2536cbd317260bf45364a7d970e2eb417b8a7c94ab3a3452a8bbd05f62dca257cbcb095e2f0a775cadf05fa28b274cca8f0a5214ec5c848598b122162746ca5505fa0bdc5c54e7390660c8479542738b5e09cc1218dc31d1906d60de81b51ec1391642290129c03165c2ca8a3e930315ac284836d20d5245674c81c4913b2e4453448598d361a3c7314853a48613723b8c1e31139125e235849708cd1826070802b805603a403940e1805624540704465908a129a070c0e101d200aa070c02b00d603843b886ed1d42401a070c02b1c8a1dc40708981210e04fa070c3990056380405887711ce601ac01b80e10076436c30084b31c4e194c8fd8e4508ca09643058e370ec20de46d18d1f079a3412232c46510b218240c88eeb075e214c5ed8400985f185c23540e7a3620a3a070c02b007201ac07380e10f7a1dc4617824f1f391dc61cc87709d3b1b3474e4771805603a43b85075858a2daa3b8c771005601ac18c90068ee31dc4015806b200e26060d881b91ec11dc63e5802b00d600e401b8e451c02025c15a82bb1af21b1436486cd1abe0964148824f05323f8c8ef91c10d5a3a7463b8be313022eec5a28bf317ee07ec3b8455f8b4614c229fc53f0abd41ae2b583b69fa73414222cc95088a34927e2cf9d218531de233846b251e124c8354497892e10ca623c4df08c90ef62b583bc91b331dc62388d91a0d3df676090929ddf4b2c2354db5a27648622b5c56b1b6938d61018fa28d271a4c8d44df3a45a37ca70ac101236900ae836802a9a1734a468a83cb189534262618e1094e71314539453f8a7e3f145e4455f9f8a2b42015c02b0e12157c0158d0b1c2a38d43298d0901f138d62258ced0b1938566858071007601cc2af8fb90aaa47344d34deb8dca1aba685cd0b1bd6157c943831306560784105832d0d8e1f4c1c98d429bd7342c12b802b0abe0e746f58e150ca6421c15086150fa6446c6244e158abe00ac07c85670fa61f2c6e189fb1a0a312c1e78d249bd70e4c1ce802b1ca237ac32990db0c02182c91b80f89bd739447008deb0ace3cdc3e54deb81f200aa690c2cb057e275a685c7090055342630a87d299db1854661c6e5131d107e20f8d20996b211425280951c69321e2c48dc313f70194976484189c2383423347099a0a312c1e88d288dfb13540e645639082342469a8c990e1233b22a2ce1521cd145e1218f7c8a1f0a4414e925688770c846c843518c5e1fba10dcabb158e0be4576402b80563fdc6bf802b15ba0e6477740c1818226c44fd8ad08183438c937402b8abe03040158fab1f4e431a015c0c11dde0e4c1bf80c10ac6349c6258d0f1a0a143c013851706a21df43bf8deb0dfa3ee46938e5100d632f401582310a8a086c8e082a7087521061188cb51972321c3848cc28183157c0608fd3073a44fa225c4fd0aa103062af844b21b247cc83a8fab00e23efc4208037197a12cc06091e91a1541d622590d915ba194c97391cd139a18bc80ac2990579112e1ce844b15ba421c32986151a0a0a8414f911b25b6325469284452029112e1c9839d1c8a3944035803715ba421c329860b23f612cc71b82a106f234142258c949fa7436c56e4eef9f7201ca733d26d1799369614e829704b60efe1df90109a4341149219010877f490c1df4cc989fe153a65dc4371b492d564d182f91369274681085508ac7158c7df8fd300e200dc259885f0ec10de61bc89d116aa0b144f54b6d95962bf417e8a32950f0bf45b64a5794ae08c46904a57990e32e421f8cba8ec3030466445639fa6217c7e9855f0ac6) (ReplayFast.packedGroup 6 0x317a2f4d0550bda0bbc17685e91b3531fe29d85ba878b35d463f83c51b3136de29d8db69d0b12f485c4df9873e0db42004d6983fa3c7a6a9c79f07b534864a882fb127d32e605080d898c72f8c1688ae298bf1b243668634887310e46b44b4d98c63fea536ca6d1e8d25a64b482f7126d23363f08bfb169a23344c080a1147230361678988969b376c5a687c70ece2b225fdc1fd052a2d347e68b37014201544c882cd13352d3638e8ddb1c061f1c765876722022cba4f7c28315021b241774915898612b45e382cf17f50a564f78bb305a20a52019c915169a00ca5ffc04306892f561809292922b245401942938ce6129a019c293226a00ca425c8e31f6d0fee1fd8bd4868b0d141ff40339096162c0194981945602844a0484b8526354c5ff8e4f16ca26046908043109644447db80a118bd212e6a982931c9e2ffc5b289812242212a5ffcec71de126064c080330526393c02185871d063d348888b651f6e0284764873f1e4926066a982931c9e34845ff8cb9181a09442c382571d062d945558df91d0a0a2c82a86c90d86137c7198981189130367278fe3181a3bc41e88b6491c7238c16682bf149d3c9688881ef13aa1f343bc87c71bb63ca454b8f25128139ae36e8e6b1e731b743234c419e7a2284620421181e6084277ec3af09b53bae3c680469bf337e486c4e85a31e0bbc14b8e1e9d07370c7784e8190362b32739d03505da07944494df9913a243416388e320562d6a53bc78d1c79022e0458a7698833cf462047e18fc2433a6ecc0fd04b5314e30c8c529b4b404412d42939b4a0a4c5a6d0e5006527264e482cb058a2d324e4c9d9057e27222b8c95112820be449f42eb85d615c26eac62b223119fe67f8cfd0cfe33e26d2c293122b3e5401942938066354c96087cb0b0e370c15b82870f620a0c15d81df0b1615dc2158d79046609642e686cf0cb20a4c6d282971229369656e8c93151e3a026cac0831b29354e2e580329a9724bc4a8851b127d348612c8032883f024c20f4c9b838202c2638c941125e0bf44a84b8189860c8a2c1c55d0b05294630c913114a222425aacaed145e146c55d4ad983ce3fa2513ca390592289a557c5e724320a8a53acddd09cd2946364853093c707f40f98916939f2b6c68182ee80672abc7278ec902ee333c0198fe3209e46f44f189cf14a23a9c76786e7048229d47748c2b21ce2aaa528c177199e427c6158d2718322aac89a823502762942557c0331fc6413c4f189cf155e3a9c37790e70f952abe84f8c2b153b4b044d34a7588fe3d2c6a580450c464a943f28e891dfa17b2528cac5145a2b647428eeb21ea30da4f1c9cf00660e7c6ea8e95213e188c2d392c50fed273e0198fe3209e278c7278ef1139e0e1c55549cf93c63b2439f817700663f8c7788e4f209e010c1fa9135027608cc4e749e380663f8c8278a5113c60aec0ef8ff5070e269a528c0331fc6413c02183f50466278c6bc82bb03be079c0ae8ff50e7e31c48678add0ba207f436884ed0f8e376c6828d2907a223324f1d2c10f9518363068508939f2d947db91111f82464c05089cd89ce3774466c3311f9a02e454e48a9815a20d2448c797226122065aa89a490c319cc3a4484b99720d241fd480194ea2e8c17b8b80892b125472489eb05a22eea3f0c7e105962aba3f0c921059a24aa14ac9ef13d106be44e82d10c4d00ce14a81771d9200cc29281af119a089c2e38ecf20a63a0a0d7c29502ee04ec75981ae8ae724348d244598b4e3f3a0d7c29502ee04ec09680330a4a4ab40bc82011c9e3b246678c8910960a8414b8e7308b243747448e3b035e15cc1fa8da509c615842488d2488b31494021921b044e0fd400885a71d9e173c63e80fd16ca02c45c88a50835f145c7674033835e15341ac81af20660a5422c81770c7a04b4479813b0a0638dc1508297197a34ac6748d051a3a0a9c0194781848e463a2b9c6cd0d92010c6e185579c0a02c20d7c29502ee04ec75985c70aae0a540bb8137027606bc3738321111106be14a81771d9206bc3c091051c9e010c2e785730f7604dc09d81111f6e3d3479c81f3098e275436787c30cb237f419a87e1151e2b0449f88a915791f860968307052e154c81a878d112515ce0ab8dd90aa506be8828557052a05dc09b813b0222393c66785491ce615cc2e784e30fc22a3c0d782971ce106be7db8f4d16ca131c0d780971f5d1f8618391251936006c31d45db860e449445087e08ae7155c7399105052a05dc09b813b025a04447278ec9199e37e46bc857303d63edc7a686c50d86131c4ea8f4b0f860dcc6fe801d066a2b6c876457382ae15cc1c888c88ae7152490f8431072214243398efd076a22422abd0c5052b0a5481985570b8e3a0c8298649219a0a6487391388aaf0a542ab854d06b1155e8828295008640cc2a686eb11e6217c28185a110c2176c1f28651245a2b8431689cd0a8a1b5c2ab8379097e13943e1879f0ae64464400825b063e0a741068ca918fa45d400b801307da0342400c3a1012e34841a483d68ae7093c2b988808aaf0a5437591050bb6194431683e515c2010c47985a1245a217c81985b50aae4464400825b063e0a749668c2e9003381412a89cf1001155e21a8557049e0934123857303a6278c5478c231a7e354c01185829103074c3b045db8dd6010c47985a110c2)) (q (ReplayFast.packedGroup 6 0x14060fe834e825704ac00144ef81c204062778501020216243728ca08203194c27783970a96406c2b487d30b1a04042008bb703ca07840f380cd01922fa479884b31d722672277c4ef0b12330a277c87309de09647598653073a05dc0e691df0ab606944cb44ef90e6277431e85770ca63b042a5825104b20a5c5e980c71d660dfc833837909de29546288cef19fe33e443d8ce2818f18bc89c80c7057921ce43985018b0e1402439d0212036136482184e31ae615a479282591c0221cc51382a29ae7410c26c87d30ca63c9480d810103ce36626abc62700aa24ca68ac4d3232d32d62c48d48994320e432a854b194113be1008dc709de019c0bc4bb7872241a2532c4ad14c92df670090789517162434f8da68f0319d43c04899815e38d20a5c6df02951606339858086730ce444c444f8ce6113a45dc62f1cbd22e604488ba838b2df45db418d9516415a085c1c5021622e40c68134969b16442c987ce95b312c45814a27885e49945a649e38722011a42ec32d25b20caa408c0ef09d91bf6513898889df20fc0e543f195b20ae2080c811222d03be0fc89e281c304040708201226a04dc03382591085038608083f102621bf412c825101c221743ac80ef04de06f4277485d90ba1bf408083f1052e0c743e58a1d89fe18cc89c485d81c20fc414b81010dfa0c7409e8eb310ba1eaa435c7590b5e09ba42ec7cb0c6e0adc7328df88dfb040418c901b07e2040409e813104a20a5c3e986fd0fb61f2a37ece37014910767c8821d0d9a20d21f8c1010546096471583f121721bf475985ed12710fc608080e104b2380496d8251054649cc2c687d32322159483c8969083a3fd4821828507e1107620083f31c2a3eba0cac4ad143904d6033801c820310743e98101065607848c8896904a2107412c8101065607749639273026a0a8c07083f1021a156c7684135883a408480d810106560784439832d0d8a077496380e10b1a15943e9825104b249cc1f88013026a040c8b490bb0872065442e441da50e0406128825902021074939858d0fa6159465a80e10ab647044668cab144628244358a1e996b208c8e0817702ea019c0f089cf196a462c26f8f8319f11076080825104b210740708d570ab623340d2869f0d2a366c8e08a09143e24ac09389c4919b266c4c882cd1311107608082a304a205dc46691c120da477c68a81dd1faa35cc707841d1f3a119a6b9cb89150a2eec2678be29a2b3b640ba83fb03c605443388d14919b3eac0bb4101852e0944080858d00a649cc8c644cb95ea2cba0b4c22f02d1040612882970b1209642bb8101041a038407781bb238203846c087cb01822b749328dc3056e3c5436f8ec5057a085456c839f119a0e841d88347233106ee2a78e650a42450a080c251052e39dc2c4811102763c34759810123464704759825910962d941fd84cb20ce35cc34f86951f0a0ddc0e181baa347153c8498cc90a42397471d83fb18b34bb421c410182023164732919f9d2a3aba484c4c5121135ce42590ed03022d948e891110dbe35ca887c1fd221d46661a79193898a12b454441959d662064624839f09c61a7c0ca441d9cba10743d543f187e20e7a8c6ccf72317470444e51878fa6208a8c2c6db0b71460e16682c712bd45fe93289ff9af227fc3c5517b8732318e75b817690bb318c42e517785463acc217893999521252499d1a5126625ac17b8938a0f3063404a4ff589c613645a6904092d325a42024d438c461acc7fa4b8785162e1c11185089a2b0a3c748918e99ab2a3c6a74969871e350a052ccd519ee345467480a51a3906ee4b48974834f33dc68a8c4b1a4a34740d39078836706ec0d98e68a2e702bc8b7c31f108545b69638608908b2114149516780760e4c1f750bba28e45b485d5155872610128a8c0690c11403630787aa910715dc2548882807f00fc806514fa13e30aa8a5c4512001452633590ac9f6f40b47db4b1b85ee2c6a775ceeb00393ede91c8fb6a2834b44808513d91ea10e289bc6bd0fa944b63ac826aa25307cc27651279616131c51c5125807e427a5c8d09f073d1abe51280a1153510b62168ca88b672bac0938aa2832b10042c485b306d60fa41b686af0f562e440ca84da8edb40b409f427d84fa1db288fcecd208a1aca88ccd1f086f347421b8d0498bf27ec34f8c5ea1eb370491a50e7a036408491b919107e5433e05690cea1cb1a3c34d860f1e79433e10087e9118d106e837841a8f5f0cbc566403f9d9a489c3d7803f04d542e626b83689df7295467b4e0183ca07840e2410184da1ebc13586cd0d961d6408091ac950f1d6413748f18fe63bea077c0ef1aad110e4788443150e0b6417d88f0968316542cb8b711c020bf45a0502b86be423a7fad09f044a47ac01e83f29fd308947188e949f6f22c41f94faf86de0072739c2ed03c639ca7caca23098e266a7a3c5970fad2ff636e86d70dbe2ff2458c0c9116137e66fc840489df1b1c2774d219a4224ba79ece410f552dae62f8480949f293c5b582fb169d3c968108ec78fa60a4a655c9f314460bf44cd43f188020dbc1f883e91955366e856854e9b33406c2008dd11c7535ce050880e997736646a746af9bf21e5c3574b7d897a12ac5d348f5a43e38ea21cc43911e9110e5be8b9e887332ec2218438997732ec6b94d999aaa110c69f4d758d8a) (q (ReplayFast.packedGroup 6 0x3ee4074829d05423dec40e8653011e0fec12d906709c2162462f41a78c6205e4034905907d203941038765200a3dec0748793015213fc8ba83570a563ba43439167008623c48b6853f054205d40f1856109b6069a29fc653238214fc1fd8b85113a31640e9463182f203943d081571e96232431888728f4305e407282070eca3dec00b80a91d6601a47dc882302da1e841508297011e273486e886b0e4d27363298fac904705e407480e501523acc4788fb9040e1d947bd806902ea3b644e68ff1139e289c86d860b0c02142412488230ace096a29fc3fb06ee43b46a88aab0a7e212a513c3fb1556212c5b2834918d234fc0d08ca2939f194c151819907f527361208fc491e33ee410380a9053a0a7c76c865323be0fea0b4cd551a8a308c69c8d3f02d233120bcc765040e05e40a887bd11e10dee293837a921b1b7436f8b0689df302427743c995b228e21e2c3c518de0f2229fce870a7d23fe3528a8a918f19b46b343ab80fa0eaa458cc8f19ea10fc67748738152081c40e90ea817f2e5c5af82c317b102a610380bf027202a403191728153081c05f81391c9a02a446340bf817e21cc0318207015622c2441c78d02e915962b28c1e90e702fc05582070276231a3cac05310e50f0628885850fda1e5202ec0231c1601720a9c3cd078102fe1038883017e054c1038043027605d40a881570f1a23fc30c890d04a2461a486c0bf1fbe054c09d820702ea05440ab878d11fe185c12d809315dd23fe79d82a315b619c4147488382aa3fca05fce4d11fe018c10381e7017e220a47fce4d00d2010c1038063121a054c81c87a10ebe3dec0a8832111fe0934411499d9cfe28ac54b8ad11cb62b1a486c1e3040e3fca480c6b91acd1bfe28a86fe91ff0ff41d88c4691bb010c84c48b18f1a220e3f2817490f73a7474447279ce21c9c78a41538276054a439c28b0a1121b63de90d082a7081c436817302a605443de91e510db01a41ac48459aa61f0a3a1d19317cd1a2648084c514c911fe0ff847e8cf325144a6857f12a1177e0f3810f1161172667c8d311a5e33ac46e8cd68b8b134c0e645c39d5245622b9c1fd139915a66ab8a8e8acb303c6098c2111ba30422a0ccaf0786329a297cd8f04b513be6148c250796300a24fd05b1d0a2e8a106c8ff0986083223fc1fd1b9d09b67678e5304d911f609d813709c508ae12b8090844b375c76a40f980ce231a04ac5a723c102460488589012a089404a809101f208ac34d868f0b123c3474185e31e7908ae04880f90ea602543528259054207340d2884a844b21b441c854b118503e604880952462162430a90e50532431c3e540c783ba05d2048c225012a3acc15082250122025480e885f203640842b487d323220a6412c80c701f24b6c0d28c4914ba28bc15f8a4c81f303e408584e281f31f4c07c8760844b0254048858d0aca184481085690fa61004115825905320a8411291971b760eee3ce8d24844b1144112422b819a0dbc8734225908a137c3b88b7d08f9024604a8225012215342e485c31f79024604a82a1012a08942c38d3b1f6a186c759849f0c124374033822b2002177c945890309c60944048828b0f3a33541bb8d1f14a9089604a847f012a089416b83bb073205da111c2230fdd0eee04a8611105608942c38d3b08b64a2c128829904b2465c3e590c7043e08545c383f50775089604a822508ff152483f4225812a127c1fa86090276240c2c38d3b00ce0124945857704a20a64084847f1e1a0894277884b098a2d92277c84b16ca13bc54790ed0a823d32277c3770ae6243444e80a116e21b7405d8742893f00cc24e8689105512762a4852f073d11f641f8de4841b23fc2568bc68203130c2628a3a81c3452c0874095820202542c580e0812b083430484ef04a2042404a828b08fe15244154095841a182412c810b09de09440848d4d0b0e040404a85491fee17241ca85c3193a3dd423e813b09c6127465d83fa893b44f452a447d8546447423e410b840204dc085447f8c12019c14589ef139e20ac3d88ff10d920e4c298409589de08343048251021235342c38101012a0a5c0b6813b1e2a3acc2718ff1231646ec65d837715f50256277820d0c120944084825900ce161c151847f1b863b640aa92770fde0a140ee81e1012a18246a685cd0732127423e410982123b3a23fc2a31ff618246a6906d08fb32a42338efa855f0bb481a8c6a841b13bc2c3810104a24a2c106829708fa0abc17790350d920af43e542af89de161c128820d08fa0404157447d852e04ec7648f0d1d663b3c0198e31233d0abe14b928b15ba1f2c8bf8f15218e079c0208ec51d9e3bb41cf8eb308ba04f46498872841b13bc10685490b92170c557882a841b0a8c0bb84ef2516040410682830f95083615184ef0b0e08346ba917f1ff611fc23e838f00650836151817709de4a2c2c38259020208343b891770f9634546e18287057620ac33c85cd1c810836151817709de4a2c12881010f960a1c142886b09de04042c3928b02ee0fd415187cb050a0a1c6e19177041a0abc0f382bb042a0eee3e58577133a220c43d42af8b0e370c2e685c51eea398c79d8679071e38cc11182af18850246251849f01220fd41dd487b90f633524cecadd17f61f82441ca8f1c2217342e28e630cb2220a43dcd0916a921ce66a81af19f1) (ReplayFast.packedGroup 6 0x1ec6f187170fc6320405382fb18710bfe3a6876f05fd0ffe1f4839e82e719a478440479152371c15d4035863a0ccc0b98035064a10ec02383ff09ae135421682a315ba1f2c24a87db17be34146d183d10786154c21f8ca709f63f922a9cc751b1613ee05681b7037e4a846b1442d87fe135426b85ed008e00d4199843b063a05cc24a829919510ffe192804711660ccc6268cf1006a10ec18e8299180d011e1998047054233c2023c03506660c946c38047037b13940da4047806a05cc19981c1037a0ffc1bf8131033e20f4200839f07d20dbc00e81d300ea011a1ffc40509ca2372199c609040a162c2028205040602bc46e4205845645442a94173864a05cc1ac822b015e081475b925120da35ea102c17306b208ac057820482e73a5c0b94205a1723aca0b9c32523923aca048c0a91d1d011e6258d291a0a144c2b84035806a0c9402380af02e6024489f833282e708141508172840b05cc30a8325006a011c0578173015a35f42aa90930a9e39941b4852311660e742008e3d0f421c440e4801d03c208141f98d191ba6043427d4173864a00d402380af043206dc0e081bf07fe02b43c681731f5638f206bc6c501ad05ce2d08ed302e50ffe02383250432070468091c9015e37d401a831d080a1ac4664854f0a42148c2168494808f00d419283ff039a011c27280690fae02a47d586e5104635ac35886c90cda01cc0688ef10f51011e19283ff0ee238f401a8047103b148c1c88550808f0c941ff8771006a207414c831d008e35f473288699b2e1f2a023c3250ee238040e680351046011c41f90c120d601a6048806890471b9429289071b5e1e5c42880910c5227ea40ec325039a00d415187d78d3a1a4430a8d9a89f70a8c15a84fa87ff00d419283ff0fae41ac2aa47d7864a00d414b813707fe0c740dd86b1907635aa1ffc137006a18241ff8553907a08aa1ffc5510aaa18ac62243698d3a1a4490c90e8806b0c94373858b06d220cc35884d71d660da42a480352206142201ac369073a0c941b488330dce162c358854d0a060ffc2a48de7006644d401a82430f0a105201acf5f006a200c6c443ff87ea0da6021836907fd10b687b842c86d31f5c021836909ae0d5c2a981e503c2033c0668be900de00ca2a9c3250fae16941b4881d0b161b9c6f38553244a148c1f990951a32096a40ec58b0fbf151c6d743698b4a162c3738de7064a1ac41b487971172148c6ae83f28faf0a842c5832504323cac75b8123026e1e4a3d0c1e50316224a01ac043037e06dc056900b00663d8401a8dbe8f27010c644807300651dae09191bc8ecb10d471b84388ebf185c1f24731830639ea1fed11b07f91b662bf8d288da70e8c76b4683842a097a31dc609183118c636a857f2421168641d8d66847b157411e4571804e3da479a40c5818a3ca2272c0630c110d960ff90ae867f18643b543338aaa154429086e50d9e1a3c32841ed8d8e3fe2084cddd01b1005602180150666253a00ac0430c7a005408492550fc1042602180151232435c3e087a303da16942d3894712763c0c1af89491efe3c8200acfe3008607b44a48f4b02ae18f472791111d123bc49328283008a3a9c084893f002a1b9c11b892f23362542199c04303da252437590330ba216942d083ff11d2483a0f6c04303da2544182c6e7104217420f6c043060a3f8c33d81ed0ba249544a0863112324444540857119b10c168de80430dd640cc2e88ea70b4a168449d894710d2254418286d70666250c3a0894525ca13943e287c10f661e8c79f8f410742252c8208407065e0d92199c0430b4a251c19f81ff066625021b2c8bb12790c164348043125e1bac2e885a5128e3a9c49d91bd12a207cc36b89d5067e319c3e18943074237f43a0894509c60e8c4a584a51dca05f46a58d2107963f220f6c0430d8e163c4a891bd129e1b4c30f86830fae0c1432e865b125e24fc4a5863b033644343048919029207b41b2468380861f248858944860b253c30f86d30fae197449f8305225e444231dc043129e187c4a086d90b4e168c2c78fe30c761f5c888865d21fe44e2199c6ef0086393c1998609123207e40ee820502924a1c1b2c043125e169c49d85a5128e02f42c789510dae131c1b28c67067e42944a583a112860d7c8b0463b8f922752318c04302c61bac3f040d1802601ba01ac03501a1177e0f285de8bcf08ac1ac45e5845610120d4c1ef014206a229fce811551017e02f87df207914ae2bf8db30d0636aa23dc3c71ac1112e17189de85d71a0c2388d36840f34bc3408d30834f349462583d31a5105e62f382eb0d9d03fe1fb8e2281d311ec29585e50c7503967ad84da80d315542258e9f13a220e4976406380d205e47588069026e05e40318069040e45ba054c6c70d961ab2047c15125a901a60bc80e5040e1d940218069011e3dec2258fab227e44cc2a88839188a02a414f82990e9240d4398920507f902a6054820702f201a4021808f122203947d5913309e645d42258839188a1d947bd8ca51ffe0f9456d80e902da0a7440e84dd08723bea074c04302f2023c43c806908963a0c07282070eca3dec00b89111f560f9456d828f107202a489984f322ea31146528fff01d232a41518a5504ae138c46c8fc2811f02a47598179034e081c0ab817501ca1d7c07f87650c62459c3fb92650152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb420c83a707461bcc27b8366824b03d4010872502ce0492398c69d09c51c8e12c8a0286e3140c1b847218b9634ea25ac4b50e61180e25f86028dfb03249024193832642fa368c1ff1b02018c887414b83fa052a0cbc327032d19be3378fd88d5b0f2c77943118cda135c18881ce82831f0470187cd0e6e09940a08f488d17184c901467f83ae3b52330c5a507f9180e0fc8f22827304e461d45d98cd233da2e4cadd1c521d822d5cfa50e99128612c8d7a8857018c20243a586264a2c7dc8404871b037439188ca85d71b743718b9c854b07f4787833084ff24cc44d8528840f159c24990b12342005c218869f0b9a1f4a0cac3cb194d01062618a72807b401c01e80411ab105ee0f382b91ca505ce33f82eb040d05a60ae82b4827f23e42618194825733e467582db19ad02962d58172807f09541278297014a014c1d2812b02d21824150803f04b2172409f817b0c4e2a3c6ab82cb1822303c16d8b7882f7095412c824f007e0a840958297014a05a409f8053074a182409480d7231212a475b868b056e0ae415e90a7256e078c0ef81e7228e2fa41f9866909a2194c61591c1073e1e9209fc053074a0a946718cfd19fe1764288813f086a0e3430181290ff2444c0bd827f19e904fe3048097258604fc91a842b06a23994250438d99fe33f42888ce30bb2332c21a86030ff21ff40bd87e304fe30e467a911308ae0e322e4c255049e0a5c0528053074a04ac0b482a104b219ec2e4862f057a451c21a8cf70c121ab22e4c67b04aa093c14b80a500a60e9409581690c1200fc2b285c9151e3a346ab8c1c8b9300fc14b80a50aca0954127812b02d218241508097094115967328d7d218d11c66fd8a3880a7014c5c3801a874b02b48918f1282d305a419584fd03be3c52052c2970256182401f824f04aa025c052831910be4a1c1d2885d055e11c42b282d1058e26344e9891d0b9226da2b2c565138a24ac50f899b0b93131c8484565858a25845278ea288e31bf4263856508e22c1c4a79091154515964cf89b121222462238c2c91e422a4c8488ab0855f0abc4da8ab505922c2a157c2af20ea288a157c2d1058e275a052c25905420954127812b052e1984052906b0f9502962a28609014a0abc3ca82ef002639cc8d487ca814b11c43459113014911c623884350ed911c630485650b9211c42b48cfc871b18240589239228e0e3421a86ad951e355c2b2466182560a8412c8255038204f4678854506f21d84264820719f105a6196885d052e1b1489c412b852e00fc0958137027605a42aa8cc90a9e397471d80b1049e095404480a482d3095401f8a05025604dc09d824f054204b43308e8b1c6209648358ccf05da05a47be8ec92472445a0b4cfdf05420d5c2a885231d56110c0b446619efa2a1a095c2a10ca604aa250cc1319f633fc11a8645160e2b4c4a786e11df21c845518ecd15e508b615780cb0d5904ae502803f049e095415080971f12470466782ed1d923f7c1c38137027608b41cf92b71ce209ac0958c1909422b4c84e82351981128625082f71095128656082bf169d08b65ec8b7b17ba29c45ce906703020bdc37084a91ea904ae1bb8ce3196e0a9c559403f852e128412c86611fc63a241278a051f1200cc09590071d5a00fc5029239200e3b24767822d07e60ff2330c4a1049e04dc09686610a4a1ee476790071dd91986250813b1d66281401944a18942182409e91231d6600ca250c24f04b20a8425092390dd6375432844a18c120a8412a8297049e096404b80b12472401c0419147086a19840198eb708ae04a4250879d0b911986767928b256e3bb48f08d870ba20fcc3688d810fc22b7464984eb0f8e376c2b98fcd05291186230835684f3198413c8f6c831708040e481cd1c3e02140c5813482eb08040ba878d063e3982186c201026e05d4100830d1cc21e32414c4ad11f91f663ec882891d3025c06c48dd8bae0ce2434c6950d3e21a47208251190e0d2c11348698d3e162465080631f4a454412c90d110d122e67be8cb50a9d22ce86d9016912731b4716487990f20b2c1688b7690f3278416689d890e713248ca47a1850e2872356cf511c7d19a63d4866905ee1ab2334c66914fa0bd43d08b8520d619a453e87a10ebe2e123ebc22b0fad208e2c885930bea17f462747a18f422dba400c58b1b0d1f5e30a85a18b4236423d4ca5d0f5219a453e875f0cd229f417a906a8f532e143d0c2cd17051c5e30a86e511111ab638b86ad17091c5e3348a7d05ea1c5c6b5875f8b1233b238bc66914fa19ac38b8ba5174e1d7c52e81f316de420440047178cd23b0c53e46b18dca18542c588212262048c2e846ad94ba07cc3348a7d05ea18f438b80430b161b9c410896f170617443568b9307fa32247bc8b2701721dba356c6e710660e7435682a102ee1ac23b7c6dd00b23e2a38bc63d0e2e1d360318adc8e2f1c5c2f8863d1dfe29e452e81f316de060446888d30cd229f417a896f080a08ac10c84a91c2e418c3fa87c10d7a16442c985110f6a313c2eb85f5091e20042688ba68e2f18f477f8a790d62018c8ff896e8d6318f456e46698cd2294c52e466985fa49022f6ce2721b637ca2a9c043045513ee2aa8c8900650e56272839523e901c601c806f80de018c03844d5812e3cb221dc35900650a36120828d0a2d10b62499044814f) (ReplayFast.packedGroup 6 0x2af228ec6d50e69031e063834a899314742648fa71656030c2f48a610aae16c47668ef7046e2dcc300919b177918063008ecc8aaf14742648fa71656030c2f485570696180619082510e2d17a6272915e8aaf14742648fa70aae2eba1b1c30706c5155e0218bb90b2a2ef403189eb03f221fc5d1451d9f721472298c2d1153d1476031863d092913267dc8bba894f32c43228c98888b3efc8a88e5085031b9c8a441ad826e30ea0c6c18d096213042638bf08257131c0f989d51bfe06b2094d13b243d041e09b828081d72b747788b6481c719b4570405380a6139405780ab04aa3ee4031812901c618bc3c88d41057a0a5c2ad862719ed038e094805309ca02bc127825904aa3ee403187610a8a038c6e4817305420a6430b8eb306f2132468f8c1b192e34b409585e902ce08d44d140e380c63ee412a825900a604a42a280eb049e038c8668e310a4a36b2075c76102e60a8430b8eb306f213242228d0681c7018c7dc84e50aae038c1ac8f6281c737d402980af0252138c30b8ec10a96095428e86731f72018c6c084e50ec212a412790c30a66151412c804301c603ac1fb81070f7a23e40f184a70a6243644ce44a78aea129c78388c48aaf010c40e412980a6096412a906a80a702bc055824f04b209547dc80630f96014c2ab81290c0202ac0318fb90f96095412c824f015e014c2ab8129095201943c890df0086030456e84e5012e0a6414280d70f7a20d40228e65044636048ed87970a12385c4d385750f860e843cf912b07ad180603187cb0f22139415e81bb056a035c95b8ffd0b3f0e7c61589a68ac716bc76f4053849e095414180528aaf018c02180c115ba025c6c081611926385c3e387f10aae15fc67e8e8d0b75155e708887925e22a448e28bcc8253096412a8129189a4052111c52d044514c66f887810a522d0443f442b93ce015456343c78aa61f4a1dfc60f0a110a2e1008ce0848b0a640bd423383260a2c43540c784a2455a048c6e70b161742047c0911ef208cc3048063011e03447f383be811f08cc30480911ef2018c04781e10e7e1002047c2330c120244063808f2259031e11986090122019c06382411105031e0b6816f025a3fb4045912c8123024483682328123024414e8091018e0a442b14091848a08cc304806324023f7c0638653239a024414b8e71206a3fb40338b608123031c32983c7048a08cc30480631fbe02442b191df05060fec233842b209a019c202442b80c6179412d43c7848a08cc304806324023f7c063803f049e158c82a86531206477c05890070506021456d8dbd11260fec7b286cb193a210423542458466182403180910bca09121bbc13712050916119860900c60ddc0638091080a182403192011fbe019c32991c108020914334889d01523edc13fc25b2022074a122c0630402240c01f816d0fd2022c12d40c784661824031809105420a7c9638245018e0f1c9008377009210ac2948933239a110c11584010cd216b4298827f1bbe02cc04b8da507e514c6254879d11b21bf40584497817602e451f8b1b16e110ae11989030c110f1e119860900c64804119860900c6024415092c7048a10ac063829f06ee240c200822b0b5a19a41e38fb703a50f1e8a09239078d10ae1198403885618221dfc2330c12018c20140c7818e08cc122860900c61b2436586750a12480429840c78466182414c829f206a1e3415080c711d509161198609053239c496382a10bc2182c3088a5707f50246119860900c6393c122803f04b246f47f18ef124020efc9068497053202442ab861107f5155e03187b10a6214247028c3b0aad125e1228259077e08cc3048fe300c648047a5920d1de246f4127803f1c9e158c8ef83fb1c2a119c338849704aa43ca1dfc2330c12018c122825924023f8c7788bdb046618247278fac848b08cc3048e4f048a39c4048859f0ac60a7c42983bf1f5a2f6c69e86010c1620aa1dfc2330c1239c4727806300ce08ac42191bd17b6361c12d88e307ea0fec0d283bf09be114423248538c12018c900459f8c1239c472782a10ca604ec1fd4091886a167c1509067054208cc30486532382393c14e813706ee0244429889c8b3f158c2cf85e114ad167e11984350c12018c2cf9247045621222cfc4350466182403191f523be491c424858b105638cc315861a848b0a5c11982990c12393c0318049048a23ec8fa91c10ca630ec8e68979166a29c405c82eb0b3e2f42122c2330c12019c14c8e4f00c64704329829104560ddc6c3825b108622741228d0290870804421490f8a0623cc3dd41bb80c6010c0dd48458142131442284e68123162c04848fd930625fc2bf897a845b08fc11648f9873a278a330c66108091bee19d807d0df523c602180330a9a01ca08fc0f3023d232e348869d1c811ff629290bc8ff31ec42d38a1d20451f8e85686548f5b191411a903c8f4b059c487476d8086018c4d84725a48639dc26f4015802a25321c2c02908920e1237fc025004200a4601406ba2a201aa2f3c1a118250e1637f850680bf010c2f34031870a00c402f451d89be136c35c861310d2359a27bc59704c9106636d851c878f0c8412d43679abe01ba092cd93078e36a46c983c31ade04948368c32824b3adc6c98cad06b20e3c6c18ffd20fa0d641bf8eb3086a36840188021067603d46d881250a86)) (q (ReplayFast.packedGroup 6 0x3f41da849308b21e44287825a86cf169c13682451bea13ea136c39d06cd091630e854704da18bc82590531d9e091440f426d8c3a151c2d3826d20a60f941218e1c8c3b1bac2e68ea68bc726d47e389b0871b07f41c6459f98ee38da2abc2fd06810fe64a78975057e258218bd11d1e290aee2a68d7e856718743e842278a9a40cc7538227011d05ce0bc817317b617340b9c60902e600cc02f865102e6182401981791fc60aec0f181df063e22a47d88eb282e70acc3048f5f02e6427c0bc8043045639e44d3417382f23f8c18b8f5f008619443ad83f924ce022415e87ef063e0a6401e817306f2399c70843f9862e499c0bc91bd062e194415987a1015a088c20a43179ebe19441598179049e09448de912f20220c5c1fa83591b110c5e7af81790ca20acc12891bd225e0c7c127909f0c120fe4759813d232e345422d8add2382156c50689e1138a0c5c50d43f98c12167a159c65105631d6c18f821d0b4e0a3422c883f04de0564098828501c2356a0bcc75b0c1237d401982b302f2194418f82b10b4e087422c883f051a056414280e11aba09ba158c0431bea05e47af879304560c7c32882b30c1200cc292875b04521e841fc825b012e00f456e86090066149402187a10a121e4c1fa87e10a66173c23f846d0ad6187415882a30be239ac59f855b1a4a33dc152867d14450fe630480330a4a010c3c9822b1caa093c0e9873486f34bc44da82cf15a9099e37183f882f3155c3048df5006614943ad83790bc605e410e86390482099a31cc6eb0c5e1494137817b1aee18e20bcc62f02f21ff22f1c3790c1237d401987b1050e1fe22abc54d0c1237d4019875b03be0de493181790f62178c2ab41798c5e1bac292922d1aee19cc0bc86398076499a1bcc6eb056618246fa80330a4a089c81190cd04860c7c557850885670de47af86091bea00cc328813d092a149409887b908b2195c3d0863905663704150876486f318246fa80330a4a1bac750813d02621ee43a082272046486c35a90cd06f243d482982430a12487c21c47418c1237d4019862f0caf04c422c82970ff9194618c87ca8c9b194432b864d0e811ea609d856e8c9b1934328c65110be29ea328ca5d0ca226541658a2e8ca31ea452e8a2f057e29340aa8a7b14ba350432847a9a11629ea3a0d2c714b9195e4ca82d1145d19463d48cd88c9b0b3451745e582763cea109c1dd04250dde18f83768adf082476c44318b6a034c2f243ef814226421f6ceaf011d0ef64d182c1154d0da62f5836882e30424880403b80761734375804320662f6c6fa85c70a9a0ef46ca88f3121e0fb401988f1140a05c21f6c3e30ad615bc1f68e550c5e09bc7c243e387e61acc87c43bd8b9a2f6c2a683fc827304e4058437d8c5e3e121a2c3f5071e0e4c0198e93068a020c0438ecf02bd0d1602180b107ea0e3c1c9803307223a54749882d258a188a01dc03b0b9a1bac1a283910e8217421a2c5cd0dd6010c33083451bea47d43758033077a01143648df2807700ec375837d07c60fbc218864d18b60ef2326c6eb00760df41f785cd0ba10df601d85cd0dd60e441fa837d0c9900ee218803b008a00ca218c38f06ad0f8e364862d06f50ef637580330ca221f489243698d9e19cc1de428181760f8a070c0e1054506760ce85cb104a1f7c140419d8b96209409b813b025a0a8406b86e70086195c367866b10660d5c019816f11f606743ec42818b961edc7fb87bd00860e740689225250e1b9c3f490cb06d2320c140843122320fea3f4c2a301ae3cac7788e908f7b186409d8c7b08ce035c8048ef11ff51ede0198177072e3d623bfce4104511dae05c82a48eb700d419283768a83150464847038d760af2036cecd0f0900de01b806c84cf099c6b2469b8ed648b2327c155051511b60a9846c8b9b161c39040e78c9e46a431780e68b1b018c50245158d3617342c645078eb6400a0dac1b51c8d13d628a85071bee1dfc27a8702831340ec6888188804f009c28990368a3f48943dd861b0a3e0da223dc3f70455054e0a9847b1ae11e5e1ce84048f03019c3f48c3a8e6b2b743b087178c5e4832365c4ef046a03e233ac9fd05962e7a300c0630c1220f2298c06300863aec031804305960afc4e940f9824a1eda063c01101f1031606289bf018e2cac1658a9e818f4a1c06386ed1d422d1c06289bf018e290454f82c516220b4c58e8383062609d447740c5818e422c06285308aaf2444314904a818b2cac54f80c7057e03145888913253514c654f80c71c4e155c36285308aaf155c54f8b33018e413c5a1853d1a4d14c631785308bd3185462283e5226218ac2a84557953e031c8458b2b0aae194c15f8b1105323a2a2abc0c721162cac1ce80c5818e0afc588862f1d1637145408c4504ea290458e80c5168d14c67c2808e896f3acc1cf40c7896e2cac0638b4489930c8486e88a113dd12de5a292c70a6226fa1a5cc8510b5031e1668a9e8187030c26480c700c60b2c4df40c3818e132403180c30c12457c25b83210696094438b8e48896f030c031860922be132403184b7142628044cb82fd099d12de06382cb0991031e2648a9f15c6030c031860922be155c51989ad03ee010c57c8327098a385c3e187ff092a0de40638afd0afe12dc28d8af711822af2063c321018e321c38b455794660c9c5b682f704fa) (ReplayFast.packedGroup 6 0xdc61b88cce899318dc26442478dce032c51c89b30aa62b4c2b68afb13962b0433688210f960c2c1238e628adb154c56986e30086253c0658a390ada0bd41878ac10b4706042d0ced515d515b62a98ad30dc6162c37380cb147207cc19f86190e862c0c24284eb0e3e2b022a9c31b2515032e18c8ad30eb62c2c2a98aa30196235c575455386322b4c0ff8553160e1d6c585859710fe2baa144caeb045b130c8b540cb85ea4b7c1168f1b0512032c41688368aa7010c4a781fd0eb62c2c57584e90f8e376c7af8ad311ae05cc96f8201226a04dc02488e91f4513a636b84e88a0b28e45698b0b224e0d9226ac6d71f95115679482fd0e661702176c55305da3ecc26a89e7141619341b2c2fd1cfd0bb62a98a0b09aa279c2b682ed05f2276c11f89bb05ea14141b28455140e215442b8e1702961804491456d8a0a135473f89e68a0b154c50585050d0a1682282c2ed09aa279c2a98a0b08aa281c2b689230b420be42d189db012e08fc28289ba8adb13544f38553141612fc500856d19b1168e2a98a0b097e280425482f5232d0bb62a98a0b09aa279c2d082f505f2276c0c782ed05061d822d0c4d519b2279a290c31f232d13567dc8455140e215442b89230626135478c852089ab0c4c2a98a0b13b60c6432688270a3604ac11b84d48b3f063c1418ea48adb154c50582f905fa276c326813d1131158e22084748aa74a1c56e85498642149e3af906a8a430a4c4dd451d8c2a0c842d044a18dca2404444445588aa0c4c945845595ba1154375927d0ec111564f385c70a3a128422a451d93ce26a41668a08894318bc3b044558a8e1bac3d386cf0b7a282c33989db027e0be473f444d8d8a1bbc3738f5d04362d9454090a0834737d4090c35907320e3c2268eb3086a128416b8ffd08aa156c68e8d251a4e306464a91651a1e312c07a8b6703460482250c3990a2a470428e8177094114768e083991d6610d41c784b708ae117468e8d251a4e30646958d291a1e142c3d685d720ba17fa226c515089a00fc3a6803f053a082a226c38f073214540bb855b1412470414f851d065a4a2c105844d0d8e3654200451d8a2a05dc56e45159bea35fa287c5af23c113ce1718b6e896f0d64005c553001512862ad8a08890308dc77a44378afe147220ac4371a49081610280328807010c00543bd89fa087c86342ef93920ef455b426b9d5e09aa0d9c5490a110636201816d8b9605b4272807311f603447fb821303660e5414f831f11e6243c2f484f3049a0f94760857518ee167c27184a3031a34920d9c16d09ca01cc10985cb01a201c4479890f1eca4a6c14782a30ada096a0b6c4e500e63fdc37585cb02da0f944c78137053a4a4c14b81b304b6090c67b827f0cd106ce12382ee82db01bc272807302de39a42e585470dd6192447985030ada15ac20a888b0366041a01bc16d006d11ee2d385a30b4a1cbc8a944538c463f3c84f444f8c5e0c1c8be82830036453477b87fd1c4d03fe07f84b2884b3114372861506421b24290885087f31afc8c2408b8c12019c0b7816d01163fb21f8ce9d07e103a636680e907e50f1e4658fb480d701ac03743bb886a111c7258438876b32143f2437180ce31b2143c28705450d9e3548e190d3e1a942c4898f13f6018c6e187ca868b119c70682a2866715fc6ce86450d190a4e0a59206851b08741464251868a0e7a103ce65040b0394776415999e633bc1e18cfc82531dfc047405d90522b9c2618b0480170174115902122a2002c12c883d1af61f4c63983ba81ff4574055c15910d901762c4901f001603fc09480ab072e0174223822b1f4a018c45c854b0929017605583970b1208ac02e900c815704a410280ab0b1208ac28a825122a211ec8688eb3073e01743d585e11b6a1774240870c81571624115851504a2454423d80ab1d6612dc02e87ab1b6a17741b8870c840b0964115800b0b1222cc07f806306664544102412981fe16241158063066645440058129072e22cc30c8259040b06942ad91c1133504a6235805d0c1903fe115915104b243442c48063052e3c547d2800b01fe1eac3e5854b116501768a885150d1e017207fc25921a2162403182971e2a3e9415086671bd61f2a005c22b00c645441fb820500163adc07f869f0d2a21a402e84db228e48d433787aa81ff08ac8a8800b040a138c22984df204209646bd8ec680170814115915100161a943e984df2042138c22884a10525002e115915107ee002c34f869510d21624759805d0252081c80c904721a200445b588b901fd04a6005822b22a21a7c34a825110d23acc02e87ab040a136c1fb82591af635b4094921f084a430c3868ec11cca0e7a02ed0ad0a4e0e7a005c22b22a2081426f902109c6002c1e384a1089d002e10284df09c608ac128825720aa0fdc1b384a9259a096421a901b00c63604128915101a60dfc2bb8563076a327c02e800b19fe33bc2ad8d4712090ed62948b411b3a14cc3298e8c80bb33bc2ad8c131a8e01721b3c25704150ac6888918307f109b63c88ffa81cb173c2d385cb04da0d9c1cb803307ea152412292c105620d8c1da8ec902ee4ab4797813b1d9e0a7415080e501fa20242ec43b5848a0d9c2d3826d072e00cc1da82b18b4e010c853824f01620ac486643b586ce172c960873507ea0e5c12285a703a623643e587852442))) (q (q (ReplayFast.packedGroup 6 0x15fc17f823c84573b3406242098016147202dc05b05da2b8c10482cb1745083e27190711835016e115908b1746016c5f2806312f648bc061c3770c99016e115805b00c6091a02dcae3179e030c02c805b12f6018c17640c384562b8c061804312f618ec8458ba3041e091406240c3979e2f84202806301861c1c176422b841218845d1420990be2f8c57182d1258e0bb20a8c151021d047e84f862313fe3ba2002c0290e56047c67482990e56001408891dc84070ddc30441e589c60ed496641e183ca07847858f60835702ec2ca838c82b70e742d140698dd62ffa00dc15b040603040348af90412006c0d58a3724263e6c5684133815a0d4200dc1ab146e08ac104820315a20be455f827d0b3e0a0c550845f046e04cc4a680b9045608240ad89b100d22be430187c11c061a0c00d427d8406056c8704203840606ae104815b136206ac17e82fb15a22afc1698ab10592217c06541ab841201a457c815b136204640cf822b0266253445288a3193e48d48a386031e4e1f0c55f8dfd03562c0435d9242845708240ad89b100d22be4189831f060e2b4451b8455157d08261048ad116121d6c51b815b136201a457c89cb157e12148704209a50e2c220adc15b06ee28da101c319146d056e099894d114a228c0cf820302b62afc0c0890d1e4e2c243a991d904f9056e104815b161108263a9820309924742101c133129a07bc0348af90982139c45288a304062afc31282091611080e099894d03de01a457c820315fe130427387c50f66067c94c8ab106aa0cbc5808407248a082612384048407080c58487531d8647441018b090ea62b440348af909923a1c55f42038266253445188a51e4e2afc0adc489045501a618d815b136208240348b09040604cc4a688a511463c9c55f83010655056e0348b0904060c6c0ad80cb0266253445288a31e4e2afc16982c915610c6e1018069161208ae2ab8ad0840728dc10183771361080e51b815b01960c641678ad082b701a45848133129a07f457484e90f9a1de40ad8a3710be3ca4568415b86360c7c09e84a11602080c115889f02b647ec1b9882c8943185c09e84d3185e37d4329432589a6148218dc133080908ae2438133129a07f40348b0915d213a43e087a3063e04f43b882031ba247ec578835f0455080e30b83451bea421a034c20315a21b8c099894d00d20bd4192830f0c5628da101c31b00d304cc0348203115e1012034c2030c26135c0998a3709a22c040c18637063601a4250840480d301a42c490308c6f28dc5748133129a2b443718ed505ea47643368d6700d223fa315cabf030209f676a8ae884072ba4099894d121a3f2c3e38ddb040626c402e875315a21d6c51b80a11cfe42dc8ec827d1541080e0b190a2826704cc56883130266082c5684133864e018c31580c0815f080c057813300c618243f9915e88ab060422a462b864e1db403190e10c5e3114584862b064e058c73f90e105f2113c55f462b80ba2ba2310cae3059a2f8a306c4a905ea39fa2f7c75b14c102fe5af8bd9017e0b2496389f68bdb18a427f908d0f4e0c8466e8daf048e3a7a2bbc6290bdd0876008821d106910de69185ec8747078c7f843158c4232e2115c3a32135073e0ec8ebe820307bc050843680bb04043ad92e5098601720c8c2011db1062e09e818a80bb073c08084a900ba064418a822a88df421c065422b95aa08ac4da846f05ea3362115cad50dc625440b18e1115ca0bd42a2813d0c2e34541518097050a1dac41680ad083a2a920e7c6010203040425484c5146a3f04335860d0c6e162c4c4866b045615dc1bf8651039e184c32b862b0aa2194a32bc6971d3e4822328c0cb059e4a1c5154577945a28dc2bb83f714621c4c29985891f4a40c42384639859e032a115c651045628b2306c0630c72195c30684048caf162c31cc4a9146a3f043358c53095228d42628fc10cae18e4516465780c619461bf84048c7319ac30686378c32086435582f50dd23364515460d80c608aa2eecf290eea3b9a131ce2f1ece098a2ecc6d70cfe3e5a2dec71b03b2226a2d9c137040230c22d7c401230210120c5c31f0315168e0c6855483ff07fc0fe89748b4307f43b7459f860e167a264c4c9150106361ce818c8adb13943cb451f8db636da282c50d0f590f2631587e282db15340b640a58b120292185ca8d126e3ad43e087b514b23bcc54442898f261552123c3210fad078e0aa8726835f06bc54741b38dce162c355417d923202844c440cb819628e40be8b0b03662b040f18b070cba0bec0f9828883c7032c51c81b3158206040be8b0b05f61b5c02185a1129d06ce57581b302fa032c0f1894f0a0a0c0c10541e3954605f458580cb147202e47cb41b382fa032c78c850482fb032c51c81b3121a091c187851f129e15b42d19073215208fc0be81dd03c62c0c1e490970f861f1c6fe8ddb06161f2c5758cb90352012471045a38366147c583894f019616cc51c456d8a3e253c12381b3160e032c51c8f190b65147e1238fa500c61f2c242d051061618dc31988a0848f2b04123928715a5091e0658a3905ee133c57541b3819628e4021894f048e393c56986e30a3e06cc30c84848aa70dc462041b3848e393c56980cb14721b8c021894f104202440d9851f95820bdc2d141b3a2060c842c584850cda40a428f81b31eca) (ReplayFast.packedGroup 6 0x165c55b8ef7152d065e30080410156034c06580ff0282018c51587cb134a435c3e087b5098e36041fb8ac92142165407d8333159e23045474141815e082a07fcfb915a9034e0208063064e384402080cb0c02018c06982fd1819034e02080cb0c02018c1678341131102be05580410c02018c17a8313060e360405780d301fe050432e822d15b9050606980af0082018c70340ff80c618e44d140d38c02018c1898d81060e0bd40558041156e2b5432e822d01a502be30080630626360418382f5015601040578ab7017b2b5432e822d158d02be05780bd05ea0d0205ec0af0c02018c1898d81060e0bd405580411452197422d40af86261394031829104aa4344931854481570104021801a808318042728043017a3ee402080af1796299c4ea87c10ed23ee403180430a620304317821d0156498c6a0827505c62dd2057c041008602f47dc81610c02018c6c084e5015e13ac3e087691f72018c021853101820b2c317821d1332288405592631a8209d422540af8082180403180430aa101063008063017a3ee46c084e501fe0ff42d8915b1dee0504299853d015e29b422185b7008221fc73f8b9e828302f407f83fd0b623bdc0218fb902c218040318d81006213940cb841b09d61f1c3f885bb070615fc0a041978596065c86440ff808602f47dc81610c02018c6c083f701fe083c1658fb31cfe23b416c8196841f106c27588ed0f8e16543f88bb5174215fc2dd40ff9f721804272806301fe14cc15e8235210e083a07fc4e5080614cc05780ff1f72180420d84cb046a372460d44cba2c62f321c1c0bd1f72018c4fa8f791d9a0b141468b5a81ff010c05e8fb902c21804031863d0a7603fc15e82d1132227543e387f115ba15fc28d85b913b20b662c78ef681ff3ee403192f0817b02f430080631f720af420d80630c0203fc05e8fb9057a360436f803109ca13ac3e387f10b823e3c16884cb179a0e0c43c830705b117064dc851f13e50af616682cb19563e5473f40bd8c02018c05e82cb057a271c2ab898a857b02f416580ff0c02018c7d38d810b2e0bb47d9887f1cfe15142278196817b18040318fa71b0203fc01884e50b82165c15e80bd10fe05065b7864d07060bb205ec59700c6360436f854513ea29ac5bc862f0e0e060433a83f7176a106c05e814109d50af62e08fa701fe180403183070bae1514317917105060af22ebc0631b02106c16cc59710fe0b6436f84eb11da1f041188e030f6a13dc765826103ae08dc402905510262e9a2e0c60100c63e9c6c080ff0062139451e8b3113720b145868383089e2c5a1c1c9d50f861ffc6fe84c705f6146c095865d03020e0c19a8e250af6025c2e086ff0e9515461658fa9133103fe2eb8fa70c02010c07f81df0aa217fc3128e310c5e113c2948f4319ed18967d384b30a6115462eb8fa70aa200c427280430c4a241c8824625a29e023a2a8c063008627e41658b9a81ff175c27280630086189407f808f0ca6427c15091db0ab627e207fc6250086241c31280430bae3e9c27285510a4603fa312c5d71f4e13942ff83910c4a03fe07f85308c4b17fc2728be900a635ea2ffc03109ca2e4404745d79f72018c02180c08a0b15fc326445b845a1932177c54505f20bba22bc35f25c5006600c856481a719345638f5d05fa2bb2057cd33046a307a018c359015e3acc1c784031bea139406984351a5234ac6938c191a1e470428882350a0a00c43ee80210fd6325422e84571a4a34742eb85fe815f3acc22d81a300c602bc7dc861919263492310c45b09c514e629c853d0195073e02b81ce8c270b5c32945e985723c549318c4d205d15a631f86430c8a1d7213ec07b04fa1c620e3ced7038e3ad21cbc653072d118605c889a86f7186c34e869106f50da61b4846106d217a4329446180de00e42aa8397811e4704065436980de00e403191f508c20a6c0b486150ea615547d642f1a22e1012153c56d02ed07ae2aa814f873a4314153814f053e002c12d860b20ed053e1538397029e07ac732829f07ea4a2c12d8d8f0e690a9e153817905e239940a742f1854e0e5c32586490a963a8400580ad06d20a6415e81d10ec10a9e1ce82a70a963064127829f00a61c8c14c885f0f2a15a467b42a7829e0e5c1ce84e91cc907ae2e58e64829f0e741c8853303d6053c3e541eb873a0e5c01982990ac9053e189837f065a0cac0ee81eb0d864a1c18c91051a1e32f414c8cf70be20bc467482a7149e053c30f8e6a83b7076c3aa84f68c0715fc26187f48b47165c05c838c8b1320cc814451d81760a92081c7650872040c22344e98086401c10244d78c5e38c2250c1230e910a261bf831b1bea32241448321033911560ce82888637172c2e386e700761a6c122818d1c6237d4019428181a605f44c489af050226aa180cf011c4d091e1238bf300360c041688a0e86034b1c5dc801b048e0b345f9424780b60c6c5418301098a11545eb84a1177239fc17e824717e9128618d8a83098a0c044bf80a1003612845078de10dae4a1c5fa44a186362a0c180897f25261d4c17a85d917e9115618d8a83098a0c044bf801b03de016453a8cb8876b1314138437381723d5a1a8cfed1e150cbe0ab8dd0839f07f486a81cf0d410c061808fb917710c06031830086370c645dc83770603283c165801a85ff1adc35e85be84fb)) (q (ReplayFast.packedGroup 6 0x2542142c031130d0a0e018895e84af00c449a424b8062245a107c031130907b60188958839700c449041a1806225d20cec03108010636018896482db00c44b7415b806225da09dc031124d04266a882351845035e8bc8b2c81a3317425240718dd6212201bc037005501be16d8ce4806f01c406880d706ee01bc2aa819d006d01be03784e5200e063201bc03709ca035c1bb8071190603447ef80490562212c67b8267192a44a40d0810881af03447ef80370426240c27291f500e2023c06b927f019633dc8e082990c3238e41ab91cd186d035e038808f09ca47d4107906d23990346068829f0ca609540c640d180e20a44738829f006e139483691df00120e5491288fb01a209548b6825718ae0fec63b8aee8013477c0044037853a00dc27282a1007e056c0e5403780e2139401b8297056a23ec09d8357025a0a8406b8fdf026e00fc02f81cb1fce096c0b692250f76092c92183fb09ba0eea06bc07109ca0a848fa83691122017c0ce80d70abd072e03883968393399426b87fc829f0cdc75e802682471bac02f904f1c4e3a9c1be404782463acc01985251122048c759814f008d048e02f861910023634644843a8087010c0e581230d4e03940e48913033a18220e4c1cb02463ff43ad84e88087072c3ad804300be401c12a8d8d1bea1ac40e4412980be46f409441cb80be0c12091c75b00be0c840f68043200e3a3c02f8321205216240918359039301bc27d40478c2a322422a4003863e072c0e492f50006011a122d2c1050a2a74317828304890a1672780ab0c5e0a12122c031048a296c4b68ac513ca01541548cb917250aa612289e514b6376c3e389d521ae2e7c1548b9c850b00ec3758655031a0a12122c245064e02ac154c31b117909161058244850705e482742458506155c193820f048a0aa4165899285530c9c14182a914de39fc94c844285530a0c2ab820b057a18bc15442bd864e083c15f8a4a85531bac32a904b0a8e171c4304285a18a412a141cadf064e19d41228adf064e0afc0cb8b6322424a646e29071088639fa122c327015508ce02f8fe2843300c420241f183e212ec2ee82fd07963c5a107cac51fd62b5c73f420b86ee05ca0ddc05f110d065e01d816d00be01a20c8d2ef159d05c673f8940828b017c12d4141919a3e3c238411f89ca0342083c01100d503360508f528193197426640ab9556269c0558137032102ae17580ab1556041c87e8141019a060417b87db04ea010c06489a706521dcc3b482e1046e047c9328ec91d9d047e555810700e235e2083c11f0092010c05580c9134e051466c876705ea1f1c6ed80d91eee025c050810714e1051608f8049008602ac06489a7059a3dc417a8171012e041c7bb80a10199047e7bb80ab134e2aac0aa8f2f019a0bac02180c90142047c09d8e1f098a269c55591c502822a04141830724e9050655c82cd16f5047e1fe80430cc20d5c76480331dd20fcc91c8c4a819b28b41668a708157269c55580ab019a3ba4343843a819b010c4b681fd05d62e7405584ed0f8e376c3e1879f1bfa1f143d98b991556269c56280cd1eee16940aa811f0852296a08fc61f03fa02842628cb901b608d405981d703b239ac1f981a908ea0e8407a84410f4a0f5a055caab1efe1f6c1428d790156427a066cb95008625b40fe84ed1d361f04024822f1c063b2c59285a71cde09bc146873e8193250c1668978817f02e43608e090eae0aa4717405f8b1605042d2811f00be0fcc06680c906a2050408f83f50b96173430491db153901ce24c84de80bf047c0a083f506b2172c8e681410ace017c1fa804300e6393c3908aab00e23a0a02fc05f0ace05041fa85cb023e1c846158a9d02ee0a5c150847d02763c3483380be8287419c02d414180160ff208fc8530016161c08f843a81ff0d6407f8177073635fa07fc3590c260e6c8908eb281f7005c43140d381f6034c1cd8c6281f73ff432940d3a53a05dc7fb890b0ca502be0a181450e0102ae1228ac5173a0b1c22c8b5080cb44dc19140638ab60bb2029c30f118d01063ad8a688063018c0208065015618547dc803110b21f2a018c0411f4a02bc055860f0c2a186401884e500c6010c14c80530aaa1f2c06089a7092a1f6c29c8c2b1dd239d40b4837a80a7010419083f70156185401880530a5e16aa057c2a1015701041908041015e100c10c83f70156018c7d280310f96014c2d580d3072206ec7bf829703321254268834481a700c427280d31bb210f436580f98c8a032a069c0311bb203e2057c0ab00823e9401884e500c6010c2aa80c10f96014c4d38c2b0a720dd41f485c901f20d9c1e240ab808217b4212927f0083180402080fb01a63e9c05581410c02010407d8a3b00c6034c7d38d81015e02ac07f864d151e28a432e822c8283018c51d8d81144a165c43f864c81f7010407d80d31f4e2b543008141151e065a0a0c0d31f4e03ec0318140832f133c5764141889e151207fc23f046503ee263836513aa1f1c3f887c10f6a1e8c0698fa701561b7c020803109ca03fc1fb8ac9158e165407d857f0b722b3c28d8533156e037c22b839e81ff01040698fa701562b1c1fe857f0a362adc07f85b11ded03fe0698fa70082018c3008d8101563a6454b40d38156010430080630196034c07f81411b0228ac0cb8ac515ba15fc877851b0b1e) (ReplayFast.packedGroup 6 0x3012038c5a90ae9011e21c88d900b500be0d18032800f05b4039800707ea2e84013807117561b7474d8049005e2e945b287db052e05da017c071175601fc01787c5100e01cc00383f5174205b436e8e9b158e187c0238cc7046a191a03fc07300e22eac00383f5042a2e82038cac7000e089c039402f82da01cc8808070800f067401383770c9a00bc59380990d660e8403f8bab0b6205b40398ba90dbe07f427687c70fe21f0c6fe8027000e0dfc46888d30a2a05dc07f81110a66152c83085bb05fe16442c98885174e0ebc6a48509175a106c2e983350af616245b7814f102e08fc66f4099804e01cc03f8bab065e2e940178b270b6205b45d486df03fa13b43e287b3000e0d7c1b7881b16a618bc298817680ff18f45d4816d00fe016c563853b23fe1064663407f80e6009c003912080e708645c9816d00fe15245d681fd07fa1694105864d13aa1f1c6ed8ac700b2037405980b900e62c9a03fc16d17262eac36e8027158e01642d08e9b043202cc05c8ba10b4a2c9c06180738b6a05b446888d3102a0a245b78f271759009e013807315b9009e21582ed02da07f40138ba1166e376c3e390d700e32eac0b681fd0b0e43c42cc84e717522eb425480710366174433581c4804f05b456382ed07ea2ea41688bab06fe10ac0fe858711a2234c87883430f8a1f1c0ec80b7016a1cb46ed816b01b214543048025186a309c01385130efa15c408986f280e710ac0b681fd00562e4c2a48bad0dae135474d87610f8e2e8428a862f1bb6037405c8b27043a16c410c86eb006637cc10f80730d660d7c1c585330c3901ce375862f0ad622ec0bc841b00e6306a017cba902da2344469802f05da012e2cb80b903fa43c41a18e9924f6118c3e087cd0096013c7018e1b1c5e157403d80a700fe026446740a7a5121c147c380af0e89026605c8098805f2ea42cb816d01721b7c0fe88d111a6058c87883431d3249ec23187c11e3e142c10c8e030ed20dfc70d8e2f0a3200bc0304099830205fc13140618aba01ec00f806107021c2c38782390f9e029c13c823c800f2b1c1bf8ba90dbe15b4003804902da07f446888d3042603ec09a87810f1a03c4326811f09d6377c44d84610f8a1f0404e809903b202dc05d8b270f66380c3b48701001e1f9c3c7879b02de065c5d3812f06c22eb47a2810f04ea0b8c5b786770bb90d86839866924fe0c845d5853b1aa1065e0fe86df09d61f1c3f887c10f6a221477386bd0cc60bfc1b085370b0905be37d90270b220d82097c12f021e1be47ee827509e62eb2097c407084e2e94239873d1b51047e32684a90982106c3448f0500b503ee0038f0b04262b1c5d4804902da07f40ce839301f6077c100811f0d660fcc593927725022d4a08fc64d0dbe05b41d083b1174e1a2444284610cb619945938bad20e62dba07dc393033a001c7858213158e15b45d4804902da07f46328b5325022c9c2d886b301f61bf41d08e43174e14b40b681fd21e22d943e0837711861ed43268ee71759001e024816d03fa05bc08f8ba90dbe001c10c8135158e321474d90f117423c7c59384dd0d65047e0b6812f1726065c5d58b65158e047c22c85a101722c9a097c1370c9a05b402481fd07ea2e8459b8ddb0f8e27545d6839d008e49fc5d54007826e1934003812f0166016c260889a842b1b740b68e9b0092448421540478dba18f40d186e702da440474d87c10092380c01982151d962c9c19080470b7110660b691010f8e1fc4563867b11a2234c5d4853b083231fc41191fe8bbb066c0b683072152463c78e8b268baf002c293920310761a4a2e8c6b90d15173683284748973187c23b81d908c512867ab801a80e3181c3d884a100e1107635783f680e3017c03841f1897207c2066c1ef0199032617d80c88117022c01b4011802210722e5c05f255d172602f9028837b04dc0de45c180be49522dcc05f1d4d16de02f85d08b5f017c8de45ab9042294224bc497089d169e0f788448b1f14443c1442b885605b22c5c45f0e49122e09b8a76855b15fc4f842ab8742122a0edc2ab055a076a231c4630661112622484f486870d0c9034589901e075c138458780be002c10c428980be0a247474567848620e207fc0ff073d089e375805f0e2e089a2afc5b50339154602e8ac68a8f02e439b453d98fa24e2103c207006514c63fb80170e0514be727860882e311b402d4031806205c2178c03105e105f6018817c83c300c40f041ff806207fa185c0310615149601885ae827300c409c41b5806206d227dc03111f913960188660802b00c400a403d806200f201fc031007d1376018915488ff00c423f44d78062355a266c0310cf112ee0188810893300c44b444718062326a077c03101dd116e0188980856300c41584457806231c222ac0310fc1113e0188932889700c447d4443806248e2220c031201d10f60189006885300c481640b1806202c2212c031124910160188928880700c44184401806220ba1fbc03112750f160188944877700c4497439b806225021cac03112cd0e0e018896286fb00c44b5437b806224fa1bac031123d0da6018893086cf00c44ae43658062255a1abc03112a50d46018892c868300c44aa4337806225c2199c03112e50c6e018897c860b00c448c42eb8062246a170c03112b50b66018891c857b00c449542a98062)))) (q (q (q (ReplayFast.packedGroup 6 0xcac19681df0d8a1b0c15c80d11d5e1e7426f8d17192e33ac60d8cbf06760842022c0130c2e011443d91210ada33dc1f68a8e808b34a43048070805f005c30b829904aa096401f80ad063234a4017804500be122c038c55b05da01be00980c10afe0de4511405f806e062c30440459ab206b43c887ca805f004c6ae84510bbe067200bc013049e095412c803f1a5200bc33d875b002e327c665855d08863acc10c8cef02b20dfc3bd401784b209541278017005e4a1c02f875b1d66110c038846d0cd100be00b802f1ffa01bc1278259007e01c41bb86090ab60744176402f805e00fc022406f802e0a6401782591a52093c12a803f06ba3f4c25484d90b16124c458806f011a021c16d809080df01bc66640918026025c5c783950dae09c42f580b3017209bc58f408d811a3392043cd0500de021c16d808d99ce10fc64640878742025c034857f06fa118c84885eb016609bc591406f99a610fc6454069831a071c8488b7f1d9a2c62017c0870886004c00b808d05323acc034824704b234a41278255012e117c02d802f0afe0f345c5806f19990236043875b0885021e0438eb304b234a412780970eb600bc0a9805a810f3acc12c8017049e01c40b840739922322c289834d0fda30e2038c01309c6136c3988691033a10a421e846500e240942f085ad0c6901a6759825904aa093c02d8cef1a52025c0ac83cd08861d6c017405f853239da02cc25519ed01167598fd28067004c060402f8026091c27d819d212208aa00bc01304b234a41278097005e1d6c00b824709f6067476680c50172118a017c259002e3acc22181d100b5005e759803f23bd0056111850880274b0402280150066068c00b8013005e01642a685c70b9e2b747bf820b02ee333c89088f51ada1584824402f802a005c019802f16ca153409140598066068c00a8017073e011600a8017006600bc0d18391008a427c3118233012a14c40b78062802b004c00b803303460ff402c83dd002a017c2da8c15183e305c0c48c0080b3004c00b8033005e0ff46a184e5034601641f1812880b300cc0398017005e427c00983fd1a860e94003824500be16e4034844d00b20b3418d4073802e00cc017804503460812019c013010e023400b8013012214cc019823500e60b5c0bb805f002a03fc0b3830500ba0fd4692817302fa18842e585728123004c02f80871bea0494699408d80260d64043c01500be074a039c01500be203432980f88067004c00b801500be01ca00bc013002a017c01b839903a600dc1ce8233241a14bc1058007002e02445ae80ea802f19342ab8aed059a2faa009c01700260fd401b80e5006638c484f8df51d560912019c01307ea00dc21d401780260fd41ac80130b4a16dc37786eb00260fd4055801307ea00dc61583e9002703f400983b723ae0ee4809918f002e02347678803006641b40838c8504164b0400a805f02d2021c329927f210e138c14f879d1a9e23643344087a58205a4105808709b6124405783210b9102be8179145088e2fbc5fb805b177607c45424087806e0e4c1058049258216ac26f8c471c1e3dfc14c80fb022500ce00980fd0772023476788030066021c00980fd07720234767880323ae404c8c792c107423acc1ac81a3057637bc89080af0b561154133812f09d61f043e387cd0f46376c3bc813f08d20ca444082951e7e2bd209fc455027e032c16791ec827f0a5402a8b36825f245409f4087802637d401987851005004e0a2816d053a0c4c0bb80fd028a04bc0b6803308f6021c1fe854d219a0a7414f82910b9e1f6c1038eef002614f2043c2330b8202442db83fd0dd605bc3e584551db605cc7a1814103ce0284137808682df08cc019849d1d2a05dc7568531045105b6097814505ea00dc14f820b0c12393c0338e4502d216bc11981bb07263d2c19080670092079408984a31d120d2c235842e82d30e7401b412f828a3acc09792c101fa005402f92670da20a74148829f06b20aec0d18eb320da0d1c1d08df5046644843e584550282324c15b8f43014211ec0f38c6118f20f5c1378a0d167e0d6a0a2c0fd002a05120a7ca5f059a29fa097c05f0dce0cfa035c16900d5044e5b282b11096099c11240fb84161b442da844f113a06bc54782cd058e1b7420d83a31ce222dc08984ea8087131418a403b816e037200ac0150076112c058801500760ddc015403b807600541ce8255002a1824727801504160fd4021809701f6053c7858213088631542d78ecf05e612943ce812f19f1053e2c6801481f712a4727801504160fd4021809700be16d41cc80b1088610a42718c550b1a137c042843520aa03ec338828f08b204bc64f8e1319fa3ccc679412f889e125c133827081f731ec2d780d0802b00ec00a408788aa099c152851d0ed603ec5944015825e448400a808702e613a2094cc2b0489021e00a8251070e2a7200ac173008610f4058808701063b3c6fa8015025200fc12a86ef1b7a156c3138108802b04bc6fa85af0162021422181a3068e017c2da80cb002a470406882d706b2156c1fa8280825f3acc0a7804309c604bc0a7805f1db6110c236414f82e604be01f8176823f155c3264113949222d45ad40ff987a065465740fb817602e459f82cf1379030e30a85d6815f1b4489a847e81330f2c1d5407fa5821492039cc2d21f6) (ReplayFast.packedGroup 6 0x18241bb82130072078c74581551ce2437428b8f151d123a941f883a100b604d40a8809d007a313204ec61b084603847c181a5032d016e1d9802280730024150860904260a7c1bb800520da012401c8d2321a63fa4752805b1096029c1fd86190139029e21a83c70349027644e811280b70024150860904260a7c8368fe91d4a019c1bb86170a9210dc77d800920da1cc47e940398012182414f8005001600e43058001011e41dc12d40398012182415080cb0366023a004c03920da477c0048005007202748b681e10c120e748e080670016016c5dd8d29033a069c2bf83fb09522fdc3278e7f090a2e2204ec1690ca5022e40486691976016a01cc08b02410026004808b00120934151860920da3854233846b001209340338135209a0924120856f02aa499493b85e5036e0d1473184d1027d002604e8291001600c40048445007204cc78580a6801341b40b4800882670e8c2224121801600c2053c26f04d61b34744409d800a002c12d402f805e0482030cdf5004d00b636f90970f8e1fc46ed87c10ed2380c3e68183096207f42cb81270172151c27b8e1b0712118478f8fef20c600b428c807b013a142c053806081871d6c09980c306322f32061c0c30267064409981630eb6484c022816103ea161c56a92071e3e004459841638eb6484c0b1854482670b2c0b1832702661d6c2a24133803606443718cd905ea161c3ad88ab115a0044552829303850046008813324ce07161218241051a3cda0e1c25d00961dac017809704fd06463ad82852426056c16582a8823f0dfc00b40c38596032a049d10502ee0a841cb800b0062001409691211d924b1c00081530a463bac049800b00022d9475981d280630014954400180360ddc36886df0002185406185270d321a8c93f8ec109520bd41e485331a9200c472b908520c62b2435e8597152e029418783a1075e064455b40018002047c02e8aec823f000456a837700360aa445588ad0dbe1b442758e7f05ea2a3c0a5837106023e4c552400186ee000408f8a2a80030ddc368801b0daa18f41bf8557098e27541cd87c30f8e1e7c6ed87f1000e116c2bf8f97197216241ed85bb00ca0004224411f86ee047c00d800b0db106ee17a8553151d06de8908169210d01b6822806c8027004c25041b380260a9a0d7c0130391035e00980d68033004c00c41ad802607aa0d1c01305e1067600982468037004c00d419780260c2a0cac0130a49063600985e28317004c2b24189802613320bfc013093105f60098bfc82f3004c25741738026438a0b8c0131af90586009816082df004c294416d802630fa0acc0131cc9054e009854e828b004c2aa413f80261bc2097c013080904a60098b8c824b004c4e1412380262ec2086c01317d9041e0098a1e820b004c19940ff8026299a07ec01316ad03ee0098bc881f3004c5ba40ed80262ea2075c0131429039600989d281a3004c4cc40c180262f0a057c013169102ae009820e8153004c0f6409580262fe2048c013148502360098a188113004c432408780262c4a042c01310cd020e0098b688103004c46f407580262382039c01313e101c60098bbe80d3004c546405f80262ce202cc013144101160098bca807f004c5a5403d8eb61a9c35284431bb21d6c22186a70d4a00f427e849b04b6011434888eb228100f63ad869d007a486435386a50a12395401f40458d3a1a447208619077e1d6c022403f876600fa022c0131dfa067201fc0b104b500f600983eb033900be01784b71a5100be0178df51ffa009a017c005005e312a013ceb3096e34a48e0800518960484017801306b204843298005096e34a4836845d22f6156c50f82bd0afe009c3ad81c3133500be1e98d24802f004c10c40058026001412a8259002e1864054824f0eb60b9421e8893016210a401784d10a4e00f427f8cc904520e5a01ec03f05460a3c01e909f1b2a008a01ec03f1af210cc2338df5072d00be0028017049e2a1c40591888053004c15689f48047004c0ce400580260964694802f002e00fc02c800520da37d40118029184234d40b3823502ee178a014c681004f156c0bb91c10ca6288a011cc0b1932129c11a846e800b00bc022805904b234a400b8435049e095401f80051962324434080230a820f340438c968047322c2ae8c9100be01cc011837f006e302a002c02f008a016412c8d29002e10d4127825500e200f466d8d0d0aba00a403a858300be004c014843500ea1efc3be86f50f0e336c2ae80051a3602041d483dd0339001625480970742022495384431f3e067c034800505f2058c18c802680eb0f0c0438d1a80bf144c02f403d9a0a004c12c8d29005e011402c86810a220954127801700e210d4014808307820f0c042803d09a60864058837f00ea0d4c07683850c0a1df42ea82392166165c2b4403d84aa093c00b804504b200bc02c80711a521a0404183c1010e0f0c014803d015a137a01ec0130162067c0db81bf033a163c10c8d13021a383400e87891cd200f4388408781124a9c2218f9f09a606fc9508d19020a35642818791051d02166688089254e110c7cf819f09a6163c9508cd304da3562041c01309f20e141bf821880e300fc235405f8ff61efa022c02f04aa00fc151402f805e005c14c8435049e095412c803f016210f422180750106021481a804522da)) (q (ReplayFast.packedGroup 6 0x7f4000857f11aa2a5c8548ab70cba04f47dd8322818f00b400d80538b0e2b1c2bf8cae805b006c2af802114561d6c5638111017a0bd40108a2b005a26941008e6100360e6c75a87c70fe2005c56a88d5152e033c3c680c7051500b6000805315aa008c00d839b1d6a1f143d98587002e2b1c016857f1fc22b341b58d8480a700843ad8a2a805b0d7c563802302220084515801b07363ad43e387f10f861e7c56a857f11aa2a5c35983a107b20f5404b8347223e02f417a81cd0b0e17142498da315950086003801b07363ad43e38ddb00420334564402180a62adc0c0801b07363ad43e18dfd035204440938a97033e116c0108acf017a2a3c3cf87c50f660bd42c3801706fe000401683a1075e0ec41ec83d70afa0d1c0648aa90592269412983e90f5e23247b984931899032605e82f50192033c000863d07d2037c7bf81ad05464a3c0cc8aca81bf142410f82728193183c143402d817a0bd400b80a50d660d7c1b5836d0a7e0efc14385088043001c446801b002e0dfc1cd888f005a2a5c0298ab71d6a1f043da8ef3074244540c087c71bb61f0c6fe87c50f66000436d80cd121204040d483a71592008405b80f50d660e041af836b1fb5014e05e82f50b0e014c03340bd81be161c00d839b03fa019c0298ab7017a037c2c380670192014e446888f0736006c11f805281bf0c1c55b801b073607f406480bd8eb602f2064cab70036037c1cd4001802e0e6c00089a503ea006c563805d01922b542bf87f500ca1434299887f0b261644065888d111e0dfc7b785f7210e2b2a064c0c9156e032c1cd801b0a4e0bd43ad80df8dbe28ac0c08ed5000d032606480e315aa2b3c06f80ee81c7161c07180ca81df001c33d801b15962b3c25585870afe13646d540df8196006c563858701be28ac18886d915a9037e1cd8001134a07d400d805d1c2e1f0c6fe81831212059c0d440018002005a064c88d111e0e6c00d80df060e014e1498a9680030004065403d8afe001a012c0c900a603bc0e580230322092c0f9803d025e385c3e08769004a04ec7b583751d9a0bdc24040ef825e064412581f3007a051c175405380a603bc15e405382c60d440c8824b03e60bb401e812f1c2e1f0c6fe87c10f6a161c012813b0a4e185402982f506ea1ab484140ef819218f422a40c982c64a1c1a8403d804a04ec0c884b104950096012803d06a203240978191049603bc0798375060619dc0cd82f3046e27543e08e0311820b6409782eb0b2e0c1410b826081e727543e187ff1bfa1f043b484c70cba0bec17183351c4a09d408885f106260a8a064c1910496155c0e5403da50e0bb401e84250322092c0e580c9014e133a064c1cb0322092c743844111820dd2012c2ed004a0d4406f837501924a1c0e540c98322092c0f984c5025e385c3e68779252900960c8824b0aae072c0c8824b13aa1f0c3ff8dfd0f821da426380ef04ba3c641ba812b0a36466c19a82e3216a1d3c064802501e61ca2064c1910496032442f82bc8323058c3ad835082cb21fc17641638b0e04bc36c82ec82a3006c54a8f99157504fe00d8f190db22aea09ac2cf018504ce2828d28822b045482f40399c2e1f0470187c90f9a165c3ea88ed0dbe42442308f1f1c3638bc00f827d05ba0b7c2a38f470072059432082d51bd23e1a01dc04d007504862ac865b0cbe313a08ec36b1191040605083b481b70cec06d83ad082e1bd43cc877d0e7210441a940db867a1df41a9840f081a396205fc6e10b2e13c471782350e8d029e17a852680d705dc01bc009006d019e002825a808301045e681a101f6019c534806b165e3e64003406b80822f340d080fb00ce29a4003810101be2dda033c041179a07fc07d80070996130c45f87c30f8e1e7c3f888d5165e019c2698017004601ac04b83d907424a34359809d86de20b2035c32500cf03ec00381a100822f340ff88bf0f8e1fc446a8b2f0f861ffc26184cb0dbe161c5dd8067176601ac04e83a10a0242ac5bb865d10e60c8c2f8852b0926473a04ec5b1019e001c2c3817f03a501ae07d800700822f340ff88bf0f8e1fc446a8b2f1776019c5d985b1019e1f0c3cf84c3099604fc2c38097220e0f6c1ec8b9d068e0e84359836b1b5607040df8dcb1b45019e07d800700822f340ff88bf0f8e1fc426586df2421010602080fb000e00f45dd81a1024e2cbc06f8b77097a068405080fb03fe385c3e18dfd03023b7436f880f023a045c09387c70fe2376c3cf87c50f66121c47388e501b6377c06681d9016a02dc0248bb30dee1c04007827b0e9e016c2be85792166105c1eb83470692094c5ce80670b7e14cc81f84731b9a2f02033c7c10ed21f143d988e711ca03ec35f86bd0b2611d4173873b178209dc1b58f7f16b1016e70b87c30f3e1f542c8841707b100f62c384d1114d00e62cb80b903b602fa004c0050012002c01c863d013a0a7c15080a7031601ac0338377042615bc0f18e7102aa43747448f0d043e0a3428786c51d3a016c09a8151007a17a4626842302420b342e181a51b5214ec07f4121834a28ac0dd8cd8807b00f48a5406b888a01aa089c0e505b2168c4db40e185a20b1c07282d91e3e26da053c0390c7a0124304916d06ee212c31e82b102da24245b2409d8532002201cc009053245b401c408381060b14083403980120a7c15080050016) (ReplayFast.packedGroup 6 0x3c7c06b400d802a007c04b8049090e05840108587001a1b44007807d09da1f1c3f8800720de028407f8a6b008215fc52f91c31b5614cc06983ff03a5003e00680150002001c03a805507dd003600a801f00020ddc007847f004a056c85583830cba04142008403033e025c003910b0afe130c43f822d0f821f348e18b810b22164c17a87690a6e345419b85f7169a1cec38a87630146003403b807900f64a2483d82e6801f097400f809702c207f402a804d01aa13b43e087c70ed21fc44fa8073109a213c85589d90cba001c2bf887f013608b42dd8b810b22164c17a85371a2a27ac2fb873b0ea2003c11d81850e0a03dc173404183fa16547c0840b0c62141c04c401582c20084000804100fa07f474d80a5002e01b404f80450246033c003910b0f8a1f1c3968ddb01ba03640ec809701020ec41d7801501670ddc039401582d60444162831f0ee203f425990df0029027e003807d240e1f1c6ed80d9012e1fc41a180b70166000402080a5002e01b40b08e9b03fa027c063802301020e841d880c9069e15fc06680df86ee27d2066c0211fae18bc10e87ee819312a4290905a818f025c1bf8587068e0f441e785bb004614dc04083e91b0a1cf42a1877d06a630d46d58493037a368a036c37f02c23a6c0fe858701fe297c5358875240e0d0c06787c7016e001c20d87f100da15fc43f8ddf00ca14dc29a8591012e027c04083a107d20d3c6c280bd8e7a0ce42a185f703d1029603e8041014a03fc51e80b9068502961018c188083010403ec00700eb056c08280718b0e1b62020c16100e900b62c380298db2001a010c00100e20b44016807103f200a487887c71bb61f1439680170002010447288e703422eec01d8bc500aa0ba425580a501b2076405a85bd004205aa038c02d0dbe00a400b800100e202f402088e511ce06840ff8bbb178a12ac75a87c11e3e1e8c3da8b2f018e14dc29a80c902aa03345e08e7d08122ddc0ea835f00fa2ecc06786b31f420e842468a6880fb10242558eb50f8e376c01d87f10f821ed43d186df166e3f340e386d32422014403e8121096a123c0c3905e819b06848c08f7f20562eca064c001005a005c03880bd00522eec0ff86df034201045e284ab1d6a3c7c59780c70a6a14dc3e387f10f821ed43d187c50f66239c4728b5906aa2f040ab80c91766165484786d306be120c9088121056503260208bc50052005c0678f73023a032436280e911ee196c332904503ba2f347ea8b76818f06840208bc509563ad43e387f10f821ed43e287b3210a0bfc5d980cf018e2d640648355178103267b9811d01d2101c15540c780822f140aa9181178239f425a8b771f4229a205ec02d0052000429d80bd066e031c1ef80070f8a1f1c40387f1019a03240ad40cd8bf615fc1fc8f38819302f4000802d00520cdc06383df0f8e1fc428f8357058e0a0c2c38321038a019a063c4bf0982056c3ad8256817b001c01480bd097a127c26285ee817b07f401680010a7601c401480171c2e1fd483187c50f8e15f42bc86bf0b261ecc6ed803b017a027c050809b00460b1c8ff800914c221d443b8a490bea460439d8a63029a003a004c009226902f601680011bbe01240388029002e44d429d91ff058e377c02486df017a14ec8318593210a07f41bf814f10ea298452485f523020ce425c8a62817b46742c44071805a1b7c014800108fe27cc012884d109e27ac903853b0f8e41848ff8ddb0fe216442c985f50bf617f401d8c7f0e76313c4fa84bd0eb626440808909014202d40288589022e003a014c02d000201c405e853b0052032401289e9210a031c00340c980020b4405e4029817a00041688007017a00b4000853b00e2009406380290fe9031e03884c5098626443ad89f4805301c400b8007017a00a48c089a0805301c4014802d0af215f4427884d004a02f436e80010a7611fc4f692071f1a47fc30f87c50f8e164c3ad81410f66376c26281011212028401d81d9016a01442e68588817b01c423f802d002e00040d089f300aa001c052c041178a1b7c0d09089095a24243e08f1f1bbe226c53487b5165e025c05981d701762ecc04083a110263bcc5e68f4f16ed02062d885870d6605fc1c984ee80e300dc890406d8b7615fc0ad890914d5014e0508006805b01c4029802d002e014c038806d01fe0204056813881030c7c085406d80da03ea03ac007008707f4021407181f605cc000405381f6014c07f8033026e080476c816c80a7000407d86dd02e6014c0b6806d00e2187c0ce84c1020a44043e18dfd0f8a1ecc0fe82351cda17ec022848501f206040768101035207642b1406d820a44043e38ddb1972001a029c01701f6041488087c10f4601d40408e5d02ae05b46bc90fd02be46047bf878b01f2048c1af8f2701760f8402283a1014a0c5a016c0492241008608d8114800315440108a2b0eb6001c01680bd15aa006c1cd8eb50f8e1fc446a800100da2a5a016c01b15aa00b402940bd800e2b540638acf0192196c016801b07363ad43e387f1017a0bd42c381fd002e15fc46a802319660c8c54b80cf0b621acc26c817f0be20dac1a240c9804228ac00d839b1d6a1f1c3f887c10f46161c56386d30afe23545648a97019e16c46d5817f0382074a063cad5018e001c000cad5004228ac00d839b1d6a1f1c3f880bd05ea))) (q (q (ReplayFast.packedGroup 6 0xbb2015c18d1a51008696380208053049c5764021a50e006c01e801f0b2e05944da401f804200ac0168045003e4a1c021803f008200a44849213148d010e014804300e20492021c01f0b0e011402a86d9005a1b5c02192130121007e014801f0092011405789c500aa011a024c587003e02bc36c8028808f24240618a44808b00f4014801f05c200b49438367015221fc35e822d05ea277200fc0290056013400f802b008a00b42188d290afe4a1c020402ba58e00b200fc02d0052007c05486dd00860c64048401f803e14ec0168319005200ac1b481f3098a385c3e387f10b7615fc3a98366805700a401683191212180c3a98a46803f18f4015853b003e00ac02682d1108e00f41bf804907ba14ec016920723fe41841a187c50f8e1afc2c8859303b202dc02387b30fe216ec288807f138211dc46e8474809b0b440124049805614ec1688025035626f2023c2d1058e044a015c2d10249007e015801e808b02a402a812480830d9c02a89c6807b07f40fc80248053017c1b2802100820bb41688b3b007a19340f7802d250e2cf4079802916310106016908b004200b459d8041018a0b1c3d48b0e8083017c29d836523fe17ec3a98b3c807b0c64016c0010042005c01682cb057e0b340928087015e4a641bb820902de3362016c5871a5200040168021007a15fc917864d05960ddc176403d807a0004370802d00422cf40208a470142010c2628589059601240888177138d01061658377138d00f60008017005a00843ad80410c9a00f41668b3a807b149c01e82f522120312020c017000200b40fd80410a4e0bd477087770f92385c01e84bd01890106016875b00021b8401082bf059a2bd458a8a450992028426291c5164100b6000802101520d9408f8341001634a42bf8367059a082417040218082000401680cb00422a943ad8a25008a39fc17b82c3152a1214549404580ba2a6a010c01b0b0e0082020c047018a0104512858700361b7c1fb8313008a2a943a982e5133e2a6c20e84a90086059c2c44045808e031402280cb008228941fb81fd003603cc54a82d315260b24244899e808f011c963899e808f0fdc00d86df008228942608119083a1622016c02d0002011c51280418b0e34a400d875b0081011e02280c50aae130455280a71cfd00b637692871d42422c552802d133d01160229213008a4a1c552804706fe10d431e83f703fa006c36f8a25098e275407987c3152a1e7c5ea899f15361074021887f0afe0f6c02786bd0fea13d4191404787ee07f400d86df15324a1c5529213144a03cc54a8bd50606267c0158f1100ae179c0e74045802e161c6948001003600f4020caa50afe2a6a01ec5870a4e18342e8402d87ee006c5128557000207d40798a9500530c0c4ee40218db22a6a00fc14518390066000876105de235c2a2401382d2004a00ac62705962a3a009c54b001637d400280190542005489a8ccf2242082401880130c5218b471d8e550b02138402340138a96006400a8ccf0bb60a740058031258e0824890913505420a5c0028df50026107c23e808a803300140bb8063001637d43844015800a002c14b885f00620a7400a81af0ace004a00ac41f0032342c3b0401385423b041f2800b00620a5c002854b1bea06bc0bd8243118a15dc0d19045085a10840d38142801f006c04182d1058e0392006c01b112a0f140258a9a801312144d1400380060ddc01989a70a7205146934003801a004c00487cb092a003c00a81b1015a11c489181b900061e4415a8633053601840814015801e002418f8013092a1f2c00680151b8e437c71d8415052e0a840c58026802b003c00487cb002600340da801505420a5c0c58027073e427c1cb401582621d646e0815d0f22090483c8297077a054c1ae8818802704f4007c17500162b7401980010eb634a4037857f026900362d981950f95001e0c48d28800300842a48001001a170c26f8d248003000400a815a8003003c00b800d02c2161c00092070f821f1c3d187b51bb6005400f8bc7000e08343698bb500520e84359801306de0e4c04b90cf1bc227d2014c1fd02c23bcc5bc830d236627d432c82e903ae284200ac02d001d004e359838f03a5003e0068161008a03040bc800f0742041400080131bc202ca009c0070b0e025c685400f820a07f47e887c71bb61f043da8ef3102603e40eb830d002601ca006c0170b0e010400680290209003600681610b0e07f40078d2909da1f1c6ed803d0661003e00a8001009a014402a81fd0082003c006848702c2161c029851d132201cc42689e9240e118c3e180b5000e1e7c261857f07b20f6c02d83a1068e03c4359809d03a5014e00a8001009a01440fe8041001e00341bf802106ee03fc43a920708c61f143e181d9016a02ec3d9879f14be0cbc003841b14c615fc43f91c300ca0f641ed86bf0b22164c29b80bd01b611e2020c00f002a00040ad8a6b00aa037a007c00d002a01240b08001001e01140ad846300aa075c4fa8007233a36e2007c4c700fa003c2c38d29001a0584138803d8172035a007c00d00fa131c0cf80150092058400080070bb2162417a8111215205dc26b400d80fa0004006801f00a6003a00fc161008a056c5988d69240d003e2c38d29001e00f4082400f802a161c0068d290002015400780b301fd003e0b081fd09da) (ReplayFast.packedGroup 5 0x21e43708ee303021f6c1f88a230b2a02ec3b98a1707420f9a006c03702ee0a840058031025a009c1cb839f25760034229400984ba0022008c011003d00ae1b1801e80530a3400f402590ba007a011cd9f003d0086766801e8037088400f40198486007a007c241003d0036134801e80130004001800905960092004c01f0012000c05c8597017e08bc118838c80130024006810710be0062006c0190012003442f80aa801b006442f801f00320034004803d000602540a4800f05a604a400d8069006a05f47878372803702e401e81810e0a1c741b94019806618240018017183208d40098d26801b00340018019002d003600f8009001a000c01e80ab06e61c7400787a31efe0d7c781810d06d6005a00cc01302be023a006c0170046002408380031ba246040ef80e51bda0afc000400980060b440128003003e02e42d080090112021436e863d007a44043e287c10f8e00cc07087b3100e380c6ed926500760cc406e80eb012e014411782350c3e3b2c132825f0c8e166c2ce807b05da0284068831d00b217ec2fc85f3033a1ce419c83250e0246e4209808c801300f400f8597000614ec7c64007811e000e0018319000d000e0018007001a0064010801b0daa07e42c384bb0f8e1fc40048f1914521974326801b045a0bd4033828d1b3d002600d801f11aa0022010c021003600640068587000e484c09940218006032c00c858700360b2436c8aac80330084003800d063228ea006c021001a006417a82a90036161c003800315da049c00f885f00ce032c6cf82c9051a2ad200cc021001a006456181810552006c36f8ed515d90066010800d0552006c0038f190052007a006c00303f2161c003801b001a0f1444a889713aa03cc09f802b02a1003600d86d50afe001c00181f9001a4a5c00f80a100ba067c2c389d50f86169c3cf8313068e0f6403383a1048202c40e9400d803615fc28d837b1e32236c00f40078002008400383c515da48bc3b0864d001a086c66c400d8006167c00640078b0e000c00081f70036008402e8e170f82380c73f82f5000e2a3c22b8067046e08fc70d801e800f000c00081f7033e017401082cf1cfe006c0038039003e0bd406582c10b0e00b40088018805b017400d8309031e167c11f91b31d4a2ad40c986590d8615fc30183230a6617c407340078042161c003400d912e0032010d2870642000400185270c71002600d83bb10e221bc0254003803600f40018021005a262478c8009134500b618c800280570c0c0a5801e801303cc94389b48007000c01682f50a4e161c0154003805a000400187cb13120bf417b8009136900b60008e7f00ba)) (q (ReplayFast.packedGroup 3 0x418992c7000e002c033800500133a541cf8ead257600a2002ceb3006e00049638007000a4aec017839e800b421c0008313250e008c012832b001e00640ee81df006e00a4311800505321844284801b003a043c926839e800b00dc0008313258e000c0848023004a00a49439087001634a41578681256608d46104001801200dc01080030212007c003800500163a541cf8ead257600440004009a59e007a002cd7f003d000600080050016152400a80090055008600f806b0542194a00fc01f001a002200fc00d000e002c00287cb006600a4015926700ce00840018001028211546c082f506420a4416582cd052a) (q (ReplayFast.packedGroup 1 0x1400180010026056488240058002004c0ac81711d06024a000c037000a0a840068003011e000495d8027073d00060008313004a009c0044005806e) (ReplayFast.packedGroup 0 0xb800102d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29512 : (runProg 6 (evenMask 217) (s29512,get4 s29512 0) p29512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h40 h44 h48 h82 h86 h88 h90 h92 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),(R Z5022 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z6717 u24 24) u88 88),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,(R Z2989 u26 26)⟩,⟨⟨(R u1 Z213 1),Z4164,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),Z5173,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7032,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3195⟩,⟨⟨(R u65 Z440 65),Z4644,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1527 90),(R Z5304 u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2532 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3325⟩,⟨⟨(R u15 Z621 15),Z4887,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1821,(R Z5673 u102 102),Z1821,Z1821⟩,⟨(R Z2775 u22 22),(R (R Z7787 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z962,Z5055,Z962,Z962⟩,⟨Z2115,(R (R Z6805 u24 24) u88 88),Z2115,Z2115⟩,(R u63 Z3025 63)⟩,⟨⟨Z262,(R Z4236 u84 84),Z262,Z262⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5219 u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2343 u111 111),Z7128,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3218⟩,⟨⟨Z481,Z4740,Z481,Z481⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5452,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2622 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3397⟩,⟨⟨Z688,(R Z4924 u84 84),Z688,Z688⟩,⟨Z1871,(R Z5717 u102 102),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R (R Z7834 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),Z5095,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2146,Z6929,Z2146,Z2146⟩,(R u28 Z3080 28)⟩,⟨⟨(R u79 Z331 79),Z4472,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 Z1400 28),(R Z5256 u84 84),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u48 Z2361 48),(R (R Z7317 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z512,(R Z4773 u84 84),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5487,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2668,Z7693,Z2668,Z2668⟩,Z3501⟩,⟨⟨Z715,Z4960,Z715,Z715⟩,⟨Z1929,Z5741,Z1929,Z1929⟩,(R (R Z2885 u24 24) u40 40),Z3758⟩⟩,⟨⟨⟨Z165,Z4096,Z165,Z165⟩,⟨(R (R Z1151 u24 24) u31 31),Z5141,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2182,Z6997,Z2182,Z2182⟩,(R u63 Z3137 63)⟩,⟨⟨Z380,Z4543,Z380,Z380⟩,⟨(R Z1468 u31 31),(R (R Z5277 u84 84) u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2399 u102 102),(R (R Z7480 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z557 79),Z4836,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1770,Z5615,Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R (R Z7743 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩,⟨⟨(R u79 Z744 79),Z5000,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5799 u102 102),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,(R u113 Z2946 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z790 79),(R Z5027 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2084,Z6729,Z2084,Z2084⟩,Z2994⟩,⟨⟨(R u65 Z227 65),(R Z4204 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1267 90),Z5185,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2300,(R (R Z7063 u44 44) u108 108),Z2300,Z2300⟩,Z3200⟩,⟨⟨(R u65 Z449 65),Z4664,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1532 90),(R Z5311 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z7528 u24 24) u88 88),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3341⟩,⟨⟨(R u15 Z634 15),(R Z4904 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5691,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u86 Z2788 86),Z7792,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3984 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5061 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2125,Z6846,Z2125,Z2125⟩,(R u127 Z3045 127)⟩,⟨⟨Z275,(R Z4248 u84 84),Z275,Z275⟩,⟨(R u28 Z1349 28),(R Z5236 u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2348,(R (R Z7158 u44 44) u108 108),Z2348,Z2348⟩,Z3223⟩,⟨⟨(R Z485 u26 26),Z4748,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1630 u24 24) u31 31),Z5456,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2633 113),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3418⟩,⟨⟨Z693,(R (R Z4928 u84 84) u102 102),Z693,Z693⟩,⟨Z1894,(R Z5722 u102 102),Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R (R Z7843 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3684⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,⟨(R u86 Z1059 86),Z5116,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2156,(R (R Z6951 u24 24) u88 88),Z2156,Z2156⟩,Z3099⟩,⟨⟨(R u79 Z341 79),Z4488,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1404 28),(R Z5260 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2365,Z7395,Z2365,Z2365⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z519 15),(R Z4778 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1723,Z5506,Z1723,Z1723⟩,⟨Z2679,Z7708,Z2679,Z2679⟩,Z3519⟩,⟨⟨Z720,Z4979,Z720,Z720⟩,⟨Z1933,Z5750,Z1933,Z1933⟩,Z2896,Z3762⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,⟨Z1168,Z5146,Z1168,Z1168⟩,⟨Z2187,(R (R Z7004 u44 44) u108 108),Z2187,Z2187⟩,(R u127 Z3152 127)⟩,⟨⟨(R u104 Z392 104),Z4548,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1478,(R (R Z5282 u84 84) u102 102),Z1478,Z1478⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u28 Z582 28),Z4847,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1789,Z5650,Z1789,Z1789⟩,⟨(R u113 Z2733 113),(R (R Z7754 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3589⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5004,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u104 Z2004 104),(R Z5810 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u113 Z2955 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5040,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2093,(R (R Z6793 u24 24) u88 88),Z2093,Z2093⟩,(R u90 Z3001 90)⟩,⟨⟨(R u65 Z238 65),(R Z4212 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5192,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2319 u47 47),(R (R Z7085 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3209⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨Z1536,Z5436,Z1536,Z1536⟩,⟨(R u49 Z2546 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3357⟩,⟨⟨(R u79 Z648 79),Z4910,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1850 104),Z5707,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2808 63),(R (R Z7808 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z979 28),(R Z5065 u84 84),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2134,(R (R Z6874 u44 44) u108 108),Z2134,Z2134⟩,(R u127 Z3056 127)⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4328,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1382,(R Z5244 u84 84),Z1382,Z1382⟩,⟨(R u48 Z2352 48),(R (R Z7166 u44 44) u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3227⟩,⟨⟨(R u90 Z491 90),Z4753,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1656 u88 88) u95 95),Z5463,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨Z2645,(R (R Z7563 u24 24) u88 88),Z2645,Z2645⟩,Z3452⟩,⟨⟨Z702,(R Z4934 u84 84),Z702,Z702⟩,⟨Z1912,Z5729,Z1912,Z1912⟩,⟨(R u127 Z2852 127),(R (R Z7847 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3718⟩⟩,⟨⟨⟨Z153,Z4080,Z153,Z153⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5128,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2168,(R (R Z6957 u24 24) u88 88),Z2168,Z2168⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨Z349,(R Z4517 u102 102),Z349,Z349⟩,⟨(R u28 Z1414 28),(R Z5265 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2380,(R (R Z7403 u24 24) u88 88),Z2380,Z2380⟩,Z3264⟩,⟨⟨(R u79 Z539 79),(R Z4783 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1735,Z5598,Z1735,Z1735⟩,⟨(R (R Z2696 u84 84) u114 114),(R (R Z7724 u44 44) u108 108),(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,Z3525⟩,⟨⟨(R u15 Z727 15),Z4984,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1943,(R Z5759 u102 102),Z1943,Z1943⟩,(R Z2907 u88 88),Z3767⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4123 u84 84),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5155,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R Z2210 u44 44) u47 47),Z7014,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u127 Z3163 127)⟩,⟨⟨Z406,(R Z4596 u102 102),Z406,Z406⟩,⟨(R Z1496 u95 95),(R Z5289 u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2513 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,(R Z3316 u112 112)⟩,⟨⟨(R Z612 u92 92),Z4852,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1799,Z5655,Z1799,Z1799⟩,⟨(R u113 Z2744 113),(R (R Z7761 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3613⟩,⟨⟨(R u15 Z761 15),Z5009,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2010 104),Z5846,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2965,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5048,Z940,Z940⟩,⟨Z2108,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2108,Z2108⟩,(R u90 Z3010 90)⟩,⟨⟨Z249,(R (R Z4220 u84 84) u102 102),Z249,Z249⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5212 u84 84),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2329,(R (R Z7092 u24 24) u88 88),Z2329,Z2329⟩,Z3213⟩,⟨⟨Z472,(R Z4734 u84 84),Z472,Z472⟩,⟨(R u86 Z1540 86),(R Z5445 u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2598 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3378⟩,⟨⟨(R u79 Z659 79),Z4918,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1857 104),Z5711,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2820 63),Z7812,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1044 u22 22),(R Z5071 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2142,(R (R Z6887 u24 24) u88 88),Z2142,Z2142⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z308 15),Z4428,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5248 u84 84),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2357,(R (R Z7310 u24 24) u88 88),Z2357,Z2357⟩,(R u63 Z3234 63)⟩,⟨⟨Z498,Z4767,Z498,Z498⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5478 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2664,(R (R Z7583 u44 44) u108 108),Z2664,Z2664⟩,Z3465⟩,⟨⟨Z708,Z4955,Z708,Z708⟩,⟨(R Z1919 u102 102),Z5735,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2880 u40 40),Z3737⟩⟩,⟨⟨⟨Z160,(R Z4088 u102 102),Z160,Z160⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5136,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2172,Z6988,Z2172,Z2172⟩,Z3124⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4528,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1447,(R Z5270 u84 84),Z1447,Z1447⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7408 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z550 79),Z4810,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),Z5606,(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2705 49),Z7735,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3553⟩,⟨⟨(R u15 Z735 15),Z4991,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1948 u40 40),Z5772,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u49 Z2921 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4148,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1254,(R Z5162 u102 102),Z1254,Z1254⟩,⟨(R Z2215 u47 47),(R (R Z7028 u44 44) u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3175⟩,⟨⟨(R u1 Z424 1),(R Z4620 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1504,(R Z5295 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3320⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4866,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1814,Z5662,Z1814,Z1814⟩,⟨Z2756,Z7766,Z2756,Z2756⟩,Z3619⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5018,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 Z2066 104),Z5860,(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2976,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z5023 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6721,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R Z2990 u26 26)⟩,⟨⟨(R u65 Z221 65),Z4180,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1262 90),Z5175,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7034,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3196⟩,⟨⟨(R u65 Z441 65),Z4648,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1528 86),(R Z5305 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2534 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3326⟩,⟨⟨(R u15 Z622 15),Z4888,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1822,(R Z5677 u102 102),Z1822,Z1822⟩,⟨(R Z2776 u22 22),(R (R Z7788 u44 44) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3938 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z963,Z5056,Z963,Z963⟩,⟨Z2116,(R (R Z6834 u44 44) u108 108),Z2116,Z2116⟩,(R u63 Z3031 63)⟩,⟨⟨(R Z268 u22 22),(R Z4241 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5220 u84 84),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R Z2344 u111 111),(R (R Z7132 u44 44) u108 108),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3219⟩,⟨⟨(R Z482 u26 26),(R Z4742 u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1545 90),Z5453,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2623 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3399⟩,⟨⟨Z689,(R Z4925 u84 84),Z689,Z689⟩,⟨Z1873,(R Z5718 u102 102),Z1873,Z1873⟩,⟨(R u127 Z2837 127),(R (R Z7835 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),Z5099,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2153,(R (R Z6946 u24 24) u88 88),Z2153,Z2153⟩,(R u28 Z3084 28)⟩,⟨⟨(R u79 Z334 79),Z4476,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 Z1401 28),(R Z5257 u84 84),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u48 Z2362 48),(R (R Z7319 u24 24) u88 88),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z513 15),(R Z4774 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5491,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2670,Z7695,Z2670,Z2670⟩,Z3503⟩,⟨⟨Z716,Z4963,Z716,Z716⟩,⟨Z1930,Z5744,Z1930,Z1930⟩,Z2886,Z3759⟩⟩,⟨⟨⟨Z172,Z4100,Z172,Z172⟩,⟨(R (R Z1153 u24 24) u31 31),Z5142,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2183 u108 108),Z6998,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u104 Z383 104),Z4544,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1470 u31 31),(R (R Z5278 u84 84) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7490 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z565,Z4838,Z565,Z565⟩,⟨Z1772,Z5616,Z1772,Z1772⟩,⟨(R u113 Z2727 113),Z7744,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩,⟨⟨(R u79 Z747 79),Z5001,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5800 u102 102),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u113 Z2947 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),(R Z5028 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2087,(R (R Z6734 u24 24) u88 88),Z2087,Z2087⟩,(R u90 Z2995 90)⟩,⟨⟨(R u65 Z232 65),(R Z4208 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1268 90),Z5186,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2316 u47 47),(R (R Z7068 u24 24) u88 88),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3201⟩,⟨⟨(R u65 Z450 65),Z4668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1533 90),(R Z5312 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2542 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3351⟩,⟨⟨(R u79 Z645 79),Z4906,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5692,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u86 Z2794 86),(R (R Z7803 u44 44) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5062 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2128,(R (R Z6851 u44 44) u108 108),Z2128,Z2128⟩,(R u127 Z3049 127)⟩,⟨⟨(R u86 Z276 86),(R Z4249 u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u28 Z1350 28),(R Z5237 u84 84),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u48 Z2349 48),Z7161,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3224⟩,⟨⟨Z486,Z4749,Z486,Z486⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),Z5457,(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2634 113),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3420⟩,⟨⟨Z694,(R Z4929 u84 84),Z694,Z694⟩,⟨Z1896,(R Z5723 u102 102),Z1896,Z1896⟩,⟨(R u127 Z2847 127),(R (R Z7844 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3688⟩⟩,⟨⟨⟨Z146,Z4076,Z146,Z146⟩,⟨(R Z1075 u81 81),Z5117,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2158 u44 44),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3108⟩,⟨⟨(R u79 Z343 79),Z4496,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1411 28),(R Z5261 u84 84),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2366,(R (R Z7400 u24 24) u88 88),Z2366,Z2366⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z524 15),(R Z4779 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1729,Z5507,Z1729,Z1729⟩,⟨Z2681,Z7710,Z2681,Z2681⟩,Z3521⟩,⟨⟨Z721,Z4980,Z721,Z721⟩,⟨Z1934,Z5751,Z1934,Z1934⟩,(R u104 Z2897 104),Z3763⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4116,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5147,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2188 u108 108),(R (R Z7011 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u104 Z394 104),Z4552,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1491,(R (R Z5283 u84 84) u102 102),Z1491,Z1491⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z7497 u24 24) u88 88),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z587 u44 44),Z4848,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1796,Z5652,Z1796,Z1796⟩,⟨(R u113 Z2738 113),Z7755,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3591⟩,⟨⟨Z758,Z5005,Z758,Z758⟩,⟨(R u104 Z2006 104),(R Z5816 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u113 Z2956 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5041,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R (R Z6795 u24 24) u88 88),Z2096,Z2096⟩,Z3003⟩,⟨⟨(R u65 Z239 65),(R Z4216 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1320 90),(R Z5209 u84 84),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2326,(R (R Z7086 u24 24) u88 88),Z2326,Z2326⟩,Z3210⟩,⟨⟨Z460,Z4724,Z460,Z460⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5440,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2547 49),(R (R Z7540 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3359⟩,⟨⟨(R u79 Z656 79),Z4911,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1851 104),(R Z5708 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2811 63),(R (R Z7809 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R Z5066 u84 84),Z980,Z980⟩,⟨Z2135,(R (R Z6875 u44 44) u108 108),Z2135,Z2135⟩,(R u127 Z3057 127)⟩,⟨⟨Z300,Z4344,Z300,Z300⟩,⟨Z1387,(R Z5245 u84 84),Z1387,Z1387⟩,⟨Z2353,Z7168,Z2353,Z2353⟩,Z3228⟩,⟨⟨Z492,Z4756,Z492,Z492⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),Z5466,(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨Z2647,(R (R Z7564 u24 24) u88 88),Z2647,Z2647⟩,Z3456⟩,⟨⟨Z703,(R Z4935 u84 84),Z703,Z703⟩,⟨Z1913,Z5730,Z1913,Z1913⟩,⟨Z2855,(R (R Z7848 u44 44) u108 108),Z2855,Z2855⟩,Z3719⟩⟩,⟨⟨⟨Z154,Z4084,Z154,Z154⟩,⟨(R u86 Z1112 86),(R Z5129 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2169,(R (R Z6958 u24 24) u88 88),Z2169,Z2169⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨Z353,(R Z4519 u102 102),Z353,Z353⟩,⟨(R u28 (R Z1415 u26 26) 28),(R Z5266 u84 84),(R u28 (R Z1415 u26 26) 28),(R u28 (R Z1415 u26 26) 28)⟩,⟨Z2381,(R (R Z7405 u24 24) u88 88),Z2381,Z2381⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z543 79),Z4802,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1736,(R Z5599 u102 102),Z1736,Z1736⟩,⟨(R (R Z2697 u84 84) u114 114),(R (R Z7725 u44 44) u108 108),(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩,Z3536⟩,⟨⟨(R u15 Z728 15),Z4988,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1944,(R Z5760 u102 102),Z1944,Z1944⟩,Z2912,Z3769⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R Z4124 u84 84),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨(R Z1181 u95 95),Z5156,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2211 u44 44) u47 47),Z7015,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z414 1),(R Z4600 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1497 u95 95),(R Z5290 u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2514 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3317⟩,⟨⟨(R Z613 u108 108),Z4856,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1800,Z5656,Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R (R Z7762 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3614⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5010,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z2029 u111 111),Z5850,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z2966,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5049,Z941,Z941⟩,⟨Z2110,(R (R Z6802 u24 24) u88 88),Z2110,Z2110⟩,(R Z3012 u114 114)⟩,⟨⟨Z251,(R Z4224 u84 84),Z251,Z251⟩,⟨(R u90 Z1324 90),(R (R Z5213 u84 84) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2330,(R (R Z7093 u24 24) u88 88),Z2330,Z2330⟩,Z3214⟩,⟨⟨Z474,Z4736,Z474,Z474⟩,⟨(R u86 Z1541 86),Z5446,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2606 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3380⟩,⟨⟨(R u79 Z660 79),Z4919,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1860,Z5714,Z1860,Z1860⟩,⟨(R u63 Z2821 63),Z7815,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R Z5072 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2143,Z6892,Z2143,Z2143⟩,Z3068⟩,⟨⟨(R u15 Z309 15),(R Z4436 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5249 u84 84) u102 102),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2358,(R (R Z7314 u24 24) u88 88),Z2358,Z2358⟩,(R u63 Z3237 63)⟩,⟨⟨(R u90 Z501 90),(R Z4769 u84 84),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5479 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R (R Z7624 u44 44) u108 108),Z2665,Z2665⟩,Z3467⟩,⟨⟨Z709,(R Z4957 u102 102),Z709,Z709⟩,⟨(R Z1920 u102 102),Z5736,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2882 u24 24) u40 40),Z3738⟩⟩,⟨⟨⟨Z161,Z4092,Z161,Z161⟩,⟨(R (R u86 Z1126 86) u88 88),Z5138,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2179,Z6991,Z2179,Z2179⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4532,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1452,(R Z5274 u84 84),Z1452,Z1452⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7410 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z551 79),Z4811,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5607,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u49 Z2706 49),(R (R Z7736 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3555⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4993 u102 102),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1950 u40 40),Z5781,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u49 Z2932 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4152,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1256 u26 26),(R Z5163 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2229,(R (R Z7029 u44 44) u108 108),Z2229,Z2229⟩,Z3177⟩,⟨⟨(R u1 Z426 1),Z4624,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,(R Z5296 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3321⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4869 u102 102),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1815,Z5670,Z1815,Z1815⟩,⟨Z2764,Z7768,Z2764,Z2764⟩,Z3620⟩,⟨⟨(R u15 Z766 15),Z5019,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2075 104),Z5868,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z2977,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R Z5024 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R Z6726 u44 44) u108 108),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,(R Z2991 u26 26)⟩,⟨⟨(R u65 Z225 65),Z4188,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1264 90),Z5176,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2241 u111 111),Z7036,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3197⟩,⟨⟨(R u65 Z446 65),Z4652,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1529,(R Z5306 u84 84),Z1529,Z1529⟩,⟨(R u113 Z2535 113),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3327⟩,⟨⟨(R u15 Z630 15),Z4901,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1828,(R Z5678 u102 102),Z1828,Z1828⟩,⟨(R Z2778 u22 22),(R (R Z7789 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3976,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5058 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2121,Z6840,Z2121,Z2121⟩,(R u63 Z3036 63)⟩,⟨⟨(R Z270 u22 22),(R Z4243 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1341,(R Z5221 u84 84),Z1341,Z1341⟩,⟨(R Z2345 u111 111),Z7139,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3220⟩,⟨⟨(R Z483 u26 26),Z4744,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u86 Z1546 86),Z5454,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2624 113),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3412⟩,⟨⟨Z690,(R Z4926 u84 84),Z690,Z690⟩,⟨Z1874,(R Z5719 u102 102),Z1874,Z1874⟩,⟨(R u127 Z2840 127),(R (R Z7836 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4056 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),Z5100,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2154,(R (R Z6948 u24 24) u88 88),Z2154,Z2154⟩,(R u28 Z3086 28)⟩,⟨⟨(R u79 Z335 79),(R Z4480 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 Z1402 28),(R Z5258 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u48 Z2363 48),(R (R Z7348 u44 44) u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z517 15),(R (R Z4775 u84 84) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5492,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2671,(R (R Z7700 u44 44) u108 108),Z2671,Z2671⟩,Z3505⟩,⟨⟨Z718,Z4964,Z718,Z718⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,(R u104 Z2888 104),Z3760⟩⟩,⟨⟨⟨Z174,Z4109,Z174,Z174⟩,⟨(R (R Z1154 u24 24) u31 31),Z5143,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2184 u108 108),Z6999,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u104 Z386 104),Z4545,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1471 u31 31),(R (R Z5279 u84 84) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R (R Z7491 u24 24) u88 88),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u28 Z573 28),(R Z4840 u102 102),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1783,(R Z5623 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z7745,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3581⟩,⟨⟨(R u79 Z748 79),Z5002,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5801 u102 102),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u113 Z2952 113),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u112 112),Z5034,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2089,Z6777,Z2089,Z2089⟩,Z2997⟩,⟨⟨(R u65 Z233 65),(R Z4209 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1277,Z5190,Z1277,Z1277⟩,⟨(R Z2317 u47 47),(R (R Z7082 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,Z3203⟩,⟨⟨(R u65 Z452 65),Z4672,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1534 86),Z5432,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2543 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3352⟩,⟨⟨(R u79 Z646 79),Z4908,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5705,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2800 u102 102) u114 114),Z7805,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z969 u81 81),(R Z5063 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2130,(R (R Z6858 u44 44) u108 108),Z2130,Z2130⟩,(R u127 Z3050 127)⟩,⟨⟨(R u86 Z281 86),(R Z4251 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u28 Z1351 28),(R (R Z5238 u84 84) u102 102),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u48 Z2350 48),(R (R Z7164 u44 44) u108 108),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3225⟩,⟨⟨(R u90 Z488 90),Z4750,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),Z5461,(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2635 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3434⟩,⟨⟨Z695,(R Z4930 u84 84),Z695,Z695⟩,⟨Z1897,(R Z5724 u102 102),Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R (R Z7845 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩⟩,⟨⟨⟨Z147,Z4077,Z147,Z147⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5118 u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2162 u44 44),(R (R Z6955 u24 24) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u79 Z344 79),Z4512,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 Z1412 28),(R Z5262 u84 84),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2367,(R (R Z7401 u24 24) u88 88),Z2367,Z2367⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z525 15),(R Z4781 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1733,Z5587,Z1733,Z1733⟩,⟨Z2690,(R (R Z7718 u44 44) u108 108),Z2690,Z2690⟩,Z3522⟩,⟨⟨Z722,Z4981,Z722,Z722⟩,⟨Z1941,Z5752,Z1941,Z1941⟩,(R u104 Z2899 104),Z3764⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4120,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5148 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2204,Z7012,Z2204,Z2204⟩,(R u127 Z3154 127)⟩,⟨⟨(R u104 Z397 104),Z4564,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1494 u95 95),(R (R Z5284 u84 84) u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z7498 u24 24) u88 88),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,(R u127 Z3297 127)⟩,⟨⟨Z593,Z4849,Z593,Z593⟩,⟨Z1797,Z5653,Z1797,Z1797⟩,⟨(R u113 Z2739 113),(R (R Z7759 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3596⟩,⟨⟨(R u15 Z759 15),Z5006,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2007 104),Z5835,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u113 Z2958 113),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5044,Z917,Z917⟩,⟨Z2102,(R (R Z6796 u24 24) u88 88),Z2102,Z2102⟩,(R u90 Z3004 90)⟩,⟨⟨Z244,(R (R Z4217 u84 84) u102 102),Z244,Z244⟩,⟨(R u90 Z1321 90),(R Z5210 u84 84),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2327,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z2327,Z2327⟩,Z3211⟩,⟨⟨Z463,Z4728,Z463,Z463⟩,⟨(R u90 Z1538 90),Z5441,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2549 49),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3372⟩,⟨⟨(R u79 Z657 79),(R Z4912 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1854,Z5709,Z1854,Z1854⟩,⟨(R u63 Z2814 63),(R (R Z7810 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z990 28),(R Z5068 u84 84),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2136,(R (R Z6876 u44 44) u108 108),Z2136,Z2136⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z302 15),Z4425,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5246 u84 84),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2355,(R (R Z7307 u24 24) u88 88),Z2355,Z2355⟩,Z3229⟩,⟨⟨(R u90 Z495 90),Z4757,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨Z2654,(R (R Z7565 u24 24) u88 88),Z2654,Z2654⟩,Z3458⟩,⟨⟨Z704,(R Z4936 u84 84),Z704,Z704⟩,⟨Z1917,Z5731,Z1917,Z1917⟩,⟨Z2859,Z7850,Z2859,Z2859⟩,Z3733⟩⟩,⟨⟨⟨Z158,(R Z4085 u102 102),Z158,Z158⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5131,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2170,Z6970,Z2170,Z2170⟩,(R (R Z3122 u92 92) u108 108)⟩,⟨⟨Z354,(R Z4520 u102 102),Z354,Z354⟩,⟨(R u28 (R Z1418 u26 26) 28),(R Z5267 u84 84),(R u28 (R Z1418 u26 26) 28),(R u28 (R Z1418 u26 26) 28)⟩,⟨Z2384,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z2384,Z2384⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z544 79),Z4803,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1737,Z5601,Z1737,Z1737⟩,⟨(R (R Z2699 u84 84) u114 114),(R (R Z7726 u44 44) u108 108),(R (R Z2699 u84 84) u114 114),(R (R Z2699 u84 84) u114 114)⟩,Z3542⟩,⟨⟨(R u15 Z731 15),Z4989,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1945 u40 40),Z5766,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u49 Z2917 49),Z3773⟩⟩,⟨⟨⟨Z194,Z4145,Z194,Z194⟩,⟨Z1235,(R Z5158 u102 102),Z1235,Z1235⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7022 u44 44) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z415 1),(R Z4604 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,(R Z5292 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4857,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1812,Z5660,Z1812,Z1812⟩,⟨Z2750,Z7763,Z2750,Z2750⟩,Z3615⟩,⟨⟨(R u15 Z763 15),Z5011,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2062 104),Z5851,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z2968,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3885,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z960,Z5050,Z960,Z960⟩,⟨Z2112,(R (R Z6803 u24 24) u88 88),Z2112,Z2112⟩,Z3018⟩,⟨⟨Z258,(R Z4228 u84 84),Z258,Z258⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5214 u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2338,(R (R Z7094 u24 24) u88 88),Z2338,Z2338⟩,Z3215⟩,⟨⟨Z477,Z4738,Z477,Z477⟩,⟨Z1542,Z5447,Z1542,Z1542⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3392⟩,⟨⟨Z669,Z4920,Z669,Z669⟩,⟨(R u104 Z1863 104),Z5715,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2824 63),Z7817,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z5091,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2144,(R (R Z6896 u44 44) u108 108),Z2144,Z2144⟩,Z3071⟩,⟨⟨(R u15 Z320 15),Z4444,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1393 u95 95),(R Z5251 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2359 48),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u90 Z504 90),(R Z4771 u84 84),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2666,Z7689,Z2666,Z2666⟩,Z3498⟩,⟨⟨Z710,Z4958,Z710,Z710⟩,⟨(R Z1922 u102 102),Z5737,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z2883 u24 24) u40 40),Z3739⟩⟩,⟨⟨⟨Z163,Z4093,Z163,Z163⟩,⟨Z1129,(R Z5139 u102 102),Z1129,Z1129⟩,⟨Z2180,Z6993,Z2180,Z2180⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4536,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1455,(R Z5275 u84 84),Z1455,Z1455⟩,⟨(R Z2397 u112 112),(R (R Z7439 u44 44) u108 108),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z555 79),Z4812,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z5608 u102 102),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2707 49),Z7737,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3557⟩,⟨⟨(R u79 Z742 79),Z4995,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,(R u113 Z2940 113),Z3797⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4156 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1257 u26 26),(R Z5164 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7030 u44 44) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3193⟩,⟨⟨(R u65 Z434 65),Z4628,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R Z5297 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3322⟩,⟨⟨Z618,(R Z4874 u102 102),Z618,Z618⟩,⟨Z1817,Z5671,Z1817,Z1817⟩,⟨Z2765,(R (R Z7782 u44 44) u108 108),Z2765,Z2765⟩,Z3632⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5020,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5872,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,Z2979,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R Z5026 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2083,Z6728,Z2083,Z2083⟩,Z2992⟩,⟨⟨(R u65 Z226 65),(R Z4196 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1265 90),Z5177,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2295,(R (R Z7054 u24 24) u88 88),Z2295,Z2295⟩,Z3198⟩,⟨⟨(R u65 Z447 65),Z4656,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5310 u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2537 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3335⟩,⟨⟨(R u15 Z631 15),Z4903,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1834,(R Z5679 u102 102),Z1834,Z1834⟩,⟨(R u86 Z2783 86),(R (R Z7790 u44 44) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3980,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5060 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2122,(R (R Z6843 u44 44) u108 108),Z2122,Z2122⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z272 u22 22),(R Z4244 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u28 Z1343 28),(R Z5235 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2347 u111 111),(R (R Z7147 u44 44) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3222⟩,⟨⟨(R Z484 u26 26),Z4746,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1606,(R Z5455 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3413⟩,⟨⟨Z691,(R Z4927 u84 84),Z691,Z691⟩,⟨Z1880,(R Z5720 u102 102),Z1880,Z1880⟩,⟨(R u127 Z2841 127),Z7837,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3683⟩⟩,⟨⟨⟨Z139,Z4061,Z139,Z139⟩,⟨(R u86 Z1058 86),Z5101,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2155,(R (R Z6949 u24 24) u88 88),Z2155,Z2155⟩,(R Z3092 u44 44)⟩,⟨⟨(R u79 Z340 79),Z4484,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1403 28),(R (R Z5259 u84 84) u102 102),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u48 Z2364 48),(R (R Z7388 u44 44) u108 108),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z518 15),(R Z4776 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1712,Z5493,Z1712,Z1712⟩,⟨Z2678,(R (R Z7707 u44 44) u108 108),Z2678,Z2678⟩,Z3517⟩,⟨⟨Z719,Z4965,Z719,Z719⟩,⟨Z1932,Z5746,Z1932,Z1932⟩,(R u104 Z2891 104),Z3761⟩⟩,⟨⟨⟨Z176,Z4111,Z176,Z176⟩,⟨Z1167,Z5145,Z1167,Z1167⟩,⟨(R Z2186 u108 108),Z7000,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z390,Z4547,Z390,Z390⟩,⟨(R Z1473 u31 31),(R (R Z5280 u84 84) u102 102),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R Z7495 u24 24) u88 88),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u28 Z579 28),Z4846,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1788,Z5636,Z1788,Z1788⟩,⟨(R u113 Z2732 113),Z7747,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3582⟩,⟨⟨(R u79 Z751 79),(R Z5003 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2003 u47 47),(R Z5809 u102 102),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u113 Z2953 113),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5039,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2090,(R (R Z6779 u24 24) u88 88),Z2090,Z2090⟩,(R u90 Z2998 90)⟩,⟨⟨(R u65 Z237 65),(R Z4211 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1287 u81 81),Z5191,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2318 u47 47),(R (R Z7084 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3208⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨(R u86 Z1535 86),(R Z5434 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3353⟩,⟨⟨(R u79 Z647 79),Z4909,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1845 104),Z5706,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2806,Z7806,Z2806,Z2806⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z978 28),(R (R Z5064 u84 84) u102 102),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2133,Z6861,Z2133,Z2133⟩,(R u127 Z3051 127)⟩,⟨⟨(R u86 Z287 86),(R Z4252 u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1381,(R Z5240 u84 84),Z1381,Z1381⟩,⟨(R u48 Z2351 48),(R (R Z7165 u44 44) u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3226⟩,⟨⟨Z489,(R Z4751 u84 84),Z489,Z489⟩,⟨(R (R Z1655 u92 92) u95 95),Z5462,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u113 Z2636 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3451⟩,⟨⟨Z697,(R Z4932 u84 84),Z697,Z697⟩,⟨Z1911,Z5725,Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R (R Z7846 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3710⟩⟩,⟨⟨⟨Z152,Z4079,Z152,Z152⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5125,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2167,(R (R Z6956 u24 24) u88 88),Z2167,Z2167⟩,(R Z3119 u92 92)⟩,⟨⟨(R u79 Z346 79),Z4516,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1413 28),(R Z5263 u84 84),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2368,(R (R Z7402 u24 24) u88 88),Z2368,Z2368⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u15 Z531 15),(R Z4782 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1734,Z5596,Z1734,Z1734⟩,⟨(R (R Z2695 u84 84) u114 114),(R (R Z7723 u44 44) u108 108),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3524⟩,⟨⟨Z723,(R Z4982 u102 102),Z723,Z723⟩,⟨Z1942,(R Z5754 u102 102),Z1942,Z1942⟩,(R u104 Z2902 104),Z3765⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4121 u84 84),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5152,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2209,Z7013,Z2209,Z2209⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z400 u88 88),(R Z4592 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1495 u95 95),(R Z5285 u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2510 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z602,(R Z4850 u102 102),Z602,Z602⟩,⟨Z1798,(R Z5654 u102 102),Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R (R Z7760 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3602⟩,⟨⟨(R u15 Z760 15),Z5007,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2009 104),Z5845,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2961,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z5045,Z922,Z922⟩,⟨Z2107,(R (R Z6798 u24 24) u88 88),Z2107,Z2107⟩,(R u90 Z3007 90)⟩,⟨⟨Z247,(R (R Z4219 u84 84) u102 102),Z247,Z247⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5211 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2328,(R (R Z7091 u24 24) u88 88),Z2328,Z2328⟩,Z3212⟩,⟨⟨Z466,Z4733,Z466,Z466⟩,⟨(R u90 Z1539 90),Z5443,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2597 49),(R (R Z7542 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3375⟩,⟨⟨(R u79 Z658 79),Z4914,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1856 104),Z5710,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2815 63),(R (R Z7811 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R Z5070 u84 84),Z1023,Z1023⟩,⟨Z2141,Z6881,Z2141,Z2141⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z305 15),Z4427,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5247 u84 84),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2356,(R (R Z7309 u24 24) u88 88),Z2356,Z2356⟩,(R u63 Z3232 63)⟩,⟨⟨(R u90 Z497 90),Z4766,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5476 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2660,(R (R Z7566 u24 24) u88 88),Z2660,Z2660⟩,Z3460⟩,⟨⟨Z706,Z4953,Z706,Z706⟩,⟨(R Z1918 u102 102),Z5733,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2860,Z3735⟩⟩,⟨⟨⟨Z159,(R Z4087 u102 102),Z159,Z159⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5135,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2171,(R (R Z6987 u44 44) u108 108),Z2171,Z2171⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R Z375 u40 40),Z4524,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u28 (R Z1420 u26 26) 28),(R (R Z5268 u84 84) u102 102),(R u28 (R Z1420 u26 26) 28),(R u28 (R Z1420 u26 26) 28)⟩,⟨Z2393,(R (R Z7407 u24 24) u88 88),Z2393,Z2393⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z545 79),(R Z4804 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1759 u102 102) u114 114),Z5605,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2700,Z7728,Z2700,Z2700⟩,Z3543⟩,⟨⟨(R u15 Z732 15),Z4990,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1946 u40 40),Z5771,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u49 Z2920 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4147,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1248,(R Z5160 u102 102),Z1248,Z1248⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7027 u44 44) u108 108),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z420 1),(R Z4616 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1503,(R Z5293 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2517 49),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3319⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4858,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1813,Z5661,Z1813,Z1813⟩,⟨Z2753,Z7764,Z2753,Z2753⟩,Z3618⟩,⟨⟨(R u15 Z764 15),Z5014,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2063 104),Z5852,(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z2971,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,Z5054,Z961,Z961⟩,⟨Z2113,(R (R Z6804 u24 24) u88 88),Z2113,Z2113⟩,(R u63 Z3024 63)⟩,⟨⟨Z260,(R Z4232 u84 84),Z260,Z260⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5215 u84 84),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2342 u111 111),(R (R Z7123 u44 44) u108 108),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3217⟩,⟨⟨(R Z480 u26 26),Z4739,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5451,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2621 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3395⟩,⟨⟨Z671,(R Z4922 u84 84),Z671,Z671⟩,⟨(R Z1868 u108 108),Z5716,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2826 63),(R (R Z7833 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),Z5094,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2145,(R (R Z6927 u44 44) u108 108),Z2145,Z2145⟩,(R u28 Z3075 28)⟩,⟨⟨(R u79 Z328 79),Z4468,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1399 28),(R Z5255 u84 84),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u48 Z2360 48),(R (R Z7316 u24 24) u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z507 u66 66),(R Z4772 u84 84),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5486,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2667,(R (R Z7692 u44 44) u108 108),Z2667,Z2667⟩,Z3500⟩,⟨⟨Z712,Z4959,Z712,Z712⟩,⟨Z1923,Z5740,Z1923,Z1923⟩,(R (R Z2884 u24 24) u40 40),Z3756⟩⟩,⟨⟨⟨Z164,Z4095,Z164,Z164⟩,⟨(R (R Z1150 u24 24) u31 31),Z5140,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2181,(R (R Z6996 u44 44) u108 108),Z2181,Z2181⟩,(R u63 Z3136 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4541,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1456,(R Z5276 u84 84),Z1456,Z1456⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7448 u44 44) u108 108),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z556 79),Z4827,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R u49 Z2713 49),Z7740,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3559⟩,⟨⟨(R u79 Z743 79),Z4999,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,(R Z5797 u102 102),Z1989,Z1989⟩,(R u113 Z2943 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4160,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1259 u26 26),Z5170,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7031,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3194⟩,⟨⟨(R u65 Z437 65),Z4632,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5300 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324⟩,⟨⟨(R u15 Z619 15),Z4886,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1818,(R Z5672 u102 102),Z1818,Z1818⟩,⟨Z2767,Z7783,Z2767,Z2767⟩,Z3633⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5021 u102 102),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z6715,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,Z2986,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29512 ok29512)
