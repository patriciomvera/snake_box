import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s22642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971123154092056) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 117659019165736) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 945860936248999974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332403) (lf 7748524327043827548220) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731907719) (lf 16644595832) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898317) (lf 8855446057362144362542) (lf 33538124898317) (lf 33538124898317)) (node (lf 990909030104334484) (lf 1062972121162809418) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727329366109)) (node (node (lf 5570224147) (lf 9664200720) (lf 5570224147) (lf 5570224147)) (node (lf 12685090965) (lf 7896161339924160348238) (lf 12685090965) (lf 12685090965)) (node (lf 1135030266232520860) (lf 7748434228663000907788) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3195157)) (node (node (lf 12550643867) (lf 7896134288639582126104) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 882810539720867852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911047) (lf 8707691955289546227748) (lf 16040911047) (lf 16040911047)) (lf 3490139))) (node (node (node (lf 1335443) (lf 1008913530189774888) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 954858784151683116) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 1062972119015325738) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250681428) (lf 9002956971651933814852) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5033517067) (lf 1117010368419266646) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 123157785346106) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510272597) (lf 6051162634893771505672) (lf 6510272597) (lf 6510272597)) (lf 2105595)) (node (node (lf 10182728842672787832836) (lf 9150539902853831098384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424767508531) (lf 8855446079352376918102) (lf 65424767508531) (lf 65424767508531)) (node (lf 140752589668572) (lf 6272631656766815633428) (lf 140752589668572) (lf 140752589668572)) (lf 3309861)) (node (node (lf 103914386186381) (lf 9297915703657241051164) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091067) (lf 1004403881905946644) (lf 16980091067) (lf 16980091067)) (node (lf 1117024664420122792) (lf 9002902910864219226148) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3195253))) (node (node (node (lf 11074084997) (lf 136352529055788) (lf 11074084997) (lf 11074084997)) (node (lf 3825541157) (lf 138546787123244) (lf 3825541157) (lf 3825541157)) (node (lf 8043744303020015894674) (lf 1004411580903374904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549845)) (node (node (lf 702640716170477700) (lf 684626312492679184) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3020234769) (lf 1117009263874179136) (lf 3020234769) (lf 3020234769)) (node (lf 67626206978123) (lf 8707628889501600137224) (lf 67626206978123) (lf 67626206978123)) (lf 8658067577)) (node (node (lf 14295474325) (lf 8855193843688383250456) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558553) (lf 1004392885984198664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 7305712375291212873748) (lf 1876163) (lf 1876163)) (lf 3277117)) (node (node (lf 1564833) (lf 138548935098396) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 860288694903832612) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 7453331375972059414570) (lf 68727060930605) (lf 68727060930605)) (lf 3441023))) (node (node (node (lf 11208302727) (lf 1135014320964337722) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 1117015860944044076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5704818709) (lf 1004413780731969604) (lf 5704818709) (lf 5704818709)) (lf 16712130745)) (node (node (lf 13892968591) (lf 783705503087034384) (lf 13892968591) (lf 13892968591)) (node (lf 12550824083) (lf 123159530176596) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 6936714439023520940044) (lf 68725718605853) (lf 68725718605853)) (lf 3227907)) (node (node (lf 3825410069) (lf 7896044216647034552344) (lf 3825410069) (lf 3825410069)) (node (lf 12416524441) (lf 990896930509520904) (lf 12416524441) (lf 12416524441)) (node (lf 1941733) (lf 6936723459416915230756) (lf 1941733) (lf 1941733)) (lf 3293511)) (node (node (lf 4362346521) (lf 8264925063722461151272) (lf 4362346521) (lf 4362346521)) (node (lf 56630151012359) (lf 1099000915631702052) (lf 56630151012359) (lf 56630151012359)) (node (lf 16175194347) (lf 9002956961756329164850) (lf 16175194347) (lf 16175194347)) (lf 1080971122617221136)))) (node (node (node (node (lf 155655) (lf 954870333855924252) (lf 155655) (lf 155655)) (node (lf 10773348923201055662114) (lf 8265069178910537269288) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1053962173196812426) (lf 1062954526560845862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 8707773033276978577468) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731907717) (lf 1080977171206242382) (lf 9731907717) (lf 9731907717)) (node (lf 7315234853) (lf 954863182198341686) (lf 7315234853) (lf 7315234853)) (node (lf 1761367) (lf 129757338239056) (lf 1761367) (lf 1761367)) (lf 139105067180221)) (node (node (lf 10134659219) (lf 1008885487811166224) (lf 10134659219) (lf 10134659219)) (node (lf 16443187349) (lf 8855401038958056620110) (lf 16443187349) (lf 16443187349)) (node (lf 794719) (lf 7231970430594467725324) (lf 794719) (lf 794719)) (lf 3375389)) (node (node (lf 12550627467) (lf 8265096191712208519192) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 945860934504169484) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 846766895268331556) (lf 15503777959) (lf 15503777959)) (lf 3408225))) (node (node (node (lf 872488965) (lf 10939269164) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 1135002771930857516) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513262256791076880) (lf 1004410480989077554) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 139104933028083)) (node (node (lf 13624254603) (lf 1135026965952036954) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 14362001472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510272537) (lf 6051198663690790535176) (lf 6510272537) (lf 6510272537)) (lf 2105535)) (node (node (lf 10182981046450943836164) (lf 9150593946049359642640) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 9150666044325327929434) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589668512) (lf 7231862348601457147924) (lf 140752589668512) (lf 140752589668512)) (lf 3326247)) (node (node (lf 121506840682637) (lf 1080949679992438812) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 1004411578487455764) (lf 1564735) (lf 1564735)) (node (lf 7449960523) (lf 8117513238520078680100) (lf 7449960523) (lf 7449960523)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 107214598045750) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 16107044908) (lf 92919941079177) (lf 92919941079177)) (node (lf 5704933445) (lf 990896933730746424) (lf 5704933445) (lf 5704933445)) (lf 16712130803)) (node (node (lf 85771370446980) (lf 702640709660016656) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583670289) (lf 1080987063388209216) (lf 7583670289) (lf 7583670289)) (node (lf 121510733373595) (lf 8707691939896383438856) (lf 121510733373595) (lf 121510733373595)) (lf 8658034753)) (node (node (lf 10268893331) (lf 10200907800) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 860285394489851912) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 7305757411287486660628) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 1564827) (lf 11274649640) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 1004410480049553444) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 1062942977796210730) (lf 139104396091627) (lf 139104396091627)) (lf 89619861700624))) (node (node (node (lf 11208417415) (lf 123156241842240) (lf 11208417415) (lf 11208417415)) (node (lf 837765199679471754) (lf 819750793988456494) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045589) (lf 1004423676336767044) (lf 64327672045589) (lf 64327672045589)) (lf 8389615707)) (node (node (lf 5435957261) (lf 963849490866208784) (lf 5435957261) (lf 5435957261)) (node (lf 8929061901273685835922) (lf 123159664394326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 738667310071709708) (lf 68725718556701) (lf 68725718556701)) (lf 3350935)) (node (node (lf 101715631349897) (lf 963853888912883736) (lf 101715631349897) (lf 101715631349897)) (node (lf 1116994424628641944) (lf 1099000913752653832) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16443613413) (lf 7231889378995314442276) (lf 16443613413) (lf 16443613413)) (lf 3211601)) (node (node (lf 10805813401) (lf 819747495453573160) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504384708614) (lf 1004400584578973734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943791) (lf 8117414170323392626744) (lf 16040943791) (lf 16040943791)) (lf 89620398571544)))) (node (node (node (node (lf 1138821) (lf 1116999920441557020) (lf 1138821) (lf 1138821)) (node (lf 11342749829) (lf 8265105207707556298792) (lf 11342749829) (lf 11342749829)) (node (lf 61028197556295) (lf 1004400584847409194) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 8707809062073997606972) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268844169) (lf 1008922877850550356) (lf 10268844169) (lf 10268844169)) (node (lf 33538124849165) (lf 117659958689846) (lf 33538124849165) (lf 33538124849165)) (node (lf 7986667591) (lf 1062972121699680338) (lf 7986667591) (lf 7986667591)) (lf 139104664527037)) (node (node (lf 12013723795) (lf 113259361976336) (lf 12013723795) (lf 12013723795)) (node (lf 16443023509) (lf 9150666037728258162766) (lf 16443023509) (lf 16443023509)) (node (lf 1843423) (lf 7748479264659274694668) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 33537051025421) (lf 8855401009271242670104) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 1062972117002059788) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892521) (lf 9002857874867945439268) (lf 1892521) (lf 1892521)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 1597484) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1116992771199516716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 1004418177570586674) (lf 50033618231379) (lf 50033618231379)) (lf 16980549875)) (node (node (lf 13624500363) (lf 1135030264486920288) (lf 13624500363) (lf 13624500363)) (node (lf 7583686701) (lf 16643981376) (lf 7583686701) (lf 7583686701)) (node (lf 8120868889) (lf 9002677715489687502856) (lf 8120868889) (lf 8120868889)) (lf 2056383)) (node (node (lf 10537312403) (lf 756688303235072024) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 122606552866852) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 8707601874500905631764) (lf 876647) (lf 876647)) (lf 3326259)) (node (node (lf 121508719730829) (lf 1134992876326354972) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 1004423673115541524) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 8707709970787567370278) (lf 16846266603) (lf 16846266603)) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 1080963977066709046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 1008922871206674476) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327672045651) (lf 1004410481660166204) (lf 64327672045651) (lf 64327672045651)) (lf 16577880279)) (node (node (lf 3154239499) (lf 756683906530738192) (lf 3154239499) (lf 3154239499)) (node (lf 7583834129) (lf 117661569302606) (lf 7583834129) (lf 7583834129)) (node (lf 9224371956933029609626) (lf 9002956938666584981512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050873)) (node (node (lf 12282159251) (lf 1080947480969183256) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 860290892048072712) (lf 66524279021593) (lf 66524279021593)) (node (lf 8929278100447367282850) (lf 7748515297854340235284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205)) (node (node (lf 1826967) (lf 1080956277062205480) (lf 1826967) (lf 1826967)) (node (lf 1459212463387459588) (lf 122606553006116) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131957302051044) (lf 7305739413381651562546) (lf 131957302051044) (lf 131957302051044)) (lf 107212047908880))) (node (node (node (lf 79790579942186610048679940) (lf 136352529055808) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913991695749628042) (lf 954858784151830574) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 122608834707526) (lf 121510330785941) (lf 121510330785941)) (lf 16980599019)) (node (node (lf 720655664502898824) (lf 783705504295010320) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443187379) (lf 131956025983066) (lf 16443187379) (lf 16443187379)) (node (lf 121510733455517) (lf 6936723446222775697420) (lf 121510733455517) (lf 121510733455517)) (lf 3293449)) (node (node (lf 828746454143238280) (lf 113259898847256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 67623924949035) (lf 860278797688422412) (lf 67623924949035) (lf 67623924949035)) (node (lf 15369543845) (lf 8707628904894762926116) (lf 15369543845) (lf 15369543845)) (lf 3293523)) (node (node (lf 15100813465) (lf 927833887450071080) (lf 15100813465) (lf 15100813465)) (node (lf 13356277897) (lf 882810541465698342) (lf 13356277897) (lf 13356277897)) (node (lf 7584194641) (lf 8117459206319666413624) (lf 7584194641) (lf 7584194641)) (lf 107212584779800)))) (node (node (node (node (lf 1204359) (lf 92369916002344) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 9150593959243499175976) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 1004410480452206634) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 7748524331441874059332) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 981902379597906006) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 1062972122370768988) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445872513900345131196)) (node (node (lf 14161436819) (lf 8265069165716397735952) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675118133396) (lf 8855446078252865290324) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1843297) (lf 7748515293456293724172) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 9150593950447406153752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 860278798225293332) (lf 68723570745373) (lf 68723570745373)) (node (lf 2040049) (lf 8707745998485074772004) (lf 2040049) (lf 2040049)) (lf 3260781))) (node (node (node (lf 4630683653) (lf 123158389325868) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 117653516058668) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361361107) (lf 1004406083345154104) (lf 133605361361107) (lf 133605361361107)) (lf 16980582645)) (node (node (lf 9887652997286160605194) (lf 6198790635077291409424) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4362461201) (lf 1117005965339246656) (lf 4362461201) (lf 4362461201)) (node (lf 1549304248285167640) (lf 8707601867903835865096) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 1958111)) (node (node (lf 10268876933) (lf 92369177608216) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 1004379691844468744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 6789167512429386874900) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277113)) (node (node (lf 86441664369572614215221262) (lf 119857237147676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 1004393987374891044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 6936804527508742930474) (lf 16846250155) (lf 16846250155)) (lf 3539325))) (node (node (node (lf 2617368583) (lf 954870335869190202) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 1080981565829988396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135158293) (lf 1004418178241675324) (lf 64327135158293) (lf 64327135158293)) (lf 2039929)) (node (node (lf 11745239183) (lf 8264898028930557345808) (lf 11745239183) (lf 11745239183)) (node (lf 11289920815357025861650) (lf 136353267253326) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057755) (lf 8707529812508821061644) (lf 68725987057755) (lf 68725987057755)) (lf 17249018081)) (node (node (lf 14429905047) (lf 819738699360550936) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 1004411577682149384) (lf 12416639129) (lf 12416639129)) (node (lf 7315693605) (lf 9002956945263654748180) (lf 7315693605) (lf 7315693605)) (lf 3342661)) (node (node (lf 2214830105) (lf 95668786282536) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276495052932) (lf 1004423674189283364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 7305793456577180106802) (lf 1957999) (lf 1957999)) (lf 963877532305375248))) (node (node (node (lf 9740061028098951421958) (lf 14362894422) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7315234859) (lf 1116988373153087534) (lf 7315234859) (lf 7315234859)) (node (lf 121510330671253) (lf 1099000917913403462) (lf 121510330671253) (lf 121510330671253)) (lf 16846250171)) (node (node (lf 87970662154376) (lf 9150368766067990708240) (lf 87970662154376) (lf 87970662154376)) (node (lf 12013838485) (lf 136354475212896) (lf 12013838485) (lf 12013838485)) (node (lf 139103053717661) (lf 6789203536828359393292) (lf 139103053717661) (lf 139103053717661)) (lf 3293453)) (node (node (lf 6107144219) (lf 131951596797976) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 1004400582834143244) (lf 103916399583387) (lf 103916399583387)) (node (lf 1958119) (lf 7305712384087305895972) (lf 1958119) (lf 1958119)) (lf 3293529)) (node (node (lf 319523) (lf 1080956277062369320) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 909832139229970470) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 7748515319844572790844) (lf 1990771) (lf 1990771)) (lf 963859940656201752))))) (node (node (node (node (node (lf 90117) (lf 1116999920173121560) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 123156577386536) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 1004418176765280294) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 8707755018878469062716) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268778631) (lf 16913031292) (lf 10268778631) (lf 10268778631)) (node (lf 59926403964941) (lf 9150666020136072118318) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653364884) (lf 1099000918181838922) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 68727329366077)) (node (node (lf 5570256915) (lf 927820693310537744) (lf 5570256915) (lf 5570256915)) (node (lf 16443220153) (lf 8265096221399022469198) (lf 16443220153) (lf 16443220153)) (node (lf 1135028616763703452) (lf 8707664920497642422284) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3277077)) (node (node (lf 14698127515) (lf 8265069170114444247064) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1004410478438940684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 7231970443788607258660) (lf 16040911015) (lf 16040911015)) (lf 3539291))) (node (node (node (lf 1597587) (lf 1080956280485314600) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 1008901980485435436) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 1099000916034355242) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 9003002007648207601732) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9597722763) (lf 1135024766928781398) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 9298113878533520130106) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120885333) (lf 6789032397843495747592) (lf 8120885333) (lf 8120885333)) (lf 2105591)) (node (node (lf 83418980732527781374738436) (lf 8043744265628499492880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 9150593984532266614870) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709958095008) (lf 6567779561946705330196) (lf 123709958095008) (lf 123709958095008)) (lf 3326245)) (node (node (lf 121506572230797) (lf 85766202294300) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 882810540257738772) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 7748542328248197529636) (lf 1925227) (lf 1925227)) (lf 3277173))) (node (node (node (lf 13221568645) (lf 11678277678) (lf 13221568645) (lf 13221568645)) (node (lf 2751766537) (lf 14227767340) (lf 2751766537) (lf 2751766537)) (node (lf 8929206034056095482002) (lf 1004413779926663224) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9298276040563618513108)) (node (node (lf 702640716170477700) (lf 7600743184681767469072) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583670313) (lf 1135023662652096576) (lf 7583670313) (lf 7583670313)) (node (lf 51133398212635) (lf 7305712368694143107080) (lf 51133398212635) (lf 51133398212635)) (lf 8658067569)) (node (node (lf 7822122132367603810436) (lf 9150341748868272947224) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524816023607) (lf 860278797419986952) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 7748434233061047418900) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 1826977) (lf 9150666010240467468316) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 1004403882979688484) (lf 680003) (lf 680003)) (node (lf 110016824881924623630630956) (lf 846770193803214890) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506559))) (node (node (node (lf 13355786375) (lf 1335360) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 1135030259721961516) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852433429) (lf 122608700489796) (lf 7852433429) (lf 7852433429)) (lf 16712114361)) (node (node (lf 1187857) (lf 79169132527632) (lf 1187857) (lf 1187857)) (node (lf 16308986035) (lf 131955623329876) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057749) (lf 7231862344203410636812) (lf 68725987057749) (lf 68725987057749)) (lf 3285391)) (node (node (lf 3825410057) (lf 10201071640) (lf 3825410057) (lf 3825410057)) (node (lf 16711622825) (lf 1004423672310235144) (lf 16711622825) (lf 16711622825)) (node (lf 2007269) (lf 8707610890496253411364) (lf 2007269) (lf 2007269)) (lf 3342663)) (node (node (lf 4362346513) (lf 8855220874082240544808) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 860280998456541222) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194343) (lf 7231970454783723536440) (lf 16175194343) (lf 16175194343)) (lf 1116999919636250640)))) (node (node (node (node (lf 155659) (lf 963877533110681628) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 8855364989270316662824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 1062972118746890278) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 990895278289190972) (lf 16443662515) (lf 16443662515))) (node (node (lf 92919001325701) (lf 1135020368882270286) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094009357) (lf 1080963973643763766) (lf 4094009357) (lf 4094009357)) (node (lf 5839151175) (lf 134155384815696) (lf 5839151175) (lf 5839151175)) (lf 141304224719085)) (node (node (lf 10403094675) (lf 1080943082922835984) (lf 10403094675) (lf 10403094675)) (node (lf 12684927125) (lf 9150548944137946316878) (lf 12684927125) (lf 12684927125)) (node (lf 778331) (lf 7305757406889440149516) (lf 778331) (lf 778331)) (lf 3391773)) (node (node (lf 14698373275) (lf 8855392002071987912728) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 1004418175020449804) (lf 68723839311931) (lf 68723839311931)) (node (lf 1974503) (lf 7748479277853414228004) (lf 1974503) (lf 1974503)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 4496818220) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 100059853537324) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513271052884099088) (lf 1004411580500721714) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 136905641320661)) (node (node (lf 11476787339) (lf 1080987066810892384) (lf 11476787339) (lf 11476787339)) (node (lf 3154485289) (lf 14630469696) (lf 3154485289) (lf 3154485289)) (node (lf 8120885273) (lf 7231790284410349322248) (lf 8120885273) (lf 8120885273)) (lf 2056439)) (node (node (lf 10182981046451145187332) (lf 9150666003643397701648) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 101717107859607) (lf 9150666047623862812768) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 7305649324896429572116) (lf 843877) (lf 843877)) (lf 3162411)) (node (node (lf 103914386137229) (lf 10469507100) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 1004413777510744084) (lf 532543) (lf 532543)) (node (lf 8255266891) (lf 9002956954059747770404) (lf 8255266891) (lf 8255266891)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (node (lf 11342766245) (lf 16643981356) (lf 11342766245) (lf 11342766245)) (node (lf 7852433491) (lf 1004423675531460664) (lf 7852433491) (lf 7852433491)) (lf 16712130791)) (node (node (lf 85771571798148) (lf 702640711002193936) (lf 85771571798148) (lf 85771571798148)) (node (lf 4362412049) (lf 1117015860944044096) (lf 4362412049) (lf 4362412049)) (node (lf 120410684874907) (lf 8707709954294892953608) (lf 120410684874907) (lf 120410684874907)) (lf 8657969249)) (node (node (lf 10268893319) (lf 954846689523761176) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 1004400582565707784) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925315) (lf 7748479269057321205780) (lf 1925315) (lf 1925315)) (lf 3506497)) (node (node (lf 1826971) (lf 954855485616783400) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 891817740586237988) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 9003001993354556440618) (lf 139104396091621) (lf 139104396091621)) (lf 107212047745040))) (node (node (node (lf 13356032135) (lf 131952334995520) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 7822257252446690033710) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135043605) (lf 1062972120760156228) (lf 64327135043605) (lf 64327135043605)) (lf 8389615675)) (node (node (lf 5435957257) (lf 1008885487811002384) (lf 5435957257) (lf 5435957257)) (node (lf 12685090995) (lf 136353804124246) (lf 12685090995) (lf 12685090995)) (node (lf 123709890978005) (lf 7748371178268217606156) (lf 123709890978005) (lf 123709890978005)) (lf 3178761)) (node (node (lf 6789122479188201341064) (lf 1008889885857677336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 1004384090159480844) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 7305676355290286866468) (lf 15906676933) (lf 15906676933)) (lf 3244369)) (node (node (lf 10805813393) (lf 9150404808059149271080) (lf 10805813393) (lf 10805813393)) (node (lf 14430036103) (lf 860288695038050342) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 8707709980683172020280) (lf 16040911023) (lf 16040911023)) (lf 107212584615960)))) (node (node (node (node (lf 1204357) (lf 1135014318951071772) (lf 1204357) (lf 1204357)) (node (lf 15369314469) (lf 8855401018067335692328) (lf 15369314469) (lf 15369314469)) (node (lf 43435743043599) (lf 860288695306485802) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 9002956967253887303740) (lf 16846315699) (lf 16846315699))) (node (node (lf 11342585993) (lf 1080980471888609364) (lf 11342585993) (lf 11342585993)) (node (lf 59927477723173) (lf 123157516910646) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839052823) (lf 1098993765584617535) (lf 5839052823) (lf 5839052823)) (lf 139104664395965)) (node (node (lf 14161207443) (lf 117657408552976) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520901284) (lf 8265105231896812109908) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1827035) (lf 8707709956493916209164) (lf 1827035) (lf 1827035)) (lf 3408159)) (node (node (lf 33537050976269) (lf 9150548914451132366872) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 1099000914021089292) (lf 35738221912093) (lf 35738221912093)) (node (lf 1974501) (lf 7305793448880598712356) (lf 1974501) (lf 1974501)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 116561319460908) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 102258876825644) (lf 1384489) (lf 1384489)) (node (lf 102158438002440724053245970) (lf 1004423675128807474) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16443662549)) (node (node (lf 1155085) (lf 1117024662070427760) (lf 1155085) (lf 1155085)) (node (lf 4362461225) (lf 16912449600) (lf 4362461225) (lf 4362461225)) (node (lf 8120967193) (lf 6272631650169745866760) (lf 8120967193) (lf 8120967193)) (lf 2023663)) (node (node (lf 86321931657349) (lf 6420223625954293252120) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 105014501302310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 7231871355800711905300) (lf 942183) (lf 942183)) (lf 3359031)) (node (node (lf 6936696433977169445004) (lf 113260167282716) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 1062972117538930708) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 7748515307749944885286) (lf 15906726091) (lf 15906726091)) (lf 3391869))) (node (node (node (lf 1105927) (lf 1080971125167358006) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 1080980466318344236) (lf 12416524453) (lf 12416524453)) (node (lf 51132995624981) (lf 891816085010505788) (lf 51132995624981) (lf 51132995624981)) (lf 16577880247)) (node (node (lf 3154239495) (lf 92368640737296) (lf 3154239495) (lf 3154239495)) (node (lf 1466419) (lf 119860592590926) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 6051198665889813790732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050865)) (node (node (lf 14429642899) (lf 1116976278525018136) (lf 14429642899) (lf 14429642899)) (node (lf 11511056563710617518104) (lf 1004406080123928584) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1876069) (lf 8117450179329202356244) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 1564815) (lf 1116985074618040360) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 945860936114782244) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 138554573168874) (lf 7748461271151486107698) (lf 138554573168874) (lf 138554573168874)) (lf 13087408144))) (node (node (node (lf 9739988966106397196292) (lf 138546787147840) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251173) (lf 963865983540789294) (lf 3020251173) (lf 3020251173)) (node (lf 134704470319301) (lf 1004418178912763974) (lf 134704470319301) (lf 134704470319301)) (lf 16980599003)) (node (node (lf 79724123619464) (lf 7822203192758487072784) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685041829) (lf 136354072559706) (lf 12685041829) (lf 12685041829)) (node (lf 139103322218709) (lf 6789167508031340363788) (lf 139103322218709) (lf 139103322218709)) (lf 3326217)) (node (node (lf 828750302635278472) (lf 117657945423896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 1004393985764278284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449927751) (lf 6789203550022498926628) (lf 7449927751) (lf 7449927751)) (lf 3342675)) (node (node (lf 15100813457) (lf 954855485616947240) (lf 15100813457) (lf 15100813457)) (node (lf 1630345) (lf 1004410480183771174) (lf 1630345) (lf 1630345)) (node (lf 16175194349) (lf 8117513249515194957880) (lf 16175194349) (lf 16175194349)) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 107213658521640) (lf 1597575) (lf 1597575)) (node (lf 30239321546759) (lf 9150666016837537234984) (lf 30239321546759) (lf 30239321546759)) (node (lf 1071978770998050958) (lf 1004413778987139114) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867093) (lf 9002902928456405270596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 1008923977362178134) (lf 2885787659) (lf 2885787659)) (node (lf 3154468903) (lf 12482773050) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 1099000919389798492) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445872513900345000124)) (node (node (lf 7748434236364146507923) (lf 9150512881256066826256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675520786580) (lf 9150593983432754987092) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510321745) (lf 8707745985290935238668) (lf 6510321745) (lf 6510321745)) (lf 3195173)) (node (node (lf 85837127663780156267462668) (lf 9150666008041444212760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11658630518499585654812) (lf 1004393986301149204) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16712081577) (lf 7453376408669798318116) (lf 16712081577) (lf 16712081577)) (lf 3309933))) (node (node (node (lf 4630814725) (lf 131952334995500) (lf 4630814725) (lf 4630814725)) (node (lf 3825541159) (lf 123151745286188) (lf 3825541159) (lf 3825541159)) (node (lf 133604958691475) (lf 882810542673657912) (lf 133604958691475) (lf 133604958691475)) (lf 16712114405)) (node (node (lf 9887652997286160605188) (lf 684626311150501904) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583834159) (lf 963886874261880896) (lf 7583834159) (lf 7583834159)) (node (lf 1549304248956256280) (lf 6789149491433807593480) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1958079)) (node (node (lf 117108257235077) (lf 7822176175558769311768) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 860268901815189512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 8707628896098669903892) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 1319067) (lf 123155772080156) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 1004396186398179364) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 8707691958588081111082) (lf 15772246187) (lf 15772246187)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 963877535123947578) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 1117010363385823276) (lf 1400875) (lf 1400875)) (node (lf 6241820741) (lf 1004423675799896124) (lf 6241820741) (lf 6241820741)) (lf 8658034805)) (node (node (lf 13892722831) (lf 8855193839290336739344) (lf 13892722831) (lf 13892722831)) (node (lf 12550856883) (lf 138552290541646) (lf 12550856883) (lf 12550856883)) (node (lf 53332555816989) (lf 6272631652368769122316) (lf 53332555816989) (lf 53332555816989)) (lf 17248952545)) (node (node (lf 1253401) (lf 8855256894083166552088) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 105012487913480) (lf 16711622839) (lf 16711622839)) (node (lf 7852564549) (lf 9003001981259928535060) (lf 7852564549) (lf 7852564549)) (lf 3162439)) (node (node (lf 2214830097) (lf 7600842277067709333544) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1062954526426628132) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 7748515314347014651954) (lf 7584211023) (lf 7584211023)) (lf 1008895936393117712))) (node (node (node (lf 9740061028098951421956) (lf 14631329882) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33538124898341) (lf 1135002771931004974) (lf 33538124898341) (lf 33538124898341)) (node (lf 134705007206549) (lf 122609103142986) (lf 134705007206549) (lf 134705007206549)) (lf 16846119099)) (node (node (lf 1204243) (lf 819734301314039824) (lf 1204243) (lf 1204243)) (node (lf 16443138213) (lf 138553498501216) (lf 16443138213) (lf 16443138213)) (node (lf 1135030266232520916) (lf 6936777489418304241676) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3326221)) (node (node (lf 6107389979) (lf 136349643374616) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 860288693293219852) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023655) (lf 7748434241857140441124) (lf 2023655) (lf 2023655)) (lf 3342681)) (node (node (lf 352291) (lf 1116985074618204200) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 1004413778718703654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 8117450201319434911804) (lf 7852679251) (lf 7852679251)) (lf 963877532842246168))))) (node (node (node (node (node (lf 155653) (lf 1135014318682636312) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 131952670539816) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 990896932522786854) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 9002902924058358759484) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122371432581) (lf 1008919577168183374) (lf 84122371432581) (lf 84122371432581)) (node (lf 4094009381) (lf 12214337590) (lf 4094009381) (lf 4094009381)) (node (lf 1098995421161226388) (lf 122609640030288) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 114852675792889672658288700)) (node (node (lf 5570453523) (lf 954842291477413904) (lf 5570453523) (lf 5570453523)) (node (lf 12416491669) (lf 9150539936938691559502) (lf 12416491669) (lf 12416491669)) (node (lf 1135030266232471708) (lf 6936804511016068513804) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3293461)) (node (node (lf 12550627475) (lf 9150512885654113337368) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1004411577950584844) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 7305757420083579682852) (lf 16577781959) (lf 16577781959)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 1080971124227833896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 1080959575597105196) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 1004403883919212594) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 8117513257211776352326) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403029131) (lf 1008926176385433690) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 13825065024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167513) (lf 6936606350433440595976) (lf 5839167513) (lf 5839167513)) (lf 2105583)) (node (node (lf 10182981046451145187346) (lf 8855401004873196158992) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 93696104730989123407855638) (lf 9150666042126304673878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564941984) (lf 6789140490831622602772) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162407)) (node (node (lf 88521223348365) (lf 10469343260) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 1004410478975811604) (lf 16980091037) (lf 16980091037)) (node (lf 7315742795) (lf 8707773020082839044132) (lf 7315742795) (lf 7315742795)) (lf 3309941))) (node (node (node (lf 10000375941) (lf 13087653934) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 14630469676) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 122607895183416) (lf 1744981) (lf 1744981)) (lf 8121147447)) (node (node (lf 79174300680324) (lf 8855121781696298680336) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362444817) (lf 1008923970718318656) (lf 4362444817) (lf 4362444817)) (node (lf 104576584825608357357961242) (lf 7748434226463977652232) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067553)) (node (node (lf 3691192343) (lf 783709901133545496) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 1004393985495842824) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 6936804515414115024916) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 1269911) (lf 783718697226567720) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 860290893927120932) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144620) (lf 8707709972986590625834) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 878285499884830736))) (node (node (node (lf 11208351879) (lf 1597504) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 1117024657037197356) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045637) (lf 945863679390810175) (lf 64327672045637) (lf 64327672045637)) (lf 17249018041)) (node (node (lf 1140957193) (lf 9664036880) (lf 1140957193) (lf 1140957193)) (node (lf 102816619585683) (lf 138552693194836) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555767837) (lf 7305649320498383061004) (lf 53332555767837) (lf 53332555767837)) (lf 3293443)) (node (node (lf 101715094462601) (lf 927825091357048856) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 1062972116733624328) (lf 16711622809) (lf 16711622809)) (node (lf 1876165) (lf 6789167521225479897124) (lf 1876165) (lf 1876165)) (lf 3162443)) (node (node (lf 6509830161) (lf 9150368779262130241576) (lf 6509830161) (lf 6509830161)) (node (lf 12027664488512300269574) (lf 1004396186532397094) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194319) (lf 7453331383668640809016) (lf 16175194319) (lf 16175194319)) (lf 1135014318145765392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891931620196380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 8265096200508301541416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 1098983323579875366) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1062952873400860732) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268778629) (lf 963886881576763476) (lf 10268778629) (lf 10268778629)) (node (lf 7315365933) (lf 1116992771199598646) (lf 7315365933) (lf 7315365933)) (node (lf 7986667603) (lf 990907379560972370) (lf 7986667603) (lf 7986667603)) (lf 141304224653501)) (node (node (lf 12013707411) (lf 1116971880478670864) (lf 12013707411) (lf 12013707411)) (node (lf 16443220133) (lf 8855446074954330406990) (lf 16443220133) (lf 16443220133)) (node (lf 778327) (lf 7453331359479384997900) (lf 778327) (lf 778327)) (lf 3490077)) (node (node (lf 1286173) (lf 9150539907251877609496) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 990896930777956364) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175128745) (lf 8117414159328276348964) (lf 16175128745) (lf 16175128745)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 13086752812) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1008906378532012076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756624) (lf 1004413779524010034) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16712114419)) (node (node (lf 11476885643) (lf 1080987068958376032) (lf 11476885643) (lf 11476885643)) (node (lf 4362461229) (lf 15033172032) (lf 4362461229) (lf 4362461229)) (node (lf 8120967253) (lf 7748299118475156291592) (lf 8120967253) (lf 8120967253)) (lf 2056431)) (node (node (lf 86321931657363) (lf 702645109048705048) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 9298240000213807661152) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 7748371182666264117268) (lf 876645) (lf 876645)) (lf 3162419)) (node (node (lf 121506572181645) (lf 954848888547180572) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 122605479264276) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 9003074047650059616292) (lf 7181262891) (lf 7181262891)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 954870335600754742) (lf 13221666949) (lf 13221666949)) (node (lf 12416524455) (lf 16912449580) (lf 12416524455) (lf 12416524455)) (node (lf 5704933397) (lf 1062972119954849848) (lf 5704933397) (lf 5704933397)) (lf 16712130775)) (node (node (lf 3154255887) (lf 756683905188560912) (lf 3154255887) (lf 3154255887)) (node (lf 7583834153) (lf 1117024657037197376) (lf 7583834153) (lf 7583834153)) (node (lf 9224371956933029675210) (lf 7748515291257270468616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8657969217)) (node (node (lf 12282175639) (lf 963853888912719896) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023593) (lf 860288693024784392) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990851) (lf 8707709960891962720276) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 1237135) (lf 963862685005742120) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 1004411579561197604) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416036) (lf 6936804531906789441586) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 878301992559493136))) (node (node (node (lf 7305658333200028598407) (lf 131954482479168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 11677466670) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510330785989) (lf 1099000917779185732) (lf 121510330785989) (lf 121510330785989)) (lf 8255135803)) (node (node (lf 88520417976457) (lf 1080943082922672144) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416606373) (lf 138552827412566) (lf 12416606373) (lf 12416606373)) (node (lf 123709890977949) (lf 8707601870102859120652) (lf 123709890977949) (lf 123709890977949)) (lf 3211529)) (node (node (lf 720660063086346376) (lf 1080947480969347096) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064487979) (lf 860277698176778252) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676901) (lf 7453250307880231714852) (lf 15906676901) (lf 15906676901)) (lf 3162451)) (node (node (lf 15100813469) (lf 837761893963087912) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1004403883113906214) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 7748515317645549535288) (lf 16040714415) (lf 16040714415)) (lf 878301993096364056)))) (node (node (node (node (lf 1597573) (lf 92369915838504) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 9150548923247225389096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100949364644900102929465358) (lf 860290894329774122) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 9003074060844199149628) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342651529) (lf 1117009268907638868) (lf 11342651529) (lf 11342651529)) (node (lf 59926403915789) (lf 7896161326730020814902) (lf 59926403915789) (lf 59926403915789)) (node (lf 7986667543) (lf 1098993770618060882) (lf 7986667543) (lf 7986667543)) (lf 139104127525053)) (node (node (lf 12013756563) (lf 123154966773776) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520901268) (lf 8855401042256591503444) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1827031) (lf 9002857861673805905932) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 51131384569877) (lf 9298122867041077215256) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311917) (lf 860277698713649172) (lf 68723839311917) (lf 68723839311917)) (node (lf 2040037) (lf 7748515306650433257508) (lf 2040037) (lf 2040037)) (lf 3178861))) (node (node (node (lf 4630618117) (lf 117660831105068) (lf 4630618117) (lf 4630618117)) (node (lf 2751782949) (lf 524332) (lf 2751782949) (lf 2751782949)) (node (lf 102158438020455122562727954) (lf 1062972119552196658) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139104933028069)) (node (node (lf 24740957921293) (lf 1135039060579942512) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154452497) (lf 1008919572671742016) (lf 3154452497) (lf 3154452497)) (node (lf 1549304248956272724) (lf 6789140484234552836104) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 2023647)) (node (node (lf 10537345173) (lf 6715371531134182948888) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 122608700391487) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 7748380189865518874644) (lf 942187) (lf 942187)) (lf 3424567)) (node (node (lf 8117288054694580748428) (lf 116558702215196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 1099000914557960212) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 9002893904764476096550) (lf 15906726059) (lf 15906726059)) (lf 3416479))) (node (node (node (lf 2617319431) (lf 1116999922186387510) (lf 2617319431) (lf 2617319431)) (node (lf 11342749833) (lf 1117009263874179116) (lf 11342749833) (lf 11342749833)) (node (lf 64327135158341) (lf 1004411581171810364) (lf 64327135158341) (lf 64327135158341)) (lf 16577781943)) (node (node (lf 9731956875) (lf 7600815242275805528080) (lf 9731956875) (lf 9731956875)) (node (lf 11289668611578869858322) (lf 123159127523406) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 6789068428839538032652) (lf 1810525) (lf 1810525)) (lf 17249050849)) (node (node (lf 12282159239) (lf 783709902341521432) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242289688) (lf 882810539452432392) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7852630117) (lf 9002893894868871446548) (lf 7852630117) (lf 7852630117)) (lf 3260741)) (node (node (lf 1826959) (lf 1134999473395957800) (lf 1826959) (lf 1826959)) (node (lf 11953940565910645915652) (lf 1004418176631062564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554371817700) (lf 7748479285549995622450) (lf 138554371817700) (lf 138554371817700)) (lf 927831143100301328))) (node (node (node (lf 9740061023700435124228) (lf 13826023502) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094009387) (lf 1008901980485582894) (lf 4094009387) (lf 4094009387)) (node (lf 117112149942421) (lf 1004423676470984774) (lf 117112149942421) (lf 117112149942421)) (lf 16980598971)) (node (node (lf 87970662170764) (lf 8264925050528321617936) (lf 87970662170764) (lf 87970662170764)) (node (lf 12685041813) (lf 138553095848026) (lf 12685041813) (lf 12685041813)) (node (lf 123709890928797) (lf 6936741460621285212172) (lf 123709890928797) (lf 123709890928797)) (lf 3195149)) (node (node (lf 828750302635262088) (lf 119856968712216) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 94905178124558541550600218) (lf 860280996711710732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986798663) (lf 6936777502612443775012) (lf 7986798663) (lf 7986798663)) (lf 3211609)) (node (node (lf 1008894837687255184) (lf 963862685005905960) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1613961) (lf 891817740720455718) (lf 1613961) (lf 1613961)) (node (lf 17248952557) (lf 9002956965054864048184) (lf 17248952557) (lf 17248952557)) (lf 13087473688)))) (node (node (node (node (lf 1204363) (lf 954870334661230632) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 95661806960684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998018190) (lf 1004418177033715754) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306045013) (lf 7748542345840383574084) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5033271307) (lf 1080981569252753494) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 954865381221597242) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 1099008066416705644) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445872513899808129212)) (node (node (lf 1220629) (lf 7896161305839299887120) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9150666041026793046100) (lf 1499191) (lf 1499191)) (node (lf 8657838161) (lf 1062926485121794060) (lf 8657838161) (lf 8657838161)) (lf 3227941)) (node (node (lf 86322065875085) (lf 6420223628153316507676) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900736126696652828) (lf 1004400583371014164) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1974441) (lf 7748524313849688014884) (lf 1974441) (lf 1974441)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 131954482479148) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 131948912050220) (lf 2751782921) (lf 2751782921)) (node (lf 133605092909203) (lf 1004410481391730744) (lf 133605092909203) (lf 133605092909203)) (lf 16712114389)) (node (node (lf 86321394720907) (lf 6420151563962208682000) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583686673) (lf 1008922871206674496) (lf 7583686673) (lf 7583686673)) (node (lf 1794139) (lf 6789167505832317108232) (lf 1794139) (lf 1794139)) (lf 9445859000902036996286)) (node (node (lf 14295441557) (lf 7895963151853741735960) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 1004384089891045384) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 6789203541226405904404) (lf 1925349) (lf 1925349)) (lf 3506491)) (node (node (lf 1319063) (lf 131951865233436) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 860285396368900132) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 7231970447087142141994) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1008913531397734458) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 1080983764853276716) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241820693) (lf 891820491177246788) (lf 6241820693) (lf 6241820693)) (lf 70926621122617)) (node (node (lf 11745222795) (lf 9150341744470226436112) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 117661971955796) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605909) (lf 6567779557548658819084) (lf 68725718605909) (lf 68725718605909)) (lf 3162371)) (node (node (lf 31337759285257) (lf 9150404799263056248856) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107875993) (lf 945860934235734024) (lf 101717107875993) (lf 101717107875993)) (node (lf 7852564517) (lf 6272640672762163413028) (lf 7852564517) (lf 7852564517)) (lf 3227975)) (node (node (lf 4362346525) (lf 7822203205952626606120) (lf 4362346525) (lf 4362346525)) (node (lf 56630687948871) (lf 1062972118612672548) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 9002893911361545863218) (lf 7584210991) (lf 7584210991)) (lf 1008913528579162128))) (node (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (node (lf 24741897609229) (lf 123156980039726) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470204565) (lf 1004418179181199434) (lf 134704470204565) (lf 134704470204565)) (lf 2072701)) (node (node (lf 3422724115) (lf 9150404794865009737744) (lf 3422724115) (lf 3422724115)) (node (lf 16443138197) (lf 138554572243056) (lf 16443138197) (lf 16443138197)) (node (lf 1008927827197329564) (lf 7231925394598193938444) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3391763)) (node (node (lf 10537361555) (lf 138548666662936) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 1004403881369075724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892551) (lf 6936804524210208047140) (lf 1892551) (lf 1892551)) (lf 3391835)) (node (node (lf 417827) (lf 1134999473396121640) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 105014501179430) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 8707746011679214305340) (lf 7852679219) (lf 7852679219)) (lf 1008913529116033048))))) (node (node (node (node (node (lf 90119) (lf 13087506460) (lf 90119) (lf 90119)) (node (lf 10773096719422698307588) (lf 136350717116456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053955576127045770) (lf 1004423674323501094) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 7748542341442337062972) (lf 16846332147) (lf 16846332147))) (node (node (lf 92918464454789) (lf 1008919579315667022) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020201997) (lf 927841584031465526) (lf 3020201997) (lf 3020201997)) (node (lf 1098999269653250196) (lf 122610311200848) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 114852675792889672121417788)) (node (node (lf 82814444134824463330082835) (lf 963849490866372624) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443187365) (lf 8265105228598277226574) (lf 16443187365) (lf 16443187365)) (node (lf 1826911) (lf 8707691942095406694412) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 14698111123) (lf 7896161310237346398232) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 1004413776973873164) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577781927) (lf 7453331372673524531236) (lf 16577781927) (lf 16577781927)) (lf 3375457))) (node (node (node (lf 1089541) (lf 1116999921246863400) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1116988373152940076) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 1004406082942500914) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250566740) (lf 9003002015344788996178) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11476770955) (lf 1080983768276009050) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 14227767360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967255) (lf 8707493781512778776584) (lf 8120967255) (lf 8120967255)) (lf 2105567)) (node (node (lf 10182981044251920580612) (lf 8855446040869469945872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 9150593986731289870426) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1153045214564941984) (lf 6936714443421567451156) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309863)) (node (node (lf 103914654638221) (lf 1008892084880769052) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150198940) (lf 891817739512496148) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742763) (lf 1062939679261327396) (lf 7315742763) (lf 7315742763)) (lf 3342709))) (node (node (node (lf 11074117765) (lf 1008913530592428078) (lf 11074117765) (lf 11074117765)) (node (lf 3825541129) (lf 15033172012) (lf 3825541129) (lf 3825541129)) (node (lf 6241820755) (lf 1004418177973239864) (lf 6241820755) (lf 6241820755)) (lf 7986667575)) (node (node (lf 85771571798154) (lf 9150269686876188377104) (lf 85771571798154) (lf 85771571798154)) (node (lf 7583834157) (lf 1080981565829988416) (lf 7583834157) (lf 7583834157)) (node (lf 104576584825608357357895706) (lf 6936804508817045258248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067521)) (node (node (lf 5838921751) (lf 83567179038744) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 860280996443275272) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 8707691946493453205524) (lf 1892547) (lf 1892547)) (lf 3408193)) (node (node (lf 1269903) (lf 92363272060968) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 882810541331480612) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 9002893906963499352106) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 756694357259911184))) (node (node (node (lf 13355835527) (lf 116553870237760) (lf 13355835527) (lf 13355835527)) (node (lf 129205167022219) (lf 1135039055815114796) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995510293) (lf 1004418178778546244) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315284664)) (node (node (lf 44531361882121) (lf 954842291477250064) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 119861129461846) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057693) (lf 7453223273088327909388) (lf 68725987057693) (lf 68725987057693)) (lf 3326211)) (node (node (lf 101715094446217) (lf 954846689523925016) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614182553) (lf 1098983321566609416) (lf 136901614182553) (lf 136901614182553)) (node (lf 1876133) (lf 6936741473815424745508) (lf 1876133) (lf 1876133)) (lf 3490127)) (node (node (lf 6510092321) (lf 9297942731852075089960) (lf 6510092321) (lf 6510092321)) (node (lf 12027736546106338197510) (lf 860285396503117862) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 7748479288848530505784) (lf 16175194287) (lf 16175194287)) (lf 878287699444989976)))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 9150539916047970631720) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535523139655) (lf 1099000915765919782) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 8117513251714218213436) (lf 16577880243) (lf 16577880243))) (node (node (lf 92919001391241) (lf 981901280086278228) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315234829) (lf 1135007169977516086) (lf 7315234829) (lf 7315234829)) (node (lf 5839151127) (lf 1004423677276291154) (lf 5839151127) (lf 5839151127)) (lf 139104664527069)) (node (node (lf 14161191059) (lf 1134986279256588304) (lf 14161191059) (lf 14161191059)) (node (lf 16443220117) (lf 9150593980134220103758) (lf 16443220117) (lf 16443220117)) (node (lf 778319) (lf 846753701128798220) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 15944730714125) (lf 8265105198911463276568) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 1004423672578670604) (lf 68723570860077) (lf 68723570860077)) (node (lf 2040039) (lf 8707709969688055742500) (lf 2040039) (lf 2040039)) (lf 3162467))) (node (node (node (lf 4630585349) (lf 1335340) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 1080963973643681836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 122607492530226) (lf 1728595) (lf 1728595)) (lf 139104664576213)) (node (node (lf 13624369291) (lf 1117015865977405536) (lf 13624369291) (lf 13624369291)) (node (lf 3154485265) (lf 16107044928) (lf 3154485265) (lf 3154485265)) (node (lf 6510256153) (lf 8707529810309797806088) (lf 6510256153) (lf 6510256153)) (lf 2056415)) (node (node (lf 10268876947) (lf 85772107743256) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669463) (lf 122604673818632) (lf 135802102669463) (lf 135802102669463)) (node (lf 942181) (lf 8117306064141126238228) (lf 942181) (lf 942181)) (lf 3309875)) (node (node (lf 121508719730837) (lf 1008892084880932892) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 1004418175557320724) (lf 516151) (lf 516151)) (node (lf 16040960235) (lf 6936741474914936373286) (lf 16040960235) (lf 16040960235)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 1008913531129298998) (lf 13221798021) (lf 13221798021)) (node (lf 11342766217) (lf 1080977167783411756) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 1099000916973879352) (lf 51132995625029) (lf 51132995625029)) (lf 16712130743)) (node (node (lf 5301739535) (lf 6420223621556246741008) (lf 5301739535) (lf 5301739535)) (node (lf 7583637521) (lf 1135043453861691456) (lf 7583637521) (lf 7583637521)) (node (lf 8191345281055680184474) (lf 9002893888271801679880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8657838145)) (node (node (lf 14429659287) (lf 1008889885857513496) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023577) (lf 1004403881100640264) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990819) (lf 7305793440084505690132) (lf 1990819) (lf 1990819)) (lf 3178821)) (node (node (lf 1564823) (lf 1008898681950535720) (lf 1564823) (lf 1564823)) (node (lf 1459221260487139394) (lf 1004413778584485924) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1135039063399416036) (lf 7231952437086679138354) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 89619861864464))) (node (node (node (lf 1122313) (lf 136350381572160) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 927837185984954414) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134705007206611) (lf 1004413780866187334) (lf 134705007206611) (lf 134705007206611)) (lf 16980599027)) (node (node (lf 720655664502898824) (lf 1116971880478507024) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416606357) (lf 123159932829786) (lf 12416606357) (lf 12416606357)) (node (lf 139103053766869) (lf 9002749775282748817420) (lf 139103053766869) (lf 139103053766869)) (lf 3260681)) (node (node (lf 828750302635278484) (lf 1116976278525181976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 32439015923739) (lf 1004392886252634124) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443547845) (lf 765702101975515172) (lf 16443547845) (lf 16443547845)) (lf 3277139)) (node (node (lf 10805780625) (lf 11274813480) (lf 10805780625) (lf 10805780625)) (node (lf 1630405) (lf 860290894061338662) (lf 1630405) (lf 1630405)) (node (lf 1974385) (lf 8117450199120411656248) (lf 1974385) (lf 1974385)) (lf 89620398735384)))) (node (node (node (node (lf 1138823) (lf 107213658357800) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 8855446054063609479208) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 882810541734133802) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 7453376426261984362564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6198790635083801870468) (lf 1135023667417153620) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477723149) (lf 8855446061760190873654) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553951430) (lf 1099000918718709842) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445872513900345131228)) (node (node (lf 14161240211) (lf 131951059927056) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476094877844) (lf 9150548947436481200212) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1827023) (lf 7305793435686459179020) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 85837127663781805736280084) (lf 8855446045267516456984) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 1004392886789505044) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876137) (lf 8117450188125295378468) (lf 1876137) (lf 1876137)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 123156241842220) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 116553870213164) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092925651) (lf 1099000916571226162) (lf 133605092925651) (lf 133605092925651)) (lf 139104933028053)) (node (node (lf 9887652990688889487364) (lf 1135043458626453624) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686697) (lf 1080977167783411776) (lf 7583686697) (lf 7583686697)) (node (lf 1549291054145634328) (lf 6936714436824497684488) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2023615)) (node (node (lf 117108525703317) (lf 756688304577249304) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 122608834625599) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876579) (lf 9002758786880050085908) (lf 876579) (lf 876579)) (lf 3506487)) (node (node (lf 8117414157133615939732) (lf 117658213859356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362575929) (lf 860278799299035172) (lf 4362575929) (lf 4362575929)) (node (lf 16040943787) (lf 9002956955159259398182) (lf 16040943787) (lf 16040943787)) (lf 3506557))) (node (node (node (lf 4764803079) (lf 13087752250) (lf 4764803079) (lf 4764803079)) (node (lf 12416524425) (lf 1008923970718318636) (lf 12416524425) (lf 12416524425)) (node (lf 46734814781461) (lf 1004413780195098684) (lf 46734814781461) (lf 46734814781461)) (lf 16577650871)) (node (node (lf 9731956871) (lf 7895963147455695224848) (lf 9731956871) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 131955220676686) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555817045) (lf 6936642381429482881036) (lf 53332555817045) (lf 53332555817045)) (lf 17249018097)) (node (node (lf 14429642887) (lf 8855220865286147522584) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 1004410478170505224) (lf 12416639145) (lf 12416639145)) (node (lf 7315693637) (lf 8117513229723985657876) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 8191210140627507527822) (lf 783718698434543656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 990896932388569124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554573168868) (lf 8707709977384637136946) (lf 138554573168868) (lf 138554573168868)) (lf 954870333050617872))) (node (node (node (lf 9740061028098481635332) (lf 14228676692) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3020251149) (lf 1080959575597252654) (lf 3020251149) (lf 3020251149)) (node (lf 134705007206597) (lf 1062972120894373958) (lf 134705007206597) (lf 134705007206597)) (lf 16846315707)) (node (node (lf 87970662170760) (lf 8855220860888101011472) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443220147) (lf 131956428636256) (lf 16443220147) (lf 16443220147)) (node (lf 139103322218653) (lf 8707628891700623392780) (lf 139103322218653) (lf 139103322218653)) (lf 3244301)) (node (node (lf 3959660571) (lf 123155503644696) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 1004396184787566604) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 7231925407792333471780) (lf 6912794663) (lf 6912794663)) (lf 3277145)) (node (node (lf 303139) (lf 1008898681950699560) (lf 303139) (lf 303139)) (node (lf 13289160840) (lf 1004411579695415334) (lf 13289160840) (lf 13289160840)) (node (lf 140753663541484) (lf 7305793462074738245692) (lf 140753663541484) (lf 140753663541484)) (lf 954870333587488792)))) (node (node (node (node (lf 1597579) (lf 963877533915988008) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 11677319212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 1004423674591936554) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 8117513256112264724548) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 2885804043) (lf 1080981571400237142) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 1135009369000771642) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457138689183988937637950)) (node (node (lf 46731190542357) (lf 8855391997673941401616) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 8265123247394833252438) (lf 31339772796967) (lf 31339772796967)) (node (lf 106390194929471084095471648) (lf 9003074034455920082956) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3260709)) (node (node (lf 103914386186389) (lf 756690503600504860) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 860288693830090772) (lf 12685107357) (lf 12685107357)) (node (lf 2039977) (lf 8707755005684329529380) (lf 2039977) (lf 2039977)) (lf 3178869))) (node (node (node (lf 10000343173) (lf 136350381572140) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 136347495432236) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056162730178) (lf 891817741928415288) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104664461525)) (node (node (lf 86321394720901) (lf 6715299469142098378768) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362444841) (lf 1080980466318344256) (lf 4362444841) (lf 4362444841)) (node (lf 51133398278219) (lf 6936741458422261956616) (lf 51133398278219) (lf 51133398278219)) (lf 2105473)) (node (node (lf 10537312389) (lf 8264898033328603856920) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 860277697908342792) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 7231925398996240449556) (lf 1990885) (lf 1990885)) (lf 3522875)) (node (node (lf 1319055) (lf 136349911810076) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 1004400584444756004) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 7305757423382114566186) (lf 1941613) (lf 1941613)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 1080966176089964602) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 1080987063388209196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852433477) (lf 1004411581708681284) (lf 7852433477) (lf 7852433477)) (lf 8121131065)) (node (node (lf 11745222791) (lf 9297915697060171284496) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 119860995244116) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 6789140486433576091660) (lf 51133398294557) (lf 51133398294557)) (lf 3187075)) (node (node (lf 1677893641) (lf 837753097870065688) (lf 1677893641) (lf 1677893641)) (node (lf 136901614297241) (lf 1004418174752014344) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778560549) (lf 6789149506826970382372) (lf 6778560549) (lf 6778560549)) (lf 3260743)) (node (node (lf 6509830173) (lf 7895990182247599030312) (lf 6509830173) (lf 6509830173)) (node (lf 47834057990151) (lf 1098983323445657636) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927727) (lf 9002902918560800620594) (lf 7449927727) (lf 7449927727)) (lf 1080953530431176720))) (node (node (node (lf 92918464454791) (lf 16107724912) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964965) (lf 131953073193006) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098999269653364932) (lf 1004423676739420234) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727732084797)) (node (node (lf 5570207763) (lf 837748699823554576) (lf 5570207763) (lf 5570207763)) (node (lf 12685090981) (lf 138555109113976) (lf 12685090981) (lf 12685090981)) (node (lf 9298167940976811344028) (lf 7305712370893166362636) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178773)) (node (node (lf 10537361547) (lf 7822347312344609701912) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1004406080392364044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892519) (lf 8117396144929766834212) (lf 1892519) (lf 1892519)) (lf 3440987)) (node (node (lf 1351843) (lf 113260972589096) (lf 1351843) (lf 1351843)) (node (lf 12175328519691862294538) (lf 122606687223846) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 7453376421863937851452) (lf 7986896947) (lf 7986896947)) (lf 1080953530968047640))))))
set_option maxRecDepth 524288 in
private def p22642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efc34f47918f861a7a3c7c7c10d3d1c5e3dd869e8a731e3c29c47158f2614e2388c7910a7106e638a81b88dfb1c5c0dc46e78e2206e2083c6fd020d0036373800c8dcb1b9400646e18dc2003236ec6dd00193b6e026847907b10dce1d6837286eb0eb41ba44c58a16131220bc50f082d0fee1e083fa87ff0f041ff4435878610d2716c4611c593b361e28eda849309247664d978496365a294c5110a512a362888a8c9d7b080475e4e2f878a38ba754c5151d5136a61d88da89d37079474d4e8587923a1274ac6151d2939662ac8e589cef07b473b4e7b875a39ea203c3c9080d39c61df8e709c8f0ed472342a3876a0a8a154c3b50551107e28b841e84d3080c134426d840609b2135c20304d5133628984cc87b30f141ec440b8792102a202c3c90809100e1e484028833145c20c441d8a2e107219ac3b306690ce61d9833886770ecc19d443f879610fa1c1c3b107050df61d8837c845f0804117422b840208aa118c201046109be101826e88870f2c221444187961102114c2010451127e28a849e893b145424e449b8a2a126a199c3b306650cde1d9833685d308141744271840609c21f6c3c707d910261e48408892f145424b44998a2a1262269c51309a5133e28984ce89a3144c26845238a22148a290c5110a41149e28885269daf0f1c76b4ed186be3b422b6c56d1d0d3aee1e58eba9d63080c7584e4f8a2a393a72bc3b31cad0cae100832a88fb013423e4ee781ee3b96032822c8f5715fc11747138e2606e239ac7ab0e693b8e0f780f69dc3188c76fc3d50eae1e9269bc0fd13d534ce6998d369dbb1c143d24edb8ad60f6276cc5c90b96154276bc06b0b120fb276ac0df01ba00921eac3bd07a93b4e00a854101953b461d9864f029a0cda292c4f30a4936ce16082c3121534d6225846308be3542699cd331a6a11ac6d94d3388b211546994ecf876a03647234ecd83fe010475e853b0195365e0ff857f1d1a003c117470f8e9a1c3a697c0911a5307bc0b549e99a5e365469484531b2d263e25884ad0946263a4acc5e30bc2154249ac95913d224dc1a1893493d30d3c1a489e892b30d441a3834d12b13b2e2bf85a08ae300fc04b404f8ae2013a764c1750e9d3b1e6aa844d1c4127ae1de8039024e3a841ea495d93d625726dac3cb078a121269bcd371b6e115c6da4ec583e205ba761c51103e21b54292437f87620dfa760c1bb038a05aa546c1f10a4927ae546834b068227aa546c9fb068a2a324aec95d12860cfc4b74ebf802a006c04b45838b063af6030822e9d77144c28a843e8b07161c2c186bc85af07f416b4eb983d205aa6d4c67506fd34be6d48d2d089e34ba6d4c46708ae36a275bc56d01951bc63c286f09d6b08042bf822a87030ec41c04eb3876219d41c04eb18b7602c413742a7876a0a9a757c2a31d5b17ac2f485508973122c25c43d1877a0f4269cc1fb01360982294c6db0a5133560b1815f19a932f665e815f1a712bf65788afd09b22bda755c6c30d093aa60a7849a9d4f00d41ebc55707ad1d5e3c287569d4b393409347058f0a1c12751c3510c453a863ac87078e861c1a027c04f019538f62c48e3c9d3f15842bf866e9d3b1b1c1dc4e9b8a121b2c213851e9d330ef42ab83d29d2f19bc36886bc8e5b0f1c28b851507d908560f982148cc3198433286bc82eb1eb439640f9948e170457d40f381f206fc079417182e206f40ba4e958232110a192c3af06493a4e01783d31d2301cc747c6ed0ea13a362b380ca9d1700bc1e94067878e019c07083ec9d13159c743c04701953a1605484049d0700940be81d69d03109c21089108e171ed43854671829e05ca337c6710cde154210ac0d901ed032e0ff8214818f031c00880ca845b080411644078152101a71ec2011c7939fe2b186630b41106e28b80e1083539f62b085b30ba11e2e3a5878d0f1504260228109004939ee336817b06e539e61d886790bc21af273bc51109ea149273ac513076219ec35e4e7388d603f40944e718aee016c1f44e6f83de05ca736c0751cd71c6c376c7af0dd939a62f385f69ccf19d435e420d83ee0832732c0e30189398e3cb871c9cc31b7c3a74e5983ee00cc72c4e5f8b4e0a0c2e2470383d205ba371c7550dc61c0c0944e5d818206740d281d68f2f1ea43cb4e5b834e03b40604e59852a083a72bc65702b20cda3b2c7650f5a1d3a72ac5f50be61af2729c45901fe04a2728c55d041d393e32b81590935393638f8e4b8f3a1c0a724c1b90efa1ed43894e478bce0a9a722ce4505120a1c6534e4599420a3c65c4e43814e0302720c5110a51042e1e4810a865715fc126832b00d208ba085c5bb0162101a084c10b0212075a20dc5ed08350a961da82a48e53145c20d46e98dd21ca23b0c7850ec11d6e3d687648dbf1b7c3ad447d878a11f2395c7ad0e551dbe0a781d68e4b1b8c3b7447d8ade11f41ec42a1876a0a822ebc7ad0e49055e0f580bf0369054e0a981570049174e2eb853d0ba5052e0aa8151004905260a58149004938fe2b085f69c7b01ac1174e3b8e761ef43d8408780fe021c0124cf785120a1c1398cf69c7336b41478cee9c6f12bc25684a1132538d64bd8af909522baa105c1f704150b9e100854505ce08c2719c6a90d4206041bf4e3180ca01a40eb4e2f80920f62716c44908b6355a715c3bd08c20f42714c1e70771) (ReplayFast.packedGroup 6 0x255412e8946852f0ec41da8f6c85030a5c5b8828106162e64018830d181a0bcc5f3825117d6073c0e08bf91d46013c7468bf10082156c5a1816b068a057449b4ea3852e0a041858b9916e209445f581cf03a6070412a8b4301de05ac0ae80e511810a5e14b8b7105020c2c5cc8031061a30341798be704a22fac5fc85a30aaa30243b7827717c52fe61868c0d0616118c5cc429785020a5c7518b7106162e64018830d181a0bcc5f3825117d623245fc4ea3861609445f581cf03820ecc51f8a2b06920d1c4a389c704aa05aa14bc297050123261868c0d06162e641288beb039e074c0e0855b17e2013c12a8bfd01ee2d0c0b580eb02ba22ea14bc30d04a23d9a140cb7117de0a041288beb0382072414b8b990366064c1db89a2852f012c5b8828104a22fac0e981c11d1a09545a180ef076e03944714281852e0a0476e425183a607040e482ff060e0bb41828bef181a2f9c5cc8ea316e206cc0c98f7317e2013c1288b4301de0a2c07288c89ee7064c2fe80fd077a11ac20086ff1c9605d43aa82d91d4e0db476ecc090ede2f8a751c2531d111dbe1d883b50edd2fe623185a38bfa03f42d182d70e5e05d4382879f024e0d3c31145a386860d042d143458bfa03f41a282d70e5e05d4382879f1d46049a1a2c345068e168e0938edd0c4509c61d883b50b46169413880b117f13dc61b685a71a711bde37b871c9edf01ec0738bfc9edb029c1344f6b80ae0fa2726c037024e39341064f698c0604142194f678d521adc3334f65841e188c7b1c7930e3d3d86604829516e13d7e1b68be29ebb15bc021c04307b13d6e1b2813d02dd08a61d983b500c208a27acc3ad0cd61c5a7abc7330e893d5677f820a8c27080c10082a28c1f184c3074f538cd61a1a745c037040d18fe36d8e8a8c5f18bc31f8eac9ea31a947204f4f829e05b27a6c02d048a1574735c0771cd608327a5c055005e01dc74783d09e931b643334e5d81aa035c01240858db2397203ec08500fa00921b9c1770cd60dca7a3c39904ba3c1a7a2cd8f0486332a38ac7230e293d0e2af83d49e0705dc1c88f029e8313645794f039e063c1a79fc2e106fd3cf60a9849c8213029c10181089a8f029c0644cc99992057c6a34f3b8692051432283269e730a3c1448cde9e6f341c1438d8081f303e457b4f35895612c45894f3382b2127a0bec17d0365045e2598e348227045c08981d69e6305040d94b11801e005c0644b05876206040eb46798d4219dc33c8e3f0aa124865828423124124a609b816c9237246c595892b08462c4248dc91b084e1094587491b9252108448d4f2f8bda038420e4ef5870e097477a4f2d814e3cae2da826c9e073c0c0cc422581be08941534f29807a030278ec5ed1e393c9e15081cd06753c962dc826e9e473c0c0cb4e7b8e7639ea790c15909391e1e36287869e3f3b5415344cf87960f242674f1d81c20a9a20dc41b1d6238aa78dc1470c8e36ca0c3c18703ad3c0e386873c9c57038471541ed83da3c0a78cc0491d993c261d88f0880bb017404b4f17838e03da78ac1f30a51123e3a181790cd206e424784c49e271b547204f119dfe0f52763c6d51d8d3c160bb8f0482ff05f40bf80249e1f06140eb4f0d829e1272782c3911e093c2e32886bc9e1319dc1bf860f8c1e1af2783c1771e0b19ac1ba4f038db6149a3b7c5b504d504ce28a876e825b04cc09680249e030a8415385e904dd3bfe39187589dfb023c0f78ef91df707340b5467b8cf6134a77cc08f03de03ba77bc14d066d1ee602280c28e1f1c3c3dc4ef582f619b41ba415783d202440ab814902d93bce0488ee29de3018411647878f0e1422777c57f04593bb60f68e409dd7071c07844c78cd2131a731ce630b8d3ba60f4813703693b8606c82a49d8f13dc72e4eaf81b239423c5c78b0a113a7e0bb81989d3b07c47204e938dba1d3a745c1f30a4d39ce0f98e409cbb07b42934e5b82f219a421884c49ca3179c1524e2b8bda0a92392c7250ea938a633484c48f3b1e7434f47878d0e1e743c4405f8dce1e1a02ec05d00be075a388c6e50e2136ce0dc879092bb179420e47c38ab63b823e0ce430182037415047bf8bce0a8a3dec0451cb91eae10087aa8f770ed475745838402160a3dac3bd1d251ece69a8ec68a4b144429247af857e36ca3d6c93512b91ea61008e9e8f470eac74e43d7877a0f5a3c6c3bd1d151e1601b8e508a3f00f472d4401807239ca16ac1fd05a9081e0fb820684c307ec130425f83f6097a1e0c3c108011426284851e87c70efc1f143e9877e0fa2193c3af064d087e0fc821e843b07e410e43fd87820ff2104c1f70411083e0fb820e85b307f416c4781875638a21dcc3ab07710f4e1de83d28e9b00e471543cf877a0f3a219c3c308650f961df83e487cf0efc1f344c78a16131a20ac50f08291bf63a686fc8e7f1d3439f41b98f1a06e2386c78d0e191d9e3c687668e871e343c0400d8e860032391c7430e451bee3a186fa8de71d0c37947318e861cc2372c7850dc91de63c287788df31e1437c47718f0a1dc2083c7b5020d1e763da87b28efb1ed43be47178f7a1c5a373c7bd0dcd1cee3de873a8e671ef439947938f3a1e8a3bbc79d0eed1d063ce87408e731e7439c476b8f521daa37bc7a90ded1dd63d787748ed31ebc3b445398f5a14e236ec7ad0db91db63d6876c8d3f)) (q (ReplayFast.packedGroup 6 0x1c7c0ba87050f2604a409382810b4630342ef85c706de010c60281c90e3205d438f879304a22edc01b87210e0a04a409382810b4630341ce8c0904e21c743cb819b01a22ccc1d883a9076a0e241cb85c30d9a19745f582f117ce0b5430186010bfe0514600832708de1cd453585dd0f1d19761b78043180a07241288bb7006e1c8438285528b8f0dbc0218c0503921c640ba871f0f2609445db80370e421c1409481270502168c606839d181209c438e87970336034432e8bef072e171a32ec0d106060bdc5f58be706820b5a2d1c0d103ba08243128623072e1b1c1a78bef07722fac3a482eb0e6a2f9c79d82d6873b09445db803706de010c60281c90e421c1409381290e3205d406883b10d1e05845f5830305e22fbc5f38389072e0b64551860308de3002140c251176e00dc1b78043180a07243908705024e157c5f883f5050107260cd8251176e00dc107855f17e20fd40e4419b84a22edc1d8827b03362fbc5f1827f04fa30245b8869503620e9a021c251176e00dc06881f7008630342ae839d0cba1e121cec043181a08241288bb70aba0dbc01b87210e3e1c143c9839c80870dbc1288bb7006e010c5a181c90e421c140948127032a05742d141c9968609445db81c904863a2a2d1cbef06062faa021c251176e00dc068804317e2157c2d18721041e197615f820c8b4709445db855f006e0fc63ab83d4808713540e786a903821adc2b7804308e6149c600849b07e22fd45fe848b0a362ba22a9c161024d0e7609486250cfa0e721b8c46318190d5623583d4864315bc1b841c984a207245db40d184a22edc06881c99cc6066e1288bb7052e1dbc7b040d183360dbc1288bb7006e0474068852f0abe15745f88c0d06420d5409486ff1c961db438f8e8b0aa607244d686410b4507261288bb7038207240db83030cba2faa2d1cc050d5207044d689b108e6149c60089af09b210d22a9c477146d0d561908251176e03442ae8c0d0abe2fc40cd8355073a301423b8aa6873b06341d88195074e2fba1aac251176e1564604855d073a3032190c251176e03442ac8c090aba30340cd832106aa0e763478691180a06545f74355831a111435481c106aa3014720850486ab13a4559432184a22edc068855d181a066c08e85530abe2fc419083550606073c358894707ea3ae21aac1c1039206cc1b881b6864309445db855f17e2066c08e81cf03821ac449683f502d9034e22e8c0481a309445db819b006e083c390871f0e820c8460685630b4603441aa80d3073a2fbc1d289a281a711141288bb7006e083c38e879701a62fbc0c98b711c5e11845f840d38d22302413885c681a31c141b78251176e00dc0fb8b3307620ea41d983b5024e04a40ec80d315862a745388a8910ce18e40bb81451582034479d40d38e0a09445db803706de04a409381d903ee2ccc1d883a907660ed431e8641159e21cc54f8a8f14f63cec0bb814501a31cdc0dc80d301a21b922d1c321181a09445db819b006e083c390870506de0ec433e8355024e04a42d18bef07222a6a1aac321181a158c1288bb7033600dc107871f0e721c84382836f088a11845f886b1024238bc1aa46b182be1184545435596e211142b1819b04a22edc08f819317de0c0c5f5844d08c230045f886090c8619641aa865d848a0fd45a145df97de168e181816117d50dc623b8e2e864308241288bb7033600dc107871f0f261c843828463064108262fe820917cd0c860cd836f07660c84542436f81fe03f4600811917cd0c863118251176e00dc093832106922faa190c251176e00dc1d98623024e19640ad836904ae0a060af8b4282330ec41d981190c2a0ba2104c3b1076617e42fd82e9023230020cdcb99119230241288bb705020c3c606855d0412066c5b882950b4508261878c0d076219f434083a7035e30120cdcb9911923024138828105ea2f9c1878c0d0bfa09445db830117d60e1459986b107621aa41d483b30d6e0ed405981ab052e0e9c5f1869704fe135450e882b146628ac4d1837106de0c840cd870917f215740fb865d068e1c5c10485df0e2923261288bb711921dbc731c27317c523264648281061e0c0435486b717f3199c51f48c985020c3c60683010cbe2faa140c251176e0ec41d98bef04f60a045f382ef05fa04345f58c0d05d215742fc88c917f2083c38f87930cbe188a5fcc251176e00b401d8a8b97f22d0a464c3b107660434174861518020bf42258c0c8b4709c41288bb71cc63962138c5a704e22f8a140ca8b18122fbc13d86b10d520a041848c0d0d321a0c520428184a22edc5458c090ab22fbc13d8beb0482082438c872b05022a2c6048bef04f609445db83b1076a2dc40198f71143a28cc5f188c904e20af42d14a8b95162fba5fcc3f517e12a2e13d83b114661dbc7af427b84a22edc149827b1db923261288bb70ab2396413887210e3a1be43cb80bb0722171a2d1c251176e396438e87970ab217121a2cacd06922a2a140c3b114660a5c7af425187620a04023829717c63a3412a8251068a2e6417c830b17ce2fbc1b682751465094614080471d1a09545a1825117d6073c0e981c1076a0edc5f782f306160c345fc8be7173205ac606802b02ba168c46482ad058a03dc45e495f876e2fba1a2c11d05020a5c5f1825117d6073c1d881c1076a2d0c0b5815d12be) (q (ReplayFast.packedGroup 6 0x24b63048eba923706cc27e48c9821e110245fcb8b16f221ce1e58e9490cf144c28b882b8b66100a300c6010cd60b623c7c3a11b511e163698e6686bb0d7419c477183763baa3abc05b04391d062bf87148e6f0a543c24281813a169414047258ee21cba107c291041d19ce33984cc8e3f16d42ea41b98b6a174204cc09903711c7604e85a507f91c6e2d382831a711c56194822e8e0b3a9472c46e78cae3cca372c01d01911ade39283d48c1705b412b816e8bff1b9c3a2439b820a0e6a2a9c55f0076083a1f8c55f01a700ec069439b8c0610d21b8c00b05b1027e3c9879880b33b7c312400d83f2027c02c800c86ab0fc43974327889a154a104c01d002603120e7c2350085066e23083d482330abc1628a7680e303fc093404d864e0832021c04307660ed41b88eb50496093c10480710232066c026803b005e2cfa026c3b3076a3ad4127824b009a2f7c1878bc5039e0ecc1da857f0462003c00b80c503820ecc1da8eb503a6093c07b41cf876e2cfc0e981c101de1b94480404d8abe0ecc1da8eb5046608342bf8231002e003c0e78287050a09cc0268b75182a081e0d580c8839f1c7c3a087210eae1bc41d983b50afe08c40298eb504660d5403b871f0e821c843ab83b3076a3ad4126824f039e07045b3830f02e6081a1aac3b3076a3ad4127815b02c62d9c187820787660ed475a824f05fa2d242bf82310032003c5a883b716a20f542228143031a0e6c1b6804d168d066e10483b3076a3ad4119824f0496066c62e8bc716aa00b41aa85ff040d0466038820907660ed42bf823100a63ad4119824f049604645e38b55174600b40ae80770dda1c6c103835584e6013460b411987660ed475a824f0afe08c400c80530466066c1aa855f0076046459d8ba7041a17fe39086f10bbf058c2ff41198076157c10687210e0a1bc42308161024e03f407f811900ee2d2208cc3b107660464174860b19290d561d983b51d6a093c119824b03362f2c59f8b95005e05742ff86ef1c960d54230812686ab03f407f8bbd02322f4a038c20907660ed42bf8231002e014c0078eb50466093c125819b0bbe01c42ad835517962cfc5ca802f02ba11ac2ff8e8f07a90d561aa816302c22cea1aac55b0076083439087570de201dc1aa8b3a80e32f1c5aa8ba30aba00b40ae820d0e421bc403880e301ca03145c045df84120ecc1da857f04623ad4119824f0496177c5e3855d16aa00b410687210de2005c029800f0d6e058c73280708d6f15745aa802d041a1c843788053170203940b180708bbf18641d983b50afe08c400c801700a6003c75a8233049a093c125855b0bbe1adc222846508aa2f5c5b08c8d007604641068f4d0e42056c378814300ea0c4c07281ab17191ade2ad86b7005e0f54366875901c61c8c062820d0dcb03945b646b78ab6171c59f45df87660ed42bf82310032005c029800f1d6a08cc126824f0496177c35b81ad01911b3601786cc8d6f156c35b8b3f16da00bc07286cd87aa3a3c03a46b78ab6171e01d85c68bbf156c30c844508aa1b3435b81af0e2a00ec10687210de2177c3728b5c8bbf0c4c08c85df17111c565e986e582320c4a35bc1cf03821ada366c445039e07040d686b782e6050a104c3b3076a15fc118801700a6003c75a8233049a093c125819b178230ec5a6855f00761b3410587210de201d435b80e301860ecc1da8eb5049a093c5a6824b178200ec119819b0abe1b3410587210de21d5c1ea86b7041206b422d8c488d9b09cc0268c1284130ecc1da8eb5049a093c5a6824b178200ec2af857f0462014c1198b9f04121c8410646b7987e2dec02b85de809b0ec41d983b504d6013413446b1938a0ae44e345cd8a861732354c5b3080d19762358d368bff015c03b45df81ca01d22e3cf110419168e02b815d00ed107604d80b686e315941b841178b462ba408b897286e31adc021819b039e12741b886bb03a61aa40e083b3076a3ad41fa824d02e616742cf841d1c822d6c07b891b0b87168c4b984b315d116b62d683fc86e3010c1b886a90382390403781cf07660ed475a859f049a05cc2d1c4891c6a129c2558976875312fc4dc439d881e24421b8c06f0086066c0e781c107661adc1da849d15522a4475a857f049a08c40b9800f12e60f640f083410b3e2bac1d986b70086066c0e7849d15222aa435481c10d923cec259873315d21d142928e7707722bb41cb89b685ab12cc58f427b827a05b2128c8bf06862302104c6f10393057c03b419b87660ed4068c58900d608c2026c543002e08c2021c043173203445f886a90382066c2938bfd009a30140e786b703920f6423a8c010936146c574848b07de2fd20e4c0d10aca2fc2068c19b180a010c5cc80d1041211940e4420984a22edc01d855f00862e6406883d50eb21d543918793041a083c13d8bef06020c3c5f58c0d069a0824311419b84a22edc0cd82d517e2157c01d836f841e0c9e390875707a50b56021812117310a0638c87210e3a1d6c37c879707fa02dc21285c484e3058c03b41c9981a0c24187895f17d504862b28eda81a73c44107404380860dc402180d306de09c41288bb7006e0724390870502421bc4021846117e20c845b8819317de0c0c5f583f5168609147b7427180861114230815f17e23d745a1404386de09445db8037008630140e487190e42) (ReplayFast.packedGroup 6 0x2c96595899b09522c927c3c377062d3e1616382c912093e0e16382c912193e0613c8d64810f0614043411982320b1c16482b111e13cee034822e9437286c15f82c3159933b679d8cec9edb2abc1568a7e9ecf02947b648db92560b1456647af91b61ebc16382c911a12b0601e8f6694ef369c1478ce893f30b1c1588a6c93c7278c16382b10586275a4b7c96f159612bc560471181fa1c424f1ca7713f20ab44f14f7f80d608b27bece8f00f53dee25988c49ef301547454ced9ae209dc6764f77818a271e06e89c69eeb09e46594f3b851e09e466d4f338d92078479d4eeb9b4e09e46b74ea78d5a1a947754a819502265c256898a950312cc2588b189217071c79982a091ef2b241568a808233046448582ad11ed29de15f82ab14ed236e75387af11b53dce0a68e6e9b6719140a28db29ee30cac0eb4f6f929e129c4a64a57896612ac52b4a5b92a629842548a5a9edb06840604f698e4e1d847384f67814a06840644f61928a12cc5114f5f9d4a023c7aec9470576251279acf35147d3d5e15d8a1e9e773cec7ab83b89e9b3b7404789529e6b0aec51346cd81d61b32799c379015a3c02790c931059a251a4e3c0a7054127164a382d111750ade15b82bb059a271215bc9c7056e2872788c4ab14b13c1e47382d1146d3bf60e680ee9dd713cc34b4edf947e0b344e94edd947e3aee16888ee9d4b3a9415e82bb11c53a9650e82d111c10d760d880c6817708841ae40b99d4a2392001c0bb000602e2745c02f1d153ad655782bf14093a9e16282c113f13a961688a349d4717c46c44e959d2a238c16688cc9cb7396c51a4e95859e0b444e34e8b80ea3a3c3c64e6b83020dfa733c0d90541399616382c313dd398e2598a649cb70b344e44e3785722892541cacd055a2a0a71ac2c7056229e250dca1b058e27ea6e1c0d91a7307ac07b4d37814e031264ac03d018932360f581b298bb3174146828b19d93176670828f1b1d31264fe8399133d30fe07e8be6981b0b2c51e470580661c1233cc6ad0cf1054e3288152978b00e45e24583806a0f4a114c2290b051f1e60687c68813263c204419989b606623c2c3b10f091cde0fb87369877137c72d4c178abe305a12fc28304bd24b6222892c86bb05341ae437387220dca338c1f10ce1308e1de8ea68f031b3c3c047f980821fe2610c0db12b9305e01d83d2982b06ec0e380f498270a141398dc2981b0ad415788149813302415682b31029302640c82ab10511f1e3e382ab0f91097e04d85a704bd301e2ad83d487d73c0413441538a9e15340a9802507d61272602c6571e41300632283249333029c05182a4925307a449447fb83d6035c0eb422b86b60d8c11547f984aa3a322e1c7f90ff61542264c6590b85102671b89991c6e129459140af815e13242044bfd814e09ba0c3c513030d2fe60f980f497eb07a477e808f017e02f40a4816a925b1134231846118da24b46334bf196d611342318b8b17022e4a0ccc17903312fbe0ef81968333077c0cc4bed858e0b444754ad7881e2b5a5f5cc831536308a5f3c5fd05ad2b9e28a851309b62b9a4dbc515136d2c262458b0897c71db42194bdf89163da25ebc5150a262dde304844284ff09fc5bb4aeb9e322baa5e9c3370f592f2e0d984fe8b4700ac2d145458a2a144c2a246938a2a145c34944c38a2a145c261456f8ade38ba5e3c1ab0f712486288851712362c6c4c6809112410c9e07f8326978b115c1ea4bbd9ec608325dbc037024d2e9e0d684fc9747145428b8c031dae31ca5a2c5150a2e2d6476b8b44973f145428b8c411dae2fb25cec0a704d92e6602a8e6a972b2ebc4398b9c971b1b7c7384b89897e310a5c0c46f12592dee23c83d896eb0a5413e8c2096e3273c4e684a912612db608282d896cf103c3bf4b61862232725aec18d0cfa13fa5adc40f09162602547c1af0a22144c23d8a8e96ab16d413748c9863e2fca238c47111911a4e5dc8ed7179911f6288851308ee1a4c23e4b5188422eb2261cbf31dae317a260c4c3098236ca5a4cc071dae31d25a3c92d0892323a5a1c5110a26137c2728aee873712fc1cd4b3b86222f62599c6910e3d1b8e37183d0963f144c28b8e8496171444289868f0a012bb629a83fe9237246c2888515162e12a458d491b8a2214543c1c4b31e6911f619085110386072c289847d12351a4e34984fa8eff016c2bb83e68e7f12cc585454588823aec00c85450e591bf607389108c030634461400d8bfa1c1c2ad83bd080203f4312862303b205e430082d905ae13842628391028a1dfc3c187350e7e1bf479d800d1e0d0b5628885150a2612ac16a4aeb8d5e1a9c288851309f613f40d8869888e711cc496495f8a22144c4af4ae9824e2b3e725875507a12b0e34785110a2611ec27d4aa38ad63b6a54fc13509fd2a76288851309f52a6e2898517152302c42dd840a951f1a4c27f4a8b8a22144c461c67d0a01104620984111b651016073840f1185100e1d2869887b3144c28b84050806004429e83d8951310844bc4a858f26187a535c5150a2621ca519c141036d26c632086af0d4e0e9434d49af8a2a144c57384d915d9048e7508122923b108c48e49ad8a2a244c28a8517135a108c56849ad8a22145457449a3888a11244648b8a92e7145428980fb01fe03f45c58b790c2a110a4afc68f09f5232628a85131191)))) (q (q (ReplayFast.packedGroup 6 0x3d2358c0b911d61ac446688ba91d723ac51f46b189661ac2315c2d30c552536253894d129710dc24d42bb8576254c52a8a6085773ea44a58a5083c702e435282bb03c63a747ae42bb81720aec0f18f5d0bde0adc7af89a986c228e215dc0b91f2617bc15b859f01720aec2568f3492630d8c41ec6390ccd078e05c85ef056e167c05c8f35017212cc7c986a51ce6078a3e5c5b71739100e35686a508051e8e7ac866b07221ec434245ff8a1a30ec334877d0d3d14962bc85a08a1f0dcc1c881771e450aee51082bb146d0d9e2d785d083c702e405dc5ef1d4902e67c78931017202ec3e5859f0bce078c41a8a5e83c7179c532883b107a3ab43598bed12a23e9c2538a58817717b42f380b9149e143c7c7883b107a3ab449886a50d6623b406787cb1cc6254405d8a3d145e0eac0f18fa714b2051c1b38a650686129c52f81f10a4e149473b84eb14ce26a452e83970f4605e42ff43678d4a1acc1b34e638bce398c2cf8a649cc7179c7318a5f107620f47568f110d4a1acc21b8f8d0935398e2cf8bed8bce398a3e5c5e70172294c5f680b90bce24c474186b31f1e20ec41e87ca9d07179c05c86a51d063a744a84ea785c60dfa741c5e7017212c45324bed817224c42cf85e714773e2452f47cb9d5a0d8c3168f4881731f2c4988835017123a60a48e828c5f18bc753483581260852414c357105120b6183869890530884416462b8d5a1acc21b86330c2d0d9e1b3862b0ccd1f2e498859f0f9624c451d8bed012603644148ee3129d20a6414815b14ad20a63e58a610d663e3c2f585e9126220dc51d8bed012603642588ea914a11f2e498859f106a24c43e5882901b223a44a98f4d1dc528e609e8170938b04ec06448e981b2129c4a6808f1dc520b616f833490533b742538a3905a223a23e5c835126217a42f58f8f0d661f2c06c8fab10521acc049882d12a63aa44a547cb8bd217ac7c786b31dba27143e584ad1f4e3c1a416c09303de054c77c482996e215440a783cb078e127a3e5c7cb05a220a44168550906b20d42cf8930892f0f2c1e38496906b056c52b89311f2e3eac06c85e90bd63e3c359809314aa20d42a88ea9886e3eb230ac205079618542a8494b9f5229544a54b718fd21fac2a84839907e21042a84837906e20e42a849cd86b23bda498c6a512623a742f38c0d126207bc7d580d91f1e1a9435989cd107a297c756809101de054c52c84a714ca12847908a52939b179c606893103de3eac06c8f8f0d4a1acc04880ef16e22734166882d14763ab40a98a391e423aa24e6c93116e23e3c35286b3139e3e944e68f218c563b7e1b28666939b179c60680d9126207bc04880ef1f1e3e940a989cd1d53129c76f4b719f1e179c60680d903de02440778fab16e20b344168a3b146e3ab40a984a114712dc62f38c0d01b202447c781ef01de273c7d289cb02a612844e6443d85be3bda0a9c6bb0d663aa40998f4f087a029402281529263179c60681f30bce30347d580d91f1e1acc4988b71107a254452f8ead1f6212a452c4b719262179c6068fab01b23e3c3598f2116e20b344168a3b1d5a12a47d88a3896e303643598fa516e23ec67d1843707e63eb67d6849a9263179c498895114a612bc52f493192623c841668a3b095e28da7d7c6a50d6618b41ad86669f5b06f407b4931939e272c2578930906b0f2c1e38839092e12a441a4fab840608047334fa9896212b44a74fa7886e3aa23e5c7cb0f9215427d2c815102e3ab27d1c437092d3bae7c785d093e710dc72748cf93e60b1452088ce93e7290451449dd93ba0aac15689f29b930acc5104ced99da273a475c8ef0572289a358c6b111d529ee6e48eea948307c42944a29919e0abc53a49fd812203ca4f3c0ab04d927564ea89e7055a0aac4fe49e794f60afc4f349d5945227541598a409b930a246e44fa18cd205e4342870f8e1e065a4eeca71057e27726e4cdc904e6369a7cfc00f002e3b9e0f580c893c327841558ee693c329d415f89e094db29b415f89d8926724cc15f82ab12a924ce49982ad126d3b9e15689f693cb279415f82ab14f127964f282ad13f533de4e98a3f0566289a676ca23056628ea4d3c397134d330649882b3128928762598a3a92933bc477348f189662522471c2731981238667b8cec919f242415688f4917b22f415688c0919b251415c89468d6328ec15c8a22856b0ad435888cd057e0aac47848cd91c60acc47046b1856a233446782ad11a10ad635882c105960ad450e46b18d620b1415789d69f3b056419d4f8f8b263e3a7cdc9c71e0128562548a1499e73e6c66f827319e53e6e14382771ac93e6646282c512d92a661a7834115313a9608c8ea49f2f12cc76e4c01828a300274fc1df071a3a7a3c5c6cf0f161e0271bcacd12da12cc5644a2582323a9447689d19c6e28f215bc9d113c60adc51e82b31449255e4ab82b1058e25524abc96d055a255a58ac4a916293e5601d83d494ab12bc2598a54822b04540eb4f9394760aec5114f9185a2239275ac03b1d693e3e2cb8e5a8eaf15dc3ab4f8d837a39027c5c1e9018d295e52b8a5a9eab07741cb87a28e8f1df43a349d193c60adc4e84eb59eaa305a37bc033083a1bdc1054e5b9cb639967328eb49cb7396c5244f8994a612b453241f383e63d4274ac9cf126212cc4e94c0d8f5e3a544e88c0d11d9) (q (ReplayFast.packedGroup 6 0x8e447c46e580261b92492c5fb0c49241e15689da92030c240b648fd86d20bac7ce48f980aa23e22dbc29f0b6d23ee35286b3107923e60168e6d041923d63c6802f1ef90456102811491e700e423587c291e329dc1448d1d050e29da471c6a50d6624c405d48c789b62b7a3c1c1ff0422009239ac8f114951aee4b787350f05062635d818890e3355c22a8d528fe3157c75a47838f0625aa35dc6bb069e1fc23f0c86f09661fba3c1c4ad12cd1c3e0af8d448def2c5c254898c8d93238c30b46878f06263c3f0898884fb09f437b4505878e0f141fb44398e1e1a1a0c4c1891005087e21c850483eb016c10f4115822a00920d3c1a703e909463648251069e0d2447d46c9921a231c1a088fc8d771fc41a187ec831321c41a08854822b1aec35c81110229021e0c4808687731b241dc46318c8218c421f48e3821e050a46dc6410d35233e59288db119e265a46dc4b309562c82467c4a71321106606d841880db035c03648cd92b60d0c4b6434595320d12462c5f115ad1fae0de8efc8ce3125c79e4525837a23320a9caaf155a108455241458aae3a2a051c0a50146075a05dc0bb028a02e43f585e70f5d02ee05d80910172149416382bf017607bc0a28f8f0d4a1fac2f380d91f56286c21b80ef1d5a3a740a98671142d1fae05c8525055a051453645e391c632e2292c1451f1e178c2924671894e284a2dbc5b704d9178e0a280b90bce27bc1558a6c864b0aac5394145817602e419281450bc61fac16282c7125602541b089a90ce2247c25189248fd702ec2f1814501720d843f582c91f0602544d486711f0a128c48347eb81760d842f18325159a02544d48671157e128c56345e381720c9405d81450bc60b14163892b03c202544d484ad123d178e05d80b9028a178c1648f83121202544d484ad1f09178e05d8325159a2b2404a85e28fa305243f580248bc712b44d48abe864b02ec05c8325028a179c28c88ce8bc304e409a80c8828b051405d4325817202ec2f38145064a17842f1883f118a0b143e848c5895a29c23e8c4ad11e5178e47a82c5145117862f380b9055a28a405c82af055a178c7c785e10f9e1f442a886b3095a24147d388bb894e241a315c19d0191051604783611dc6073473740bb8172051405d8957028a02ec2ce862a8fc3129c4c3462b926602e205dc7e10c5602ec45d48bd83763c5a45dc0b9055a2aba420c3cb078a11fa414c4b313c11fa66098d8904ea35ba3f0c0b90c560aac156859d13dd1d260e383828e6b12cc420462b8176051453f8145017218ac2ce89e48e1b06f445d462b8c5605142598f1514f918be2738f470c5e1cf4147870d1d3d191645e82af058a2552317c3991e8e38ec7a9462b828a02e424dc7e902310c9619288f9058a29e2192c2af055a24320f9cd2104f234c205dc145017238d4192814503e602ea192c14501720ac41638199896629d20a2c0b90bce06640a2882912da265c16282bf118a20d44a04145828a07cc41481990bce2bda0a2c5e7105202e446d81450332078405c85e70fc2126c7c7862f0172179c19282c50962247a192c5e709622afa0f0cac9058a249a0a2c14503e6179c41480b903c20b1448b41e18bce20a45574145905206642f380b91f1e2cac45688ab165a2b243608ead072a0d3c0f083b90e921cd454084ab164227cc54b8645028a18ac192462f86ce18ba436cf8f06cd21062588abc905302e40cc82c3058e20a4556883513dd20a605c82c9104b0b1c480481b85120a1c66c41998bce02e4359881b104a03644368199133625b415f89410126210407b419990da209406c881b0bce17a42f680b90d5a1acc2598acd1436024c4148a9901ee03cc0dd81eb0166270c1c984af0f022c743a5870d03322ca421c840709a5252e4a5828d04ea36ea4a5cdb904f237aa476c2791acd23ae79c8f3690db02e4163886d15610e7e14482731a750b8e1cf82e290db209405c84b3058e036440d86b3095a129c4b38fb112d10b8e1718e6a9093129c4fa4841837a14642538a8112962642412c5e70172209446d88250bce02e47bd85190bce0b1471b482581723e0c05c82c9058e12cc46047f18fe20d24424481b903621047c7881b1f563ab42f38825017121067c78fab1d5a179c05c884109662002420c2c709661fc2412c871058e22ca40dc5e701723e3c3f08ead0172179c24d47e18fc21f7c162886a8fc30b1c16487ce8937126c43682c50fc1126e16382c90fa110de21b886d057e209221bc2c3058e206a0f1c2030402081479340b9817216640f140b983c6167c05c82b683c7126c0f18437107f02544d4449b83c610dc05c82b503de27f40488ee3039a035449489c502d9078e0f184370d4a3a720f1c0b903c6126c2ce8cf68937078c05c849b095a167467647eb825e05aa21ec3590879126e05c859d0935078e0f18a3a8d630e9434e4437886e1ac478a86b101721fa62ce82b48d63078c05c86a513a239cc476449b945e272a21bc1e301723e3c35986b1086e25443f487eb12a6253c4a3895919820aec4a681bd144110de35881e301723e3c3598a3d14ca20fc4208cf712b20aec52b88eb086e06f424d4a3d8966291a51cce87019601040794155866e0cd40aa822c945f372451b4a2194422532475ca57086e23aa510c093119923ae049849b119b073407b48bb839a) (ReplayFast.packedGroup 6 0x36415340db81b61792527c5b517f905360a68f3a94970e141428c5c947b195c7ce427180aa09c2239c4731dad09c611f827094530a6412f4a1b89163762389c44b1bb9041e0838712942717ec4e8413b839a06fc046813b02d9266e28a8f0a841f15741074971868a266a087c03f021d23164bb8a8912e11fd6021823d167d1fce32982df06751c8633b8ea68ab307140d942818ab20a0237ec7f50fe6009237ac10514351bc651a8f5714910a060198295050114f62a1853d0b411b362a385410b410aa610182a888e7393c71e436f876a1b6c2f386bc86ab193c19b427d85ba0cca105c09502e1081e31c8a2880df01bc5ec8207041631a4643835504fa2ec4075836e84fb082c634827d0ab6326c0378b3a86df00bc3a6815f1d2109f61058c6906aa09f464c8c8700de2f643c687590de60dbc5c780e714261ed4119815f1762012c746436f86aa082c6348c8700de2f642b682330dea1b3213ec20b18d201bc5ec8c870aae09f45c780471d1a1fe41198b630dea0d54366427d816616fc64386b903aa1a9c0e1827c8417321c35c81d50d4e070c1058b1f10ce2e3c64c827d81ea17dc07485f1122d082e63f820b19320fbc63a8c870d721a9c28b85f71189082e643806f17b207540e881c30d6a082c2b683f51e3203dc12582530b3e20fc5b180eb18960ce4128420b87de31d4643840f03aa070c28b8b8f01ea0fd437e8b62840f1fe45b1409f8c46027c2e2406f86de31a41f78c7514b209f458f8c7f190e081c28b8ad7190e01bc2f88c9880df01bc1b78c6904fa321c58f8c7f03a2070c28b8f1907de31d4207820b0916323c23a8bb102da057c4b8420b8a2a145c568420786de31a40ea85150386081c2ae8c9b07ea11cc1f7859d16c6321c07b8c8f18ea090c075848b11ad081e1038a4b190e28f45b1802d06aa082c39086f101d601d251ec36f1479292e1b78a5b18d10dbe2af803b040e0dba13ecb8f0066081c643827d18d2157c37a83d50eb21bec07480b7083a027460f8a9b18fd09f613e8a58947b0fd463446f5888a117c5a38c9a84fb2e3c01982070486039413e8c7f013a02dc1aa86f484fb144c28b8a9b183e09f42ac882b19311bd637a86ed00e90d5628a851700aa015c5a4420794a20d541038569050a2ccc62d4207840e0d561398c1e840f081c1438b8e840f326c1038a3d149e292c053835514ae30cc52e817505b20dac52a4a5d806e157438c820d14b7090c52cc3f516c5295e0538a5686ab029c5278c6906aa30cc52bc37714ab2d545284355840e326c51e8a4b14a211ac01b855d16aa0dac1aa82d8840f293c5d88287040d294e2ae8bbd1249081e5c780a7008a081a528c2891931293e1428c5a947b03fc07e8a3c949717f42fd8a3d986629ac6474a3b807600e46914a37861e0c0c0b74a2f829e07a40b64a2b8dae1b4c321467b961e16642cf8b0d0cf62822514c6d11dbd19ee1668ab485030a0472c418b831619ea2f2c5e50e51288636985f6821f043c01245218db6148250dc60305ad28562d283fe942700a403a478b8db22a32365c6cb0a11079e0f3878a938b0ecc32786bc905b1b6c75789c51cd238fc10a8999105a1c7a502c1f10a4527ce718823093b70dec792464b8bce391c32582a293a315747b247259ee2391a308c01701ba08bc723460d8c22183435e464b81ba09ba303c76b0ea5181630386050d7919262fe810517ce1c94219413f826204fc76a435f8c9619242a8407b829a07c43278ed106be05bc17e8f4880f3193424e400180f6000403c49c581b22fe24e1c6d90a4116ce2d9840a8b0b161435e49978db2149a4c8c613004a3b5403082a685530804154492b890e2ddc2404905829a05aa21fc609087d239e473899105a20b1452948e791ce241248fc92b058a2992473c91f058e239a4c8ca371f0a2afa2e6ca3f1f062b3229dc53b0b9925ee2c585930cdd04ae35686a10bed04960f886d91c81001609580050249254e07f80fd1bb5066e015819a92730d2460048fb8ca23e8a478c32115d5238e36c8e72887b194c21e42e38cee0b8a2c4c5891efd130628584c0891f142c247482d807a3b1c06446f794b6295c7b7435192720d4437b8ab086a30d341a889628807100c47d46f7869625ea352c0411d6d15e637b8b1a8807254c47184030bda0ada201c6ad0d4a21b447185791cfe1a641d08403105a265c05c82b7132223c24cbc6a511c639cc05c815382a60afc4b3499181b23e6a0b2c16503ad263e50c8a11095624fa4c6c15312ce0b3443f498b89562c3a3d9c7b31a6a11842248d5892d725ac58c440391c61ab420186a50d7208a41ad80ba8c4f3d8c3134989971a1d3a026c55f007601324b3c967140925be2548ac692d725ac4c584a1132125ae2578b14927b25ac4a184a7127925ae2598a14928325042548a12905b1ab435282ff1059259e501842113fd16b63f5816c814302842d6495b889a117471349599dfe154a201c0f30806254e2cc80ba8807100c47dc8fb0175100e20186390175100e43688e30d5a1a942018699074202ec15b835b0bd603644a98f9a927324e4503834f13dd0d1e1a683471455255607f845713d50c6618d83290631254e588822e92a30064117494d805e1f0a498c5fb0f85249e4938cab195a11546584927924e11ac22b8cd0924f333c22c8ccc91f3))) (q (ReplayFast.packedGroup 6 0xf2c0c8419789d613cc1e283cb090a0474432887b02f2220c33484d503ba1b1c21c828f1061041e4a9810710ed06466a4848b1a95041e1e5810680671ccc05a83cb006621e40c8895310ee041e083844908be37546a582fd1c2506460c683c90796065c4328389032221620cbc18d07920f2c2508865071221740c8c18b09f9041e1e283cb089a11846fc40338e6613541e483cb097a00cc44d889903be062c277885b114619ac1b986c50722143c39d811d0f6236d430c8684806712f422280b510fa00cc49c83c5079606442458ceb020e34620c8c3c5078e345c672810787e20e4c4324033888a0f141e383c90796065c0198107086a38742458e16820f0f1c1e483cb1b36122c6d14033832611141e283c7020e122c019847b1a5610d46a74033891611141e283c70322364c70d82910066284a0c8c09d078e00d41e8874f0eb60ffc29685350f86368414880d2820f11141e283c70796123423d81071b3a10d470c4107813a064c0c881df0a1a0f2c2488493020e1b141cc820f006a0fc41e88dab0e9e1f0c3ad8aec841f02741e283cb1b2a319471080330cfe083c4e887190a6a1d6c20883c0820f0f141e581071b2a3884019855d0c4e083a083c09d0a1a0eec1e5803507a21d3c3aa875b0f260ffc1fd852d0a6a14dc1ef84130c3e1b746498106891b064c1e283cb1aa234b421ac29107e1065e0ef844509aa0f1c1e58855013a254c01a83d10e9e1d543ad876d0f260ffc50a83fb0a5a14d42d485ab032e380420787870c3e384c44086371105065e0ef850d088a1354245848d086a314c07f8103032e3524384847b0e2e3814362861e92a70f141e383cb1bf2122c6fb4939878e0f2c685848b1a2124c61e283c707ee167c75f44bd897a063439985010fda21f242ac3c707920f2c6ff848b1c0d1fb61e283cb0fda1d94440863716311fb625488788e67193444080b5078e0f2c5448499037a07143f68855096612b43fb87331e621f9a399c18d0e65215605a87ed078e0f2c5448499037a07143fe84b111223cc4399484f95121d94427885389ea201a427c4b110ed1fb624b86a3078e0f2c7c684988f9b0f1c1e58499037a125c3518a890c9a1b9c3f688550966213c2948e7310a61f343ebc2d110c91cce3eb83c707961b9c2a685410a96151c259880f109e076449c83490e661d1443283b9072620da3ebca890ecb008c00d801f002a1bf2389c64d0962220235bc3c7079637842458dde816b1d944a986b70e2621e44a986b7035e02d409e830105ea19341e383cb0dce1f5c0c48cf91ae60a1c1f847d78c9a0f1c1e586e7078a06246e7471385ea0c0450d83c70e26122c6bc8dd11bbe00ec32f89308e270f2c38940b5804600541e383cb0286202417a830114762a244468a1b14aa02443eb8b1b091635ec05a8d00963735e467f80b5816a0fc252aca5514370f141e383cb1436376a52ac3c707962c6c2458d7914aa330a58dcd7b198a29561228a5094770f1c1e58dd11ba6122c544888c92a71d946da86b710ed1d9635b830f06060bdc1e283cb0eca2c6c2458a3b1aee33f469f8dcf0066254c19381610dfe1db4219852f0482393251dc76514762c7469e8a551a452c7607f8b1d1ae62b3c1934b1d8abe0fc44f58161050e33e258dc3c5078e37646bc8d411ba228ec2af8bc51d420c9a3b2c3c50796376c389cd7b14aa374a35bc3cb0d6e11242308713061e0bdc6a147138d6e117c22483c507961ecc17a8de08d6f0f141e586b70f660bd41e283cb0e26376a35bc3c507960c3c17b8d3f089a376a1cdc03b0abe1adc1cd471d881e160c3b2871c963304f42424b1587960f145864b0f87920f2c4478673099e060c266889703761a842938a96961b04f42404aeb8316140a56bc3b710c922a600d8547049608ba422c5dd0bb620f64228a8d10e920b635586a10ccd1e46368883c83eb15dc0fa4419878e0f2420c44958f22123424a8e490989204e2f3882c901b2034454881295a3129c4134ac9865a08ba563c4a70fc52afe1e283cb157b050424048a9915222c2558c3c5079618f423f48a989b622a2339c3c9079619ca54cc8a510ba0e447d0480d901a138427388a4901b203c26c880c952f2a5c27484e711212a5e40484e3101d13b62768182908318dc4204a8d8bda0f1c1e480e1083d1936326849695130f1c1e58a81829e12620c1c183099d29fe25984a914fe2254326888c94ff12a424b888c94ef07a409a81b694e729cc46c4a678ad2297a2d7c5af0b621af215bca67056d29ce16289f694e32794259893294db3c5474a4a67981a02ec2f24a65853a3c3c5aa49c993920b144f74a5f9d5a15442da82a4921b0b0416289fa91df243446e82bf11dd24ee256893a943b0b6c1d34a1982fe07ac0eb80f5017a052a50bc8cf058624f2506c5af0b6a3b8249fc93f143212c4506493b927612cc507498f857e0b1c50b47358e6a291a4b7c96d12de2b2236cc6d91dd918d62308a508c5318a431a8550923f06fc0b745cd8b9a247c7c18eba928f251c50e8a3e927b24f44c7441d84ee00d420e4a598b6a296220ec0e9083919762ad865c917722ec4844a5d90d60b3c3e74a5b81d2234a1b8c5fd05b10db64e48a3505962392130c36d06e2098252ccb5504d602ac1534959809a305c161895894af26644c84a55848229462af85c68bcb) (q (ReplayFast.packedGroup 6 0x54222847f09022ac4450864106220c2418782fd069e228c1cb8de31bca37346f48d7d0736379a00ac07b003e202c2a585470a8215342e1801b00460f1400a83cb111a050c08f8e2d1aa6111c6a8401f8036007c55889c30871007e0c88865018612ac019801f11660b443f140c390ca00cc00f880105a21f1203dc01b052201ec55880c280f7006c148854d0a82152c2a385c309662ac4450401b803601ec0cb81db115a04943eb87dc83b7065c03d84a510f2128425381db1126083c45941db80f6076c2cf8865086e0b3440b41db894a21e40cb807b0d9a20fc18d419780361294262887880f7006c252887900f6166406181918ffa12ac45740c3894e12a4401407b824a219428280950b32006c252887900f60b2c56387dc80f7006c252887915a22082019ca4109f1007e1e283c707ee024c366401b80361b6403d401b832222042528879006612ac011801b003e005406181250df90646252887909ea0f04440407b8066007c00a88e3018500ce03d81910066129c43c403390ca01ec0cb8191114212a440181db027a00cc6da830702e202443f1883f0596209a0cbc197006506461e583c709320714326807b075a12cc0c881bd03b63cc42698810875b0f1c1e58499151206440de81c503b63cc426987e683b701ec0ed831b06262a241b98391895e10421b9ca7f0fed0c6e25084a711290c4e44684ad11410a4628c854d0a82152c2a38439111a12bc2e141db90ca01ec2cf85990926193440f82cd113d064601983c507960c341858db50f6621da03dc07b032221f20cbc59f1da506460c884f510f2134c40341918066143c0c883c507960c3458c41918a1e056c27584f3088a13541b9819112a624e4441887b006a05e443286c7027a2b3c18d4191832e0dca03dc1db10ee0a44019831306e60a44251888100660c4c148850f0722117c224807b0892117c23083cb03220c440cb8e128323065c0c8407b80660f141e583650c7201ec6fa87b311520be44258db7063e37821c8c29100660c4c432818d078a0f2c4a9810707120e4431c87b307f60c1456b8dec87230f241e583fe86270f141e5830b061a1eca148c29115120c4a148c291078e0f2c1d6839111190eb6440854d0a82152c2a383c7079612c42e18391892e12643518f8c83b722440ed889b0c9a2a2445784b10ff9076e44884a3115e16642cf88ad10420b3443240cd8bb617744438a8d108d00ce06684ef0a1a122401982d30046006c00f801510fa128425384a910ee220437e8ed11096191c3f681db0b3221fa0edc87d11061b1442281db082614020edc4d5078a0f241e5818b09e2215c40387a30c322c62066c52d0a6e13bc2878a41110600cc16981250fa621fc42286c3075a21ec33480cd0a1a13541c8887709ea201c0ed8179091e12521c8c53709de143c520888300660b4c09287d310fe211436183ad10f619a428684d5088a128c281888107223b441dd884b070a191c3ce8eaa875b033428683c90796062c27584ed10ae21dc40383ad02ee19ac25181db11023b4478d884a819b033c066883c8a6f13bc28781f11e25143e2878291110114b61d588648a1f008c00d801f002a12ac37e44f9878a0f1c78a83f70b3a3afa277c879094b193454484d3094a213c44044a58046006c00f8015094a1bf2269c3c7092e0f241e58499038a1aac269818d09de140454480230036007c00a86fd0f9a07641e384970d660f241e58499039a107c0e286ab09a60ebc0de86a30c9a220443d88751106142c0bc86c10cd214a4739887f0fa621140678db289df2a24011801b003e005427784f30dfa1c4c43b44ef9512008c00d801f002a1bf432684a4897b29fc44844a590fa12cc4404411895a200a189ca41113e04943eb87d8816b0e144328397114618e41b2831280671ccc43c8033016a0dcc2528411100e13e44414411806602d41b984a5098a1044407820f094e2042208c0b500660dcc25284c5097a19f42228137082236d431e8880898b008c00d801f002a21f425486fc897b129440384d503d213c409b887d10f636d40d986c50cd218640c0868510ae39ec3d844a590fa124e2508876891b128c45744398872224425487f68873128425287fc886b22c425088968827050431e8db4882312ac25387fd112222c409b81e90366060442e838b10c90dce42983730783128c43b437390a60dcc3b28881100e0eee0f88365026a15647624391878a0f2c09a8d3486e7129425588090db22252148c8e31261083e1e283cb0c7a2c62019c0330522128c107887700660a4425180b51272254c01a83d10eb21c1c1b984ab09aa008c00d801f002a13cc27586fd110621ec3608179027a0c6a107c37300660a44251820f10ed0dce0198291094e21f218dc6691b6a064430c86850f6e049c3a180ff09890a463998878824b024428240338e6600cc43c4107872e2192019c033031a02d4083829110ca0e5c1c983bb10ca0e5c0c68023002a04940a1831b06e60e4431c8896824b07c409283c087ff2bac43043fb878a0f1c224844b0916386a1e0c865072e3c4c45b43bb804600541dd814306120bbc1b286b71436117c44a43bb91020d944198391878a0f2c25287b30c7220121b9c803094a2252148c1070066083e279819790ca0e5c4414107806602d449c8107110218f40cb4191878e) (ReplayFast.packedGroup 6 0xaf42cc83ff87f62614253898087f712a439f42bd960e260c2cc898a855f00e41e842618bfa155434185a70c4a1e7c395817504c1048e07f8457086501662af803b08aa016208fc11f020e048c15e82af0b3a20ea091c1230f910fa634384090af109b62ca858f054102c605885bb04d90f6e0f48ec103650f2e1c181d7053a3b920e2c1e9038a06cc05e80bf02910f260bc8e290e8e3d521e3c66907d20f942b9840f0d3e1df426340a5814a18aa0c5c407031507d67b481f4839300ac0e443c58b02161200ac01514bd0f0600a8a188777005453343ad802a18a21d5c0151e3d043e00a810e873700544c8417f802a05fa1afc01506bd04fe00a813e872f00544bd4115802a04521c8c0150f05021e00a8086871300543e84387802a2fd203ec01500f90df600a8e5c825b00540964109802a04221b9c0151d590dbe00a867882af00540ab431b802a3b62189c0150f750b4600a87a8859b005474b42a9802a19ba0a5c0150295052600a8148804b005401242a1802a1542107c20f1c710a4600a83b5133223a4794427d802a022452b80f4841f0a1c1448d1e83ff0ef42c180351d25079e2ab87b483c7155c38e41cf839e1fd20efc51106dd05460a8827c83b7029c4ed4197802a0a640838ed4801b142c00641918ca23ec20c4c6c50c5d051e1a08f328287041c41782ad10c5049660481068247041c15682af0f9d047e3e381079086041c0918fab024a047c21181890fbd048e42181230402080c7d587bf0fbe1f3c16387c88247048c0a18819020e048c0a3820103fe096404a87ef0966167c437414786c20d8c3f04123820e050c421819105a20dac08f81891046048c06781e503fe0804101861305421acc2ec86ad038e07340f18851028e0cf41a08259012a1ffa0a3c6cf07561e040f3874b09aa1d9c20b841507b60fe424e84d1113a229c32381470981064642182d1040a080410186130f7e0a84356874910bd047e08f820104061efc4444107820e210c0c488ab1f561f6c16888688313080410187be8287210c10082030f7e050a0c1c3a514ed050e4218fab02861f7c165886a8287210c7d582cd14b904960838843023e050c09287da8287041c421811f084e1094442412588421f52091c83b10d60e1c42f411f81c217b415441079086184c1008203054206fc7a840d391da363a066cce104ee359a061c273050e33d205ac8dd11ae129c46c40858abe23e203dc57f049e3af2019c37f06fa16e45ce40238072048c1ea401f8c7213ea00dc6db0bed00561e283c707920f2c00d80150dce125c24c864d15121a8c35581bd0a4e133400f802306e611fc24080330c820c3c1888309101a01ec0c48de91bde35fc2af8865072a034a03dc01f002a2a243268805096622da019c3cb00360f1400f80151512008c55e83728047007c00a8a890c9a0e4200fc3c70796005424c81bd0036125c3518527151219341e287fd115e12c425e847f003e1904458401f80360f2c1e2801515120f1c24c81bd092e1a8c29387fd0c9a22bc25884bd08fe120417e811d0c320f2435584cd038a19f43608abf101a203c18781d906fe2a6200ac01500f6083c00d801500f61e2c019801f1122008c4588a97018622b406680b50d8606ec04284cf1149030e2cc807a804700cc00d801500f61e2c448801f101e008c1e283cb0ce6229421884df1c3e117c31c8e26816b006c00a807b0f1600cc0668891003e203c01183c907962a5c08386c306ca021445284cf099a07144168a3712a6112470740858066006c00a807b0f1614b400f880f00460f1c1e584310bfe1244712407b802a006c502801500f600cc011848d112101ee00d8b148067008c00a801b078a0f2c25084a700662c3444a40338046128400f80150066083c40440338046128428c801b00660e14083886507120214368807b10b218e433a869a810b008c00a820f086900ce019801b07960f1405a847f0c32120408e80c309b605e45f7870b0f1202140ef811f0b3222d208fc6cb1d3610843f284191115030e26d81df0d8a3e8205ac4930045021601184a1002a006c1e383cb00f6167c40e83650f22193c432884d067e37cc2458df080f7006c42040338066008c250801500360f141e483cb08fe223c2668365105900ce01184a10a32005400d83c707920f2c107888f161e133c266859f037607140e386ad146e166420f898d1c15008e00a801b078a0f2c0118b0d1119008e00f880b002a006c2a6854107920f2c2228023113607c42938865132e1afc35086d503ba228426688a30c8622641cb84e90c36256c7d04023888a007c405801500360f141e5831309ca008c0198e1f08be389c188830f05fa02d47074033803e111440584e500460c4c00a801b078a11242258e2306220c3c17e80b51bf5008e00d83c50796030a00fc01500360f141e58183003e008c04280331132223444d84d700f6030e7168d53089a387a03dc135002900ce09a801b010a060c1e283cb0066128471688a50862354422e8e1e8067007c43b4023802a007c00d8879063604d40118a051121008e18d801b0a9a15041e283cb09461ecc4578ec30c85007e00d83c5079604dc2404015803615342a0854b0a8e01ec00f85c3113600540428abf114212c44464015803601ec00f88650a96151c2a0854d0b860f141e483cb1016))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec0b784990a2a145c0b184a117363b5c5d485df09160d3431e8992869b14541a689688943111407f89eb0aae070c0e8801d00de11ec0b786b50c7a190417d83370f5a092c2ce85d31815126600e806f08ee11ec2228ba5064e1bfc380876d0dda09c42618bdf05f630a224bc6ef1c960c9a24ac6f303911236129848c89271c841504491803a2a74037448f91862492246c04f060a123417681d10a2a070c35a851702da0da419d8ed707ed12360ea81c306b63a2407784838d7207546cb82a7056912065ab87c316d111fe5358c1088d30ef41df8c5e87cb14542898b4b10e62d7a14ac01d151601ba0f2cc29019e2fca081c2950fe1040603080ce80ef00b402a823900ed033e126874080bf2cc42fd801d0a0e1a4c21c8057097210cc1f284b700e6196c0808103019e108c0f2805f0a1111765358c3688a7007423e806e888f0074090806e887f09941c0443997aa122c3494419987a074435a8337185201ec46486f4882f105c01c802f1679105e5d2802b16ad01c65ea8071172d0e9628a851707490fb60b0803915d10ee60b089ea874b15f41f643a390e631ca1c2c99900490dd601c86e28687122c73842f797722f745e68bc916de2f54611848b1311096e6308a9b1831060e2fd85fd03062f520eec5a50b4e2f3c54d8bba836b14542898c2d10e631f20cac5150a2630d44398c90830729ac5df417b81fa30da0bcc15f02c22d3a09bcc2d185e103c61540f9992e151463c40218cce0fa200ec4d503a214440e181cb0d6a144c00e80f9148e2bbc0bd8a6b030606541c280210f1e26c40bc8aa113762ab409b833d036a0cdc57c8a931eb60d044bb41378a2204dc57c859b05ed04de0ee85110a262bbc33683b90e8a1cec77a837514fa096c1628eaf1229008607c85110306291c00e802102822ab409b8977082e0d8417bc2bf140506d60e885110d6a0cf41a18337152506560c184d50386072c0ca8a330041065635786a711b5060e26a81cb0832060c22e417b89aa1abc35381cb02f6065434d86410832060e0c18446832b05ec07c8511003a0e9420c8195027a04dc4bb419582f613541d284190c82120a0bdc0f90a22144c57784d503a2070c0e586b50a2e008422e8141036e06d45568e8509060bdc31e830315f20cdc54983431712311a0bcc17902f626ec1d18aa0826f056c28a85110b32045a07cc0f9026e00740ca84470a26166421c4195826e145428884c8826f13540e5851301f204dc0ca420983a2070c331816e826f03e426a81cb1dd204dc28981d10a2a24a4048820907ea24aa21ccf4115fd105e0e881c302dd06560c1843e81f303e400e89b70b3210e207cc01d0a26136c57384a70b322bca00ec01d032a063420c813d0a2203e40ca818d0a26105c26d848c832b00740ca8453028211762888513087e2bbc57d84dd15c1114e0ca801d026a0654223c4d50d5e1a9c2888515074a1a6c31c8116887f10fc27184d715e910fe57284d915bd065600e8419032a04f449741958a2226ec25489b6803b13540e181cb003a06d40ca89a5137a0b1c4d54439894e26fa0cac513032a136c5788a45058e2aaa0cac51101f3291c21f8af680431444289802115f62bbc27089ba804300844e084d91371007626a86af0d4e14440ca801d176603e434b869d061a2e5c21c8289148d10e60ca80f9088e0074289845d08722eb2223c6af0d4e135435840f9832a00745d985110a26145c57e80f908a617045a88ada803b065428984d50a22111c23f8afd003a291c21fc2c71559007626a8195088e11fc4d784d50d4e1ad400e84a7095210fc26c8aff1dbe25f221fc6a70d6a144c5798edf12e9008626d84e715e9007628a8513087e2f5c31e801d00421b94234820888ff1abc35385150a2618c434b44698a2214540e58157022d111e0ca85130a2e3a1426a86af0d4e111c2348c8108fe144c28b8e850a2203e457e84530b822b6c2108c7a88d3065422384690a22144c28b84bf15e22bbc5698a450842120457a85c11911123625489748903135435786a708fd11a626a86af0d4e3244234847f8c821a5a234c5110a26145c07c8afd08a6170456d84211909114e52284d91499111e0ca84d50386072c2898419036e111c23f8c9108a6324426a86af0d4e1a5c64b868108d22b92229c51308fe0c345ea845308ce15bc63344538512290a223c5130a2e3a1463e845314862b8c1638aa6832b135435786a70ba6065434d83a5088d11fe25f845315bd111e1d4819509aa145428986e50886120c20c4439884226f426d8af08833144c20c843909ca231a21cc9b909ae26d21d4c5490a7e17420cac5d30a26135428a81c3039615a434885d1036e150c2a485b50dca2c44221872d09aa070c0e581b70a26145c7428439088e2ea462a8c73032a0ea2223c4d50386072c0db845d081e111a22ec5110a26145c5698ad509b626ca223cbad09aa070c0e581b708ba111c20b445d8a22144c57789bb097e065462c44478916321221cc1cb09aa070c0db8bab18ae306c0ca8275134910de2b081b8886b074428881c30a2e04740af816d118910c62b585d0884f17ec2fe842598ce29ac61444198a2226ec2888b4315c1105e57389b682cb004400b80ad012e05a40b24415807a0172209c9491f3e08b2208c63b0c5a0a82203c93f1276283c2578942857b) (ReplayFast.packedGroup 6 0x2f22010c09d0136096a009c02b002604a45ab40138056004c19e81d1038605cc00e806f0d4e144428a86b5079a00845b486670cbe0fa402f847105010086010803b0056004c03b8237168a00740378b8116be11247a1874f0eb21db43838bdf064e2d2c17e8b3c80ef00ac010801d00de03e459c812916ae18d4528810300ee2cf2094c01d00de11f40158013067a07440e181730d4e144428a86b516d2199c11583e881f300ac00e806f01f22d5c19088f104562da207cc04d004101de0a08ac316c9017e0158b6916be12942fd82e880571ad4009833d0d4e00ac33381d1038605cc07c402b803a01bc5c0801300420914016807700be111423b8a510055017e009833d03a2070c0b9801d00de144428a86b50a26017a015cc670056125c5d2407780260cf40e881c302e6007403785110a2a1ad42898076805709c42ef84c28043004c19e834d003a01bc0e885110a2a070c35a851302e600845cb802b00ef11ec02fc3e90f2213ea015c34d00422e5c5a08013067a07440e18173003a01bc35385110a2a1ad43338be107d210240c1865f08f225345e44021869a2d0400e806f023a00840158b8114d601dc5f0402b869a2d040098163004224b45e4802b023a2f5403880ff12aa128437f852f08722f8a010c34d168200ac0098163067a07440e18173003a01bc28a802117aa113419386ff0e021b7c3b686ed0eea09c402f843917c211dc4c340738d1e2f2a02cc65d177d00de4ac82c10855004e0398013006e2da4094866303a2144428a81c312020fa201bc129069a2d040e885110a2a070c02c8b3d02da118c01b83e90d0e16644b5820d0bfa17ec1f2420d869a2d042ae89d10c461e9c39182c3041901661a68b410aba1864094801d00de11c45af85fb0896016431187a70e460ba41a68b41003a01bc4788aa3167239645b242e9869a2d045ab803b0901016600e806f08e22d7c2fd8619069a2d0435786a70a2214542898687060204d427f867d0d3201645518b5682530d345a0801d00de1114094855d04562d5c01d8f4307e21d3c3aa81750f260a042388b5f0bf6249418082ef16a62d2c1c78b6c85030d345a084450c3208ac5ab803b1e861d543c9874f02ea1d645978b3d090a10bc1f285fd0cba1204136c00d05a908ae1a68b410aba111400e806f08f211b459e8b5f006e17ec07f822b0866122c1f78b588457111400e806f0a22144c3b9876d0e0e1e7c7298601124904a6222801d00de2da423d8477167a2d5c20b834d168200740378b6917022d7c07f8f4307e21d3c3ac81750e0e04a400e806f17022d7c18182f116a62d2c078c38d0c060b62009c073002603c400e806f03a2144428a81c30a260fa424c816c81e301cc00980f101f3144428a811681e307440e1827a81cf122c3244077977e2e5c5e4815f0cb9004e1a686af03960d6c1b18077002614bc2fc81830bfa17ec2c780e701e2057c24680f91862300c10282eb0e2a08ac1368019087e0ba207cc5150a2629ac221895117d103c628a85131729039e00e806f08e20bbc6184077869a007403780f101f2039c1848be10b2a3b6c03b40f98cc6166421a8c8a81e30d34078866317c103c6222801d00de03c4184814107b223c45518c8b19062e4c1408c9c81e311141b2801d00de039c0af844d125a23c45f8801d00de23c41ec81d50386145c33180f91906322c078840481cf198c5da40138cb20d3400e806f0a2a144c2cc84bd088e1114225846307b223c425880e716d62ebc5d68bab08820a040098ecd1765039e00e80e700dd12c600e806f17aa11c45cb4447869a12c45e88447086a2e5a258c659096112f630c834d028225345e484b1805a157431187a70e46090c106417998b229ac613407780ee31b20a0c01d00de24b40a08c6d176a11242388c96828324b400e806f08be112c5d2847118cd039e2388aa3190a324463e8281171501de1218a5080e7070c0e88141023a05ac5a7834d178605e401684b1187a01cc3778e4b0042311c07f844d024d008600e806f0d4e144428a86b5170211b40104073805a00740378077173e015c03980e30aca31140738b7d1c5e26b4236848b188d12c600e806f0abe25546238b8114d6313c32e8c24828305045d0448d805a08e45cc4141803a01bc2388c47069a2f0c0e886a70a2214540e186b502e605041f48667151e30e42468c3d0892007403783f10526257c626448d803a01bc5bd8aa30642310c6268b7d050231120a0c01d00de11c4623834d17861444289847b08f2313c61e85fb00b219f40a08500869b1ad424686a7069a199c28a85110962045a25cc1d10d6a0be45e944b1891a07440e18172894b2da45af845516ad126609a84fc869b0d3400e806f091a074428885150386144c0b9801f07d10d3600e806f17021234222847b08ee0d345a78b3d16ae2d7c07f83ec869b0074037847708f6105c2228b81091a0d346238c3d174205e407f8ae8869b0074037847708f6105c2228b81069a2ebc633815d093209c45d182470b45126600e806f1702144428986ef0de6392c3ac8005033606342ab85010d1e32421a6c01d00de11dc23d8417088a12641a684a1847e058c7a5434d891a0074037847b08ee105c24c84450a2a145c0b1834d09421bac3798b9b0dbe1d6476b83d5175214ac2458f6a869b070c0e8801d00de)) (q (ReplayFast.packedGroup 6 0x7e4001855b007211ac1ea87550f261d64383874f02ea014c28385fd0cba03f45f3840106460b6431281d9075e086c0c78f0503fe026439e40598006156c01c846b07aa1d3c3b685fb12aa017c091403180ee000c2ad803908d60f543aa87930eb21c1c3a781750c32004c1f9801f006200340f1805900f60c7461f81b51536020e23f8c1c80ef000c2ad803908d60f543a987970eb21bec029809b1cbe0a0c16780b680e3144c28b8c9d1056320a029c0530e9a000a029c7590e0e004c02980770cb201c412a8003007204741e681d10a2214540e1892d127a056c0b78127060e0bb40bd407780a6004c041807104aa281a038c7590e0e1d3c36f8077000600e408e801d00de2f845c08bd508ae01c40ad801307e62f342888515127a0d0c1278bb88107014c3ac870700ee000c01c801d00de020c5f08b810cc62f541938bc28107004c12a85990a2e007c288896680c71fe4009405380261fe4029405997f62a6c5f2405380ee018c00680030ab61d3c1de80130306020c5ee81dd00b2093c5dc81f900a501660018077030623cc32c855b0c321d543c987590e0e144428a803117aa24f4535815b00b1020e03b86df003e004c289851710562f3c2078b671772093c4ff406380c6004a006cb37000611ac2ad86190eaa1e4c3ac87070e9e05d401c803118e629ac61585fd0cba003416a88f280ef0134001407384aa15b2018c00308d600e408e83cd003a01bc2888513085e394c492848516b9007e018801f09163214018801f000600740378b8108e229ac6458c2f175a17f432e805f895623ca018c01307e631c2015c515027a2c5a010c061049e3bba00fc5110a2a007c08b80130a2a024404a891314020b2c554401f803e14540108add00060f3400e806f028211244968b81175e2a3c1848c5900be311a010c44500261a9c35a863d0cce0d6c03d800319162ffc2ad8e711cc20f3a00fc01d00de074428881c30d6a144c7ad820709f5000e00183f50025001607489108007004c018808300060e9462f400380e600c40ad8003003e050463684270d4e1ad401584bb0ef61dd438387a10c423b7c0ad8021003e050400e81d10a2214540e1851316462c9c09e848b174a05bc19e800507922b2a015c15b0042007c0a08c6d0026197c61e8167090a2e94631842f081e109463080fd1536219c58f8c1918d62e0c141870504c200ac5e44073802600c404a80910006144428b891914120b2c55a40318006144428a851700622c1c4c184ab0cf500c663180130062317c031c063074900c6001840f18c22a6c4338c1918d61454288801f18da109c0a081fb0aaa169c26483bf0c461e7c3d285390ef20f7425a4003803e050463684270026000c32c859f07e6317c63180310842103c6308a9b10ce2c7c60c8c6b17060a0c2aa85a7013d00c600986a7003e1ad41f98c5f0cce19640a08c6d084e07540e1835b00f62fcc3bf875f0f26188c2ae8555179231ac2b680f50905000e00f81410026145c1f9846918be318c28e80310122000c4d684a715b1000e00f8c6d084e2cd400e85150a0e144c2108423081e318454d8867163e30646358b8303f60a0c2aa85a70b8a1e543cd87990e561b7c29c86f90f261c6c2ba83e107ba000c3128177078e248a018cc630d721a9c28885150062108420788cf18c2219c2fb40318a2a145c1ff402b85fe3142010cc6300260fcc62f8469003e050463684270a221454010840f18c22a6c4338c1918d607ec2d38555006200ac1f4868706b6188c03d879f17e6014e2bb85388063007c0a08c6d00261a9c35a8c3d0cce197c490402b803e31b462f81410042103c630886718d6155458f8b831536306404d85a703f6004c288851502ce2e94048803100562474589402b98be11a400f8c6d084e122c1ee83df0e221092010c0130d4e144428a86b50a2e2c0458184a9094e25fc76f8920803f007403781d10a22070c289845300422e0c00f802b02de11ec5d3402b88a6004c00f8167174a24b41838bc902b600740378b8118ce03fc5db86ff0eda0fcc62f8bdf05e230a200fc45300422e0c58f8c61003a01bc5c08c670026144428a8517003e0fcc0158c5f18c6122c20783fb160d007e3318453187a007403785110a2a007c1f4847b174a0584015c45300422e0c58f8c61003a01bc5c08c670026145428b83f318be2d6c631401f803a01bc28885130c7a007a010c02b0c7a14542888117003a01bc5c0845318ce00ac23d8ba501fe00c42228021078607440e1815b02de049c18386ff17921db40fb86dd00a6111400e806f1702114c633801307e6317c5ef805b03c900ae00e806f1702114c633801303a2144428a86b500562e941f98c5f00e60fa417e816708320cdc397807b0ec20d0c5f9407388a600740378b8118ce004c1f98c5f09162a3c6288663187a017c00e806f0a22144c31c8a9e80bf00740378a8f0cc61abc28a81cb00be01cc4b482fd0c720dfc4ca838b12c101ce2888515095e2b141a5859f1421017e0e885150d6a2aec4c382fd06820cdc54a402b88a600740378b8118ce004c28a811d125a0fcc62f848b0056198c1048c3d02c2261a015c4530a2a0074037811d0166074428881c30396144c1f4802b146e01cc635402b88a624b400e806f1702319c07f811d03a2144428a81c307d2246c0b78705060e) (q (ReplayFast.packedGroup 6 0xfe001860e8077000c58240378006042201ac003022500c60018f088057000c3de401f800608a200ec0030cc1004e00182cc801b000c72a400b800639e2003c0030d7900160eb8003803a01bc0098003079a007c003800b016600d41f98031000a16fc0318b97179a11c40f1800d1d322f3c17b874f153600843958a2917750016018801307e6000c00e806f0d4e1ad40028471006e324463b8bdd0892122c12a8305062231343338c9d0972197c01540378062145c009800700160fcc001801f006a144c4158037001a2f342588bcf07a2122c04e840f0e9e1b7c3ad83e30a620ff201bc013000a00fc12a8eb6800b145c009800700160fcc00f80b303aa070c2898ba9176620ac07a8bab081e0012018c00b000600d42af83d30eb21c8c14385528017001c001800b0062268c5b54031800e007c0018013163e0fcc0188bab1752103c01d804d182e1d643a887230ed200dc2a9403b800e004c3fc8b968063007403785130a2211145d3400d800e000c22484b08017002c00983f3003a01bc58f8031001a11c4001803b007a1ae45288f430e9e05d40298c73046a2fdc100806100f6008418e86f500b230aa029c031000600ec7a1874f02ea1b7c00e806f163e0034238805318fa017c1a18bfa80bf00740378471163e31f4009803d0d720804030807b00420c7437a8c2d00b304341c240538062000c01d8f430e9e1d6c36f801d00de2c7c00681ad002600f400f840f16ce02840298d4717c9014e00f8003006200ec7a1840f0ea21da458f800d00261ae40ea8021054a004c00e806f035a00f400f80031c86038c4ac842a801b000c2af8007003e004c5d583f3001a2ea2018c0070006004c01885570ab6014c5cb80731765014e009801d00de06b402982550ada2d82029c01d00de2f745858be08063004c1f98b1f007a001c00f80030d7200c403d8021063a014c5e68bcf172e12c41e7840f0e9e05d43ad86f501422efc5dd810d014e0e6a029c013049e3a22018c01307e6014c01880631799014e0318bb880632c7c00987f9003e000c5e783cf1cc22d9a005c0070026007403781d10d6a2dac2388b8b00162dbc18283f316fa0c4417c8b8517260cdc5bc807b16e60c7c073400b803e000c00985130a2e157c0058b9110562e1c1f98b85001b171c1f88f95081e1d443b480368017000c01d855f003a01bc0038b6b08e22e2c288851307ae0fc43aa82930f262dfc54781af091e2e4a003c0030016115c0038a9b10ce2c7c00683f116ea09fc5c8400d801a000c00584570072001c1e8874f0e562c7c4338a9b085e004c1f983cd17760bdc5ee8b6f04be0a64010400d801a000c00584570072001c1e8874f0eda03fc1ba8b1f00260fcc17d803103262de45ef8b84806300341868307001603fc001845707da30e2006c0030072002c22b800707a21d643918b1f07f200340098071172639643fc8be0800f003400983f30062320c0038c788063000c005845700260fcc01c83d10e9e1d6436f876d0e0e00c4637832706862f7c6218bfb020230b2018c0030072002c07f845707a21d6438387230e9e05d41ba801307e60c9c0038c41060e2f342a9830305e231540788c2a800f000c005845700720f443a7876d0eb61b7c00f848b081e001c091400b80260fcc0018039003e0f3400e806f0062155c74c874f0dbe1d6c0298059170231cc63e840f16ce169400383fd1806017c005807b18620ca4623892d077101660298003007200c474c874f001a320c64b805908b9014e0018039003e00c474c87590df600341fc8b1f00a62fac20e8b9280a72c7c54d80030072007c0188e990eb21bec00e806f1702307420e8b8a8063003400e806f006201c40298b8110ce3242018c00d000600c464b8a6b186e01643a7874c80b303f400f800d00260fcc63c840f0dbe05d43ad8b67000e303c02c82d68063004c1f9801f003a01bc5c08c731922103c03b874f0dbe1d6c003803100be30c2003c5350a66001a03bc01d00de1a3c001803907a21114248405f81fa004c1f98c73003e1b7c0ba8b6705ae300c02cc31d00f5014e00e806f00e22e0463e400d80b20034001855b007211ac1ea87510ed21d64391874f0eb61b7c28b801307e6014c119801f0a2600c402f8195185620ac2b081b500ee04dc5b3808317d2080c2da857f054217e447986591d96018c2f78bbf08560b042a940318eb61b7c28b801307e6007c28a8513040a0b4c439819518e620ac2b081b500ee2d9c0418c030b6a01ec2bf82df05410036001855b007211ac1ea874f0eb6004c1f985150a2600c402c800d00be01dc58f88be80ef007c28a8513036a028409b840f0745017e001855b007211ac1ea87550f261d3c0ba87590bfa197407e8be711e60ebc136400d8062000c2ad803908d60f543aa87930eb21c1c3a78175003a00342fe865d01fa100416c862503b23c0a006c0590006156c01c846b07aa1d543c9874f0eb61b7c00983f3003e020c54d81b50b4a017c3128533001a103c003c3fd000e0f9a02fc0590062000c235801d00de1a0c0bc8295031a06c44b983748063000c2ad803908d60f543ac87230e6e01dc018805f0136016404c409b8006156c01c846b07aa1d543c980130c4a1fe40c1409980260fcc00f80030d0605e404c8a9b036a078c3fc8bcc81332eec1798c1080bf) (ReplayFast.packedGroup 6 0x43413a8cb31aba08f44f782ad13b1043609e81830b3a00ec07980651e5a021465b8d671ac208f414d89d880cb04f40c1803b01e63cb43f4859d1dde1624032815c80db32e46b1805501c6050c6d38525117a00cc0c48d9900920fbc6cf806d16ce00943b1810d0de60724698418985e23a2c2ad8dac830727e47b6417b80aa00bc03a86eb0de6175c3ac821d0a561e320bcc0491a6d04f615a859d144900ee0bc802104ae00ec09e41798042095c15a41779b1e09e40418d6682cf09d41468d7082bb3cb404289e312ba1aa4093815504ea35ac2078d6c82ab361c2078d84819b033413a828b19b504f604983f3010a278c6108127027a09d41458cdb19d23394058840f19cd04f60428d8919c2361413b840f1ace02c46c34127824e057209acd8304ea35a2080c273050a1fa465f80eb0279021614482850042040409a8085046609342ce811901c604f40588f2d1c12332c7068db1005a015403a86eb0de61b7c3ac8b671c060fbc60b8dfc827b0a2413982851b8a1fa465f8daf005a015403a86eb0de61b7c3ac8c171b7a39f41f78dc116ce36fa042c021020204d41448285056a278c07185990176279404280b11e5a382406d8ccb1c1a3d142fb815d0db6103c4f08e0307de37f42af84b311e902162c580e3051209cc1428dc50fd232fc0168243082636bc02a80750dd61b7c0428dbd07de30846df86a916ce370209ac25700760ad2080c28705120a140618d131e5616d4056826b020203cc15a813514490406142828701860a24689810119e208d412b817b0569034619480d0826b17cc04341018afe050c79585b50ac2005c056826b05420b9c33b837e810700f469b40218106126c010813d0b3a05e2010c13d020202c401080831b0e126c0b3813513c6036c6c480f30a4a057479687cb081e17dc6c285990d4616244f28e6f067224d209ec101016200840418d870936059c04989e307e6036c6c28d89081e0572041c49b020200840b3813505120a1c0bd80830b2e16740aa8f2d0512149409e8cca82ab06e468940838042059c080849b02f604d44f180f30a4a3cb43e58b9d0bee150c2cc86a30da61b6c04189d513c205dc737815482f70a1c14480b10126278c1f980db02ba05947968e091c06103c70641659a1a342c2078d0e82bb241c4f8410182ba0404049859d02ca05e62928021196e04f409a4101820205720b2c02104e6057409a859d0232024c292813d197d05760b280211ace0ad44f1827719c2059c09a81430b32162c4f2803b0a4a22f40ae89d704ba27b41b7838082cb008409a827301860ad401d8525197e0ad47378163126505761a789331de634bc097804506f900ee4f1859913ca03b40488529105224ca010c021093609d4142803b026a16740498525196604f6737816312ad00864f18599093609d4142803b026a2794010828504ea00ec24d8135076e32cc45e8247010605dc624838d1d6627b2010c9e30b163bc40488d5d126608ec1a480208203167408c402187e600846b58d5d095607d201dc14300761dbc2da826b020204f40ae86750b960d7c006415d8ac2175209ec101007616d41358f2b015a02ec0a185610baa1b4c02980310af60c6a080c4370075030653c82b11599021e0a1858d0ac217d403fc031054100ee1468135050a292c0bc87cb00760ad40b289e30dae17da01dca4b014e09a45ce85430f9604d4142828d02f202c41db859f0182038c03f8259197200ec0078045046234c418e815d020100ee14682851b4a292c1db808701ae088c0358069083e367c09e803b019104f60f78da7081e2ae4543834912c9021e0a1802504620614172803280ff029c1348143007a01fc043813d0065030652580a7192a030209ec2e10049030652580a704d22e742a1828d050a2f6c09a814304b232e40bd80c10c8a057469887b9008a06740198103027a018a060c183018205240c08eb9020604b20c1c00f008a2414118417b9496029c1348b9d0a860a341428bdb037606f40df8033005634c40ae864503d2390c00782db046105e611d82471ac6008465c4165826a0edc04189e31442312209ac165050a09d4146828b1aca36047968cde810704d40bc8143076607ac0bd80bf017a052c199818301ee0204041418385ba0df20bdc1eb02861c340798c1501ea0ccc040808903660354086802482f307ac2bf8948826b07ac0a187ad026a07140b74177933e0ab44ce415593ca24cc3d6834f02aa275c16d818913d9059e0b282410476091c6b08021196d05966be827305120a1c6dc8deb1e5a34120a0c11f01820524381413d85ca099c01241378d461acc2fb4129868a23344b84127857e0aac537412382ba091c47a411d837e3bea08bc12f0272065a089c1ef01b20012084c45b096d040e03480650009040600083530e721bba01cc03907aa1d3c0ba807b063a0ca437a8dd681ff11ac2008ea1180d03f607e80ff1ab211946a840ff889e11446aa40fd90e2356a07cc57f00f617d41b782a10ca6001a078c6890ba9039e073816302be3492073ccb502c232a2001c00307950176001805c816f000c20a40b380060f12051c00302c9027e00182908137000c5324099800616ba041c003078101de001872480e7000c051407180061832037c0030c09018e00189f280bf000c4e2405980061fea029c0030f09)))) (q (q (ReplayFast.packedGroup 6 0x18403280d901da024c1f98f2f006e029c06880251b4e367c01a805b1b4a103c03482c7058627c2034ca0b057e2ada032c013007a34dc01bc029051a09d401680211c5635c401b87e88053004c01e802d0042050c6c480291b1e09e46b380a700d2179c2fb859d07360fd41f986a30db603ec00c8d831e5e19c42ab80651d9e3ca404b818d02b604b403a406587e6029c01e85e707360ed40a1829d00f601940a580ed0122061c15e8a9102a901a6009802d0052363c13c8d67014e00f4010814300d201fc01dc0d901da02047cd82a7004a0614356803a80ff00b4009802902ed01d66938461004501a6009802d0052363c13c8d67014e36242f8803d00420ed40a18061053a0a7c01283f300f601947978d85180a052c0768187006a2a446c581551611016e05385bb1d62062c2054029805a36240098021076a0a640a1856107e63cbc6c286a91b0e055402d8d61006e179c0148a0d1d5e03e4527405b96ce1d8c3ae86e90ed61d5c16082c3085500de2b0857f049e168460688e302a500ce2f3802993323252009c02d18ba00a401080d901ea07bc0798bf9019a024c1fa83f31e5e004c145803319c9004e797856101b216d41da81431b12360c00985e71d9e01ec07c8c051d62055415e40139b0a15842da81430b9e19f40098d61054e0adc02d85770bd60dcc32c83ad006e17e46c8875f0ab6117c5424013876a0a7c2bf80131d95015e6248393072a2682019cce90216339c20789ff057e2a92014c02d00520a2c62e8561019a16d401083b5028600cc67183ef19ca3bac2f385f50b3a162c150806f00e200fc6778ceb19ba122c225810517be19243b9831d0e6218441b8836b16a900ce0168029051631742b080cd0b6a00841da814300ae328401780330bce17d42c582a10bf201bc038803f19de33ac66e855b08aa0414603874f0eaa05d43c98371071e189202bc02d18ba158406685b500420ed40a180330bce17d42ce858b007203e41508ebd053a0184137803f0ca600440518ef7012d00ce016803318b9013646f839511a100a60168c5d0ac203342da80210052174401cc5610286179c72385f50c96162c0e3807e805300b401c8cb700d200b46c48ce10052039406680211b0a3cbc02b804d00ea1bac36f875b006e14c40858d8702aa02741fe40379b0a00dc1f3404d805a361402b83bf19c200a40728c5d019a16d42b081430afe0a84010829f076a08cc16182471afa013401f80711aea362c08581fd020a361c0aa809d08561dac3704069805a36246708039196e00a40728c5d019a16d42b081430afe0a84010829f053a0fbc6c180690162103420d872901d236340578e7d010e296a074c51b08b610a430383d0816300b462e80cd0b6a15840a1857f0542008414f83b50186173c3d78013016209342e68d910cbe35f2061c5f50b3a01c42394069876a08cc1238e3d1afa194c0268071000e11cc33b841a809b158433285f51d9500e612783f3005a33846c480e900423cbc066810b02aa235415f8902806f042c0aa402d8042050c142827305120a1c0168d131b8a013406c80371b620a9c11a8f8f00720dca01dc11506fd00e606c80a707d600e46fe83f5117a1c8201ccdb11e3a038c14c855f00723de4665403987e6383470187570e4e1d845b38038806f008402680d905120a14139802d1b8a0a1c68980a7006e37f402483f5013d00de01b8f4501b203dc0f580a7007500e60858e08806f157c14f80d9014e0ed401e806101da0e6c01b80351a9a38440348457048200e46f5404d85120a14139802d1b8a0a1c6898021009a38340618db1046a157c0418ccb00aa03ac745404d8286029c14e829f00ca3d1402680c382f237f2032c03d049e01847948065012d027e77380f680770324022803a80d3115c528406583d2027a01dc6351a9900ae053802b034a01a401b402d8042050c03285b50186179c0168a4f0ac217d40868e47038e00ea086c5f50ac2293c2f385b5076a050c2bf80f9054200c445e8181018d04060f4813281b72724469402d8042030c2f380650b6a0a1c1428143005a3b3c3258e471e3a33c413181c7046a15842fa808700620a842bd857d1cea16cc0b288d5058a27c2016c0210186179c03285b5050e0a141da81430ac217d42bf82a100de01c468a8d110baa19f4168800d0d36194c03d8ca5005a090c529845508b234240908cd681a3029c527829f01b20ed40a1803d01da09f40c2809b0296044479d8da90a75004e1af8012818710dc03240b18d1601ba032c273050a030c01080650bce3abc4cc80531b7a325465f8243009901962b0802100ca021650685d080cb158414280c3004209cc04280651b7902160298367133101963f48273050a030c0108e2b0d5237042af8c170e9e1b7c0328cbf048603ac08088f502c636e4036c24d0f5d0196139828507e636fc5b38daf049e1eba029c049018900ee01882a10af6014c2ea40338ac206e40664021810a008401d813d0306167407988bd00ca043413a828d197235c46d380b1014e09a46d280db0066049c2078d9f01a2358c11e806c821b04f40c1859d0b3202ec03285f70db6278401d88bd01e627940718085004232dc6c78d8904f2359c05880a704d2036c019812702aa0fbc0688d831ac212cc02a81e680cb04f401d818301e616740428f2d00ca) (q (ReplayFast.packedGroup 6 0xb6012807f00ea050c1c3859d004e167c05d85e512ae07ac05e827500021fe410888bd01ee035c1be8151005a021c4a58b9d0b7200da043cf2d197900b61db802d068901fe012813100020694108802702861fe42cf80bb075604f41be80f680eb094c000406d8ee23232034c143054e0eac0df817c806f0e4479f8268804b009c00087f904a616742c8859f00d204f401b80bb054e037c15180ab037e00040a1821107120e44012815100a600e2034c0270b3e02ec2f280618b3a060a02dcccb051e329201bc0470f8100be678828f1b61009e0008217008600dc2b387f90496365c2bf80cb1d0e003c008804b045a1ebc0308599004e0f6c0178351007100be2b3814300b601a43298014804f0634000824b0afe159c065800f045a012c01380111b2e0c74743804f0ff2085c021830705da015c034802f00da0a3c6a68dfd1c2a03fc6eb40698286016c0068e5106de2d52030c0010ace092c74380610196012c3fc80370f5e01a401c859902e20d42034c001049600dc3d780610ace032c02580271b2e0c74743804f060e0bb4032803300da0a3c6a68dfd1c2a01a46eb406d99ae342468a8cfb00d330fc2358ec9180d01960a186d3072e1a62030c001049615fc2b380cb001e08b4025804f1b2e1fe401b82170086050c3d785f30bea00ec03083151cae01bc1dd806707ed01860008567049600dc3d785f50196003c10b804300ae003404c82d10ba900be146828b194e346c68f8cd9005e340a02dc143038e06fc09f81b280af161c5644025804a0e4201cc039051a0a2c683402596aa0614012405580aa0b1c7cc405591820b244b6405382520b24128404d8e1e331a01dc217008600fc1988099054100de01b8000807334141478dea805f00bc07f40378ace092c51c403182620df4077402d81820ac41a48a68804b09940a1821309250016117817f02960012010c963058e25e2009c019073500261b382a28003004c01080010bce26640048ecf00a600840048031004a00b414c803b051a32dc6c18d61006e3622018c00900420004015c7bf0b6a00e2004c001004a004c01080090092179c4cc8022805300a416282c113ee21244fd402991de02d415f88ba80130004004802100520a742ce857f0b26004c2f389990bde009401683b5025600ac0268cb71b1e360c6c480eb005e3a643a88769085610b4206803102aa3b5c71e81590a3636340d481a30009013601580010042179c00485f70da616742bf801313320094016828d1972369c0758023001e02fc02682bf048e243c6c0838f0e2a38cc47f402b800200842f380090bee1b4c09580290b3a15fc2c98013133217bc012802d0046031c5888027008a038c45e822f00560c7402a8cb71b1e360c6c485571d32048c3a787511afa05d43b48715085a35d41bf831904de1bd42a48d8b145611bc28d8d8c80ab015c15f89ab07322aca018c5bb0816016c26580308067015c15f82c1006500c62dd8eb100b618541bf4029805a059c06940098026008400085e7133200941da81430ac215fc2ce85f50046003c1178009018e00a4070829d0d521fa401880c31dae0a8432b8098806300b401882751ada32cc6b580eb073900c665b815501d62442014c5e70286394400a8a4f030200c2004c14301b200542f38eaf117a00c45274001804a004c0108001138e00240248023818a370c06440098026008400089c7004a00b40118029018e03140c680450056015465b8d61047a002202ac0210002008c012802d05320a3401dcd991972358c6d38037847a03ac0bd4029804600840008f1d004a00b407180d9054e02ec4718029051a32dc6c18d6100aa08f40a240299972358c11e859f12ce369a011c0010042050c1d485610ba216d41894001804a004c0168021005203640008049004600ec6c78279006e359a01dc0130092008406c8025005a09d41468d71006f029c04f4023941a10c2000c02901c6008c01680371b1e360c01d801304f2359c0538025196e008406c80f703d603245578045057e0004015403b805a3a8a011c03b004a008401480d901ee07ac011403b804a008401480d91a720b0c0168037051a3664012801304ea35c40538029019201140158cb901c6000201bc021005200d65068eea804726f41c98aae801332dc6c78d830aae11840af819b00461d640048494805700b4698828d1a4d00a600980210052012406289990176167c606402980520094016802b051a369c65c80eb104a245a015c013018e00b40128cb700420ed400980291b1e09e46b3829d0056349c6c480eb1b06155c091806d1af900060af874d1d1e0002019c8cb0732243a014c4370026008443689990fd20314010801310da0a940df81c71c5600b44cc8053026a0094022802904ea32cc07580c70ba6245c7408033036d00a63548cb71ace349c07580291b1a031c2e989171d0200ce27b89148053361c23382af0e9e1d543ad87770142055476b848902be146c0844025802600b4010803d00520a3401280330f7e3b3c69b40338bce266401e839b076a050c01980d91d5e03b40488813006a0fcc797805b006e369c2fb8d9f1b4a1a8c2078671057900de2f38999007a0e6c1da81430136052c03d4025802600f40108143004a271c01d8013004200944e38c94804b00a41468013007a00b401083b50286) (ReplayFast.packedGroup 6 0xe6c181843b0c2d00962cc800313fa008c78a80f0800b07bc001800101de279c47082ff06160472001c00503de009c0118001004a278c1b283b5017614f415b8ee117fa15fc19581db06f20ddc0014025800a166401b8023024a001400089e5004a02f40d580bf029202444948a2f13ba128c05440258046279402c8f2d0be617d4092800502b6009c744800100b61a4434a86e516223bbc180858b01223bcc18d802506fa01c4024813b13ba34cc49389e901fa123413980ad0c3a371a02dc0591e5a15840118125004e00041d382eb0b1602ac02d4059800a009c1b280bb1442008c09280050002016405e81b1035606840ab4059804604940138001074e0bac02c858b06de016e075838280b31b9401380010602008c092800503de029c03e801d8a4a05b2006c00d057e0b0c4b7400d801a02ba002c00500463992006c00d058e2502006c937095227d2002c001004600341da80d91f563b3c75780a70afe009c195800503b6179c588801d00ae1b4c003400583d6068405f80590009007600683b5004e179c0008eaf03b60074767857f014e204c7d58023162203240678057008a01241d3830304ca164c150861700b6121c35d82bf080d016e10f8500801b008c4f18599000200340d881ed004603c2006c05b0bea3cb42b0802700460004092836905d60ecc0758b111dde162c02f832f0019017e19d87f30d560c6c070405b8256017c01380230002166405d805b0bee0bac2bf8ef112921b4c45e81eb01c1016e05d85f70d46016a02fc027004600040ed8297173a1f2c00e85430bee1a8c209805b804624cc4f2800111fa12ac054402780b6009c01bc0d91de5009e02d80d9076a008c0928001006e07ac05e81a1017e03541538e671f1e009a01bc0370ac2016c02f8ee11d5e0d9a02fc05b006e28342b085d1000200dc0ed805b141a158406c80230bce17d458880b0806f016c0118125006e00f40408d471dc2399c7c780bb0bd60dcc7d7822e806f028402d80231d12085401b8e2b02a629ea01bcb110a4a02840118e890002076c05380c9008a00dc2bf85b7045e030402f8a1d06a9030600085a10a7a158c7c3826e806f008c02d80d91d1200041538f9b006e0ada050c05b00460004767858b0142003c01e80c1045d0286000805b1cd21b4c1d38eaf03b6162c76780231d12028407680c51d7902862c9858b0046049475780011cd21b4c1d3826505420ddc351859910263b3c06085251c7a035c18b8617014211d41fb40d78c1218cc24f83e881ab15fc0818004818339a429286a30da6030202dc023024a016c047c1ef01223bcc06b80d5011e0472054c0a9057e0c92054c9df055a27d202dc02313c6000402d804503560bd40648b11014e3bbc2cc859301d202ec0928e8901c602a43d6405b8046278c000805b0362166401189e30c7e03c653889e080b7016c074c02313c617d407440eb958222f2074c02313c616644f289331ce620a202dc023126603a4744805b02c2038a074c02312663a2405380c9007a0392052c07d013b0df4771409381360a3c04e40638afe018a047c1390711008e011800103de023c292860b060239ba042c30b02e1008e01185610b3a02142cf80928147011405240938b3a000401189570ba61a3473980a28047024c01180f2806f17ac01b40238126167c03080bb0bca093412589990b3a008c0228021804203960738289013a3322060ca1d066d02a6199833502961aac03480a90b79028e07280c109662a0a005c3b1000e002c051400d801a026407840e591ee0b1c1588a7481c7038c6dd82731b01038e1448f80816f00f47b380b681c30e0c1d340db801e3d9c08140c1858e0ac40cc80c081a7178c1448f74803f1b4c0668689003d034600088e1178e016a066c5e70532041c1da85c90da6172c34480cb80d2001a063ca73057e0b0448440c5844e0a6408383b506ee098c1bc814b0005004e00b801280bb0c040af80328083179c1da800106d21eb447582490082242c1538ecf037e017205ac3a706ee2732059cc05142d017e368805e81630a6408383b5000e0a9c0348587045d02be4c789f6815b119c2358dca80570d8401540ab8b62028e33b82a08027003c00940a1861e1b2204fc56b0e3d019e1da80b300cd02760b18161195d026e66a8161193d01b602a806d0b99021e03f828f199101fe66a8ca280eb0de40d083a680db12cc01740698caa194c150406581060a8a02dc39f03e501361878032807312b4473402f83c20b1c01740378532041c1bb826508220c5a019c81b19a60a3c698403194b20a8a017c2c9121100b61bc80ad16a900ae0df81cd022e05aa013c5e906e60b8c13740258382074c07b4001804a0004013856714720ad2013c001004a3a3402587f9004e00b401887af0b32391c015802f007204741a8402f804e0094000802d00621ebc0158e8d0096391c0e381bf03661fe41838065006600bc02d823d01b500c60a180d9054e3e3c1b980cb0022010478087710e4100b60128e890001009601280270002050c108802d0ff2167c05d8037027a07ac018806c806f050c0348131075500b60008211004e00dc012807f00ea050c1c3859d004e167c05d85e512ae07ac01680010ff2084407b837d02a201344fc8344809b00043fc8075009900b60008211004e00b401bcf770279))) (q (ReplayFast.packedGroup 6 0x3c542cc8005000e1b4c1d984030bee00342c5854f0005003636980010bee38fc2c585c910722dc42598836800f001c00080b8800f001c00d80010b321cd2003c5990b2600141d985f50baa026432b8006800b3c542cc80050002251a002c0050b3200040038f150576007c2c586d31f56036473481910635001678a80050b32000411986f7057600341598013144d00367d580d91d9e38f447d85930b16005479d8137093900162cc80050002003400840059e2a16640028ecf0002007e1598f61144d004e2598944800b01ec00240118002253c5308a2d028e085c10c8ecf144500364d38a628013010c004823f046e2cfa005c347147e0cfc518400980862d3411c8bc0800f000478a86f6800b22f410b804303d6370c03140038b92172c15480ca8003000c00387af000a001c0008027049e158400580088003167c013800b000202ec01582a48003167c05d8011000e000c000811900aa002c15282a301ba0934110805319e62f1c00640118006092c005859f01760a8c09e400b800a10dc003c0050be617d42b08003023e000401380070b3a162c180800b1ca21efc0e381cd01be1eac066803b066e1aac1c1813f074d002e2ce80030b32002c52080050be617d401383b5023e15842c585b50542000401f80110c22276c4cd8028802301a477b400b8b3a001c01380050be6000c00580130ae1002e2ce80250002000c08f8005004e002c2cc8033000e0fdc55185210021002e2b0858b0b6a0a842ce83b50be617d4005806b053a030c058837b0835002e1da80311c8e02ac4cd8066800f009c005859d000e39443df80df0f560d640e6891e800f009c0058001000a00b401785f5076a17cc001811f0ac2162c2da82a100e200fc00f811b006a167417f802100460d6401c8006806b0ed40468169032e01da011c58b0b3a0ed42f985f50ac20fdc02881970756008c0358057006d00be00285f5004e0ed42f98003023e15842c585b5054201bc01f859d00160c5c3528e8d023a10f400787ab1c8d002e0138021000a000400583f50b3a1664012804f006a00bc1b480cd013d00e61d0809e80171674012800b005f009c72881bf0b3a166401980030a52004625980c6801700bc00285f5004e0ed42f98003023e15842c585b5054201bc01f85990b3a00e4009809700222d54005806906d20c5a01cc02f0006047c00285610b1616d4150859d004a166401383b5004217cc2fa83f7006a007c1b487f3065a030c01bc00b083500d60738287013601fa017c0050ac200042ce8e8d00222d541d0871e804f000c09e40238b1617cc2b080150186391a010c0050be6000c000859d056a26640108c950be626645e38023003e3e2c0b640218002000c2ce802506ba14840638599096600ca006ccbd04e6039a002c005001a399200fc1cd06560a9a002c599004e003400182b5076a0084002811f000200bc4708a410052007c14e8035007200dc517819f020100e600680031cd20ad201bc6a30da63c3405a8e3c803f053c2f38e47037e037400f830102d9007e1f9808d003e19c2017c027001a000c15a83b5000a00040178f8b01b60d643d5402f8bce26645e38e470f7e06fc0e6808302d9009e01080010006003400282b5004e23ac019802f0cbe083c5208029006a0c3c0b8403587e6301403d403380062434477402f8006003400282b5023e391c0df81cd01ba037c0b9816f07e6043c5408a410051009e2f38999178e008e0a0803d02e10086002800105fe008200fc6a30bed001e137864b0afe1842002c00d000630342cc80050046000c0068c0d0bce00940038001003e23ac1b483010066057c72283f30bee301436d8028803f00140118003001a30342f38025000e1eb40b18161044a39142b88032800b00340128005000f001c00680030b323032003c02f01760034744800300020ad4606802506d20ed44cc8225004e00d402b801f076a076c14e800703be1b4c0d3807500ed00d6001800d181a000415a802f05d60da47238a3d037e14a4014402f8176003474480030002008c1da8999178e009c0728024804f147c05b4025804a0b141608936804b000c46082bf1171008e00680030569007e069815f01a100362cf801f06c200342ce8003003e1734000802111d6197c107830f041500863fc8084801b003400f81f101760184001811f000226645e3860b039a0524153808b049a05c200fc01f0b3a000c0008055000a0084475825700ba3912010c00300aa1734000865f02c20134107400580020bfc3fc8004803f000400180bb00c226645e3800d0b3a007c0118021049a0a9c0df800300020d74291401f8496011c00f4023849e019200fcd37054500360068095001a000c2ce802f0b9a167400189a9007100362ce800300d900161858093010d000e011801f000600d44f14003803e000c0118005004a0fcc47180910e1a01e40064005803e000c011853d004e07bc04880ef01b20012013c01f004602ec001802507e6009c06c82a717f215fc0598ebc804f007c01189e2804b000c079401f8006008c0008025076a03647d58ecf0bce009c2b08a0d01e603d407c801f03d60e9a013c599000627f40128ecf0afe179c4098eaf1f56036400180230002164c079870d025617dc07a804107e6022435186d303d630141d383e905b6099413183370542) (q (ReplayFast.packedGroup 3 0x1cd2002c00106da000e2ce80030002001440a808f0b32000c000859d14d900160038005000600041b089d303de000c0008091148214944e784ad04f6272a003c365000b00142ce859906d100161ab835b0006000453640038466000c0f780050022001c004800b0afe003c482800d01461dc2006c14d03de040c089822c8017001400882330006001c2cc8001001a3dcc005400d801a32d411e8d5e801f080400182330f56003c00b80190149004600181ef000a08cc0088e89060a16b2008c005039e149400181ef13fa01cc0f785e102d9001e7448e8d0fd6001a006c2350486090465d4007809634a2002c0910007) (ReplayFast.packedGroup 2 0x2167c002400180060014000800b001220d40034003800a167400680088003000451a8011057200044728003001d00460008a1e80130004004400f80021bc2006c091028603cc0068045025e0272006c1ef0039002e2ce8004801328d47c88a48800b001472d40078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22642 : (runProg 6 (evenMask 217) (s22642,get4 s22642 0) p22642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h86 h88 h90 h96 h100 h102 h104 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4112,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5279 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z6270,Z1897,Z1897⟩,⟨(R u49 Z2930 49),Z7699,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4616 u38 38) u102 102),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1084,Z5503,Z1084,Z1084⟩,⟨(R Z2184 u108 108),Z6624,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3194⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1326 90),Z5817,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2398 u102 102),Z6965,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3413⟩,⟨⟨(R u79 Z647 79),Z5030,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z6062,Z1497,Z1497⟩,⟨(R u113 Z2632 113),Z7236,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4240,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,(R Z5320 u86 86),Z948,Z948⟩,⟨Z2038,Z6344,Z2038,Z2038⟩,⟨(R Z2988 u26 26),Z7758,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),Z4688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R (R Z5676 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2243 44),Z6714,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z480 u26 26),Z4887,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1345,Z5857,Z1345,Z1345⟩,⟨(R (R Z2501 u104 104) u108 108),Z7038,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3495⟩,⟨⟨Z705,Z5072,Z705,Z705⟩,⟨(R u90 Z1533 90),Z6124,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u116 Z2695 116),Z7264,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4308 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z981 24),(R (R Z5372 u86 86) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2131,Z6460,Z2131,Z2131⟩,(R u90 Z3010 90)⟩,⟨⟨(R Z294 u86 86),(R Z4740 u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1194 24),(R Z5736 u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2303,Z6791,Z2303,Z2303⟩,(R u63 Z3265 63)⟩,⟨⟨(R u90 Z504 90),Z4934,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1400,Z5964,Z1400,Z1400⟩,⟨(R u113 Z2528 113),Z7098,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3602⟩,⟨⟨(R u79 Z745 79),(R (R Z5164 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6186,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,Z7436,Z2768,Z2768⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R Z5413 u86 86),Z1048,Z1048⟩,⟨(R u44 Z2151 44),Z6540,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u79 Z346 79),(R Z4784 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1267 90),(R (R Z5798 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,Z6906,Z2358,Z2358⟩,Z3321⟩,⟨⟨(R u44 Z581 44),Z4996,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1434 90),Z6014,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7177,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3649⟩,⟨⟨(R u15 Z764 15),Z5218,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1784,Z6232,Z1784,Z1784⟩,⟨(R u127 Z2834 127),Z7622,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4164,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z886 u26 26),Z5288,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1922 u102 102),Z6286,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),Z7710,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4638,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z1089 24),(R Z5601 u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2189,(R Z6648 u104 104),Z2189,Z2189⟩,Z3212⟩,⟨⟨(R u65 Z434 65),(R Z4855 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1330 90),Z5825,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6982,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3451⟩,⟨⟨(R u79 Z658 79),Z5038,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z6078,Z1503,Z1503⟩,⟨(R u113 Z2636 113),(R Z7241 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4270 u86 86) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,(R Z5326 u86 86),Z964,Z964⟩,⟨(R (R Z2052 u36 36) u38 38),Z6412,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z2992⟩,⟨⟨(R u65 Z227 65),Z4708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1181,Z1181⟩,⟨(R u44 Z2249 44),Z6731,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z484 u26 26),Z4899,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1369,Z5866,Z1369,Z1369⟩,⟨(R (R Z2505 u104 104) u108 108),Z7043,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3506⟩,⟨⟨Z712,(R Z5085 u86 86),Z712,Z712⟩,⟨Z1553,Z6136,Z1553,Z1553⟩,⟨(R u49 Z2712 49),Z7279,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4428 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R (R (R Z5387 u38 38) u86 86) u102 102),Z999,Z999⟩,⟨(R u44 Z2138 44),Z6478,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3045 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4752 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1198 24),(R Z5747 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2330,Z6827,Z2330,Z2330⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1404,Z5978,Z1404,Z1404⟩,⟨(R u113 Z2534 113),Z7119,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3616⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6196,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R Z7472 u104 104),Z2781,Z2781⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4538 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R Z5432 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2155,Z6556,Z2155,Z2155⟩,(R u63 Z3127 63)⟩,⟨⟨(R u24 Z369 24),(R Z4793 u86 86),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1287,(R (R Z5803 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2367,(R Z6910 u104 104),Z2367,Z2367⟩,Z3328⟩,⟨⟨Z608,(R Z5006 u96 96),Z608,Z608⟩,⟨(R Z1445 u96 96),Z6028,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2572 113),Z7192,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3690⟩,⟨⟨(R u79 Z785 79),(R Z5236 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1789 u36 36),Z6244,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2847 127),Z7639,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4184,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z904 90),Z5299,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1989,Z6300,Z1989,Z1989⟩,⟨(R u113 Z2955 113),Z7721,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4660,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1093,(R (R Z5619 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u44 Z2197 44),Z6668,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3221⟩,⟨⟨(R u65 Z446 65),(R (R Z4868 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),Z5835,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6986,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3460⟩,⟨⟨Z679,Z5044,Z679,Z679⟩,⟨Z1510,Z6096,Z1510,Z1510⟩,⟨(R u116 (R u100 Z2683 100) 116),Z7247,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z5350 u86 86),Z969,Z969⟩,⟨Z2084,Z6428,Z2084,Z2084⟩,(R u90 Z2998 90)⟩,⟨⟨(R u65 Z239 65),Z4720,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1186 24),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u44 Z2258 44),Z6747,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u90 Z491 90),(R Z4921 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1382,Z5886,Z1382,Z1382⟩,⟨(R u49 Z2514 49),Z7051,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3561⟩,⟨⟨Z717,(R Z5147 u96 96),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6156,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),Z7351,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3873⟩⟩,⟨⟨⟨Z87,Z4458,Z87,Z87⟩,⟨Z1010,(R Z5399 u86 86),Z1010,Z1010⟩,⟨Z2142,Z6496,Z2142,Z2142⟩,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z314 15),(R Z4773 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1202 24),(R (R Z5790 u38 38) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2345,Z6873,Z2345,Z2345⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z550 79),(R Z4949 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1414,Z5986,Z1414,Z1414⟩,⟨(R u113 Z2540 113),Z7131,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3633⟩,⟨⟨(R u79 Z753 79),(R Z5205 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6208 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7569,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨Z162,(R Z4548 u96 96),Z162,Z162⟩,⟨Z1075,(R Z5457 u96 96),Z1075,Z1075⟩,⟨Z2169,(R Z6576 u104 104),Z2169,Z2169⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z401 u104 104),(R Z4802 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1318 90),(R (R Z5808 u38 38) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2381,Z6921,Z2381,Z2381⟩,Z3357⟩,⟨⟨(R Z615 u108 108),(R (R Z5021 u38 38) u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1465,Z6038,Z1465,Z1465⟩,⟨(R u113 Z2577 113),Z7200,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3704⟩,⟨⟨(R u79 Z791 79),(R Z5260 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1848 100),Z6254,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u24 Z2875 24),Z7656,(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R Z4080 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4210 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z5308,Z922,Z922⟩,⟨(R Z2025 u104 104),Z6312,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,Z7735,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z195 1),Z4676,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1129,Z5650,Z1129,Z1129⟩,⟨(R Z2237 u108 108),Z6696,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3225⟩,⟨⟨(R u65 Z452 65),Z4879,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1339 90),Z5847,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2454,Z6995,Z2454,Z2454⟩,Z3488⟩,⟨⟨Z695,Z5052,Z695,Z695⟩,⟨Z1520,Z6106,Z1520,Z1520⟩,⟨(R u116 (R u100 Z2690 100) 116),Z7255,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4300 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,(R (R Z5367 u86 86) u96 96),Z973,Z973⟩,⟨Z2115,Z6452,Z2115,Z2115⟩,(R u90 Z3004 90)⟩,⟨⟨(R Z271 u38 38),Z4734,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1190 24),(R Z5730 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6762,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u90 Z499 90),(R (R Z4928 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1392,Z5956,Z1392,Z1392⟩,⟨(R u49 Z2524 49),Z7070,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3585⟩,⟨⟨(R u15 Z741 15),(R (R Z5160 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,Z6172,Z1629,Z1629⟩,⟨(R u113 Z2744 113),Z7423,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1017 u88 88),(R Z5405 u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2146,Z6512,Z2146,Z2146⟩,Z3071⟩,⟨⟨(R u79 Z334 79),Z4780,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1260 u26 26),(R (R Z5794 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2351,Z6899,Z2351,Z2351⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z557 79),(R Z4980 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1423 90),Z5996,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2548 49),Z7162,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3641⟩,⟨⟨(R u15 Z759 15),(R (R Z5213 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1763 u102 102),Z6220,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2806,Z7588,Z2806,Z2806⟩,Z4028⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4600 u38 38) u102 102),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z1080 24),(R Z5462 u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2180,Z6600,Z2180,Z2180⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4811,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),(R (R Z5812 u38 38) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2393,Z6959,Z2393,Z2393⟩,Z3378⟩,⟨⟨(R u15 Z622 15),(R (R Z5026 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,Z6052,Z1481,Z1481⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7218,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3730⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5265 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z6262,Z1871,Z1871⟩,⟨Z2912,Z7691,Z2912,Z2912⟩,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4116,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5281 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z6272,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z7703,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4620 u38 38) u102 102),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1086,Z5506,Z1086,Z1086⟩,⟨(R Z2185 u108 108),Z6628,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3195⟩,⟨⟨(R u1 Z424 1),(R Z4851 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1327 90),Z5819,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2399 u102 102),Z6969,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3417⟩,⟨⟨(R u79 Z648 79),Z5032,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z6064,Z1499,Z1499⟩,⟨(R u113 Z2633 113),Z7238,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4242,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,(R Z5323 u86 86),Z951,Z951⟩,⟨Z2039,Z6348,Z2039,Z2039⟩,⟨(R Z2989 u26 26),Z7765,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),Z4692,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),Z5692,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2245 44),Z6719,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3249 127)⟩,⟨⟨Z481,Z4889,Z481,Z481⟩,⟨Z1355,Z5858,Z1355,Z1355⟩,⟨(R (R Z2502 u104 104) u108 108),Z7040,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3496⟩,⟨⟨Z706,(R (R Z5077 u86 86) u96 96),Z706,Z706⟩,⟨Z1536,Z6130,Z1536,Z1536⟩,⟨Z2700,Z7266,Z2700,Z2700⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4334 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z982 24),(R (R (R Z5383 u38 38) u86 86) u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2135,Z6464,Z2135,Z2135⟩,Z3012⟩,⟨⟨(R Z295 u102 102),Z4743,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1195 24),(R Z5737 u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2304,Z6809,Z2304,Z2304⟩,(R u63 Z3266 63)⟩,⟨⟨Z507,Z4935,Z507,Z507⟩,⟨Z1401,Z5966,Z1401,Z1401⟩,⟨(R u113 Z2530 113),Z7101,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3613⟩,⟨⟨(R u79 Z746 79),Z5190,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6188,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2775,(R Z7437 u104 104),Z2775,Z2775⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R Z5414 u86 86),Z1063,Z1063⟩,⟨(R u44 Z2152 44),(R Z6544 u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u116 Z3112 116)⟩,⟨⟨Z353,(R (R Z4788 u86 86) u96 96),Z353,Z353⟩,⟨(R u90 Z1268 90),(R (R Z5799 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2360,Z6907,Z2360,Z2360⟩,Z3324⟩,⟨⟨(R u44 Z585 44),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1435 90),Z6016,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7186,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3651⟩,⟨⟨(R u15 Z766 15),Z5219,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),Z6234,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2837 127),Z7633,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4168,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,Z5289,Z887,Z887⟩,⟨Z1923,Z6288,Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R Z7714 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z181,Z4648,Z181,Z181⟩,⟨(R u24 Z1090 24),(R Z5605 u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u44 Z2191 44),(R Z6652 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3214⟩,⟨⟨(R u65 Z437 65),(R Z4856 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1331 90),Z5826,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6983,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3452⟩,⟨⟨(R u79 Z660 79),Z5039,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,Z6080,Z1504,Z1504⟩,⟨(R u116 (R u100 Z2679 100) 116),Z7242,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4271 u86 86) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z965,(R (R Z5341 u86 86) u96 96),Z965,Z965⟩,⟨(R (R Z2053 u36 36) u38 38),Z6416,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z2994⟩,⟨⟨(R u65 Z232 65),Z4710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1183 24),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u44 Z2252 44),Z6738,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z485 u26 26),Z4901,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1375,Z5869,Z1375,Z1375⟩,⟨(R u49 Z2509 49),Z7044,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3517⟩,⟨⟨Z714,(R (R (R Z5139 u38 38) u96 96) u102 102),Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6140,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2717 49),Z7282,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4436 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1000 116),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u44 Z2139 44),Z6480,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3049 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4757 u96 96),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1199 24),(R Z5748 u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2339,Z6837,Z2339,Z2339⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z543 79),(R Z4945 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1411,Z5980,Z1411,Z1411⟩,⟨(R u113 Z2535 113),Z7122,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3618⟩,⟨⟨(R u79 Z750 79),(R Z5201 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6198,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2790,Z7485,Z2790,Z2790⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4542 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),Z5447,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2156,Z6564,Z2156,Z2156⟩,(R u63 Z3128 63)⟩,⟨⟨(R u24 Z372 24),(R Z4795 u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1315 90),(R (R Z5805 u38 38) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2375,Z6911,Z2375,Z2375⟩,Z3351⟩,⟨⟨Z612,(R Z5008 u96 96),Z612,Z612⟩,⟨Z1447,Z6032,Z1447,Z1447⟩,⟨(R u113 Z2573 113),Z7193,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3691⟩,⟨⟨(R u79 Z786 79),Z5245,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1800 100),Z6246,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2850 127),Z7641,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4060 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z905 90),Z5300,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1990,Z6302,Z1990,Z1990⟩,⟨(R u113 Z2956 113),Z7722,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u100 Z186 100),Z4664,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1094,(R (R Z5621 u38 38) u102 102),Z1094,Z1094⟩,⟨(R u44 Z2198 44),Z6669,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3222⟩,⟨⟨(R u65 Z447 65),(R (R Z4870 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1336 90),Z5839,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6990,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3462⟩,⟨⟨Z688,Z5045,Z688,Z688⟩,⟨Z1514,Z6100,Z1514,Z1514⟩,⟨(R u116 (R u100 Z2685 100) 116),Z7248,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4288 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R (R Z5352 u86 86) u96 96),Z970,Z970⟩,⟨Z2107,Z6436,Z2107,Z2107⟩,(R u90 Z3001 90)⟩,⟨⟨Z247,Z4724,Z247,Z247⟩,⟨(R u24 Z1187 24),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u44 Z2261 44),Z6749,(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u127 Z3257 127)⟩,⟨⟨Z496,Z4922,Z496,Z496⟩,⟨Z1388,Z5891,Z1388,Z1388⟩,⟨(R u49 Z2515 49),Z7058,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3572⟩,⟨⟨Z718,(R (R Z5157 u38 38) u102 102),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6164,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),Z7356,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3874⟩⟩,⟨⟨⟨Z88,Z4460,Z88,Z88⟩,⟨(R u116 Z1011 116),(R Z5400 u86 86),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2143,Z6497,Z2143,Z2143⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z317 15),(R (R Z4775 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1235,(R (R Z5791 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2347,Z6884,Z2347,Z2347⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z551 79),(R Z4950 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1415 u26 26),Z5988,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2541,Z7133,Z2541,Z2541⟩,Z3635⟩,⟨⟨(R u79 Z754 79),(R Z5206 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6210,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7572,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4551 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1077 24),(R Z5458 u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2170,Z6580,Z2170,Z2170⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4806,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1319 90),(R (R Z5809 u38 38) u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2386,Z6934,Z2386,Z2386⟩,Z3359⟩,⟨⟨(R Z616 u108 108),(R (R Z5023 u38 38) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1470,Z6040,Z1470,Z1470⟩,⟨(R u49 Z2606 49),Z7215,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3706⟩,⟨⟨(R u79 Z793 79),(R Z5261 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6256,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2886 116),Z7674,(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R (R Z4086 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4212 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z5310,Z925,Z925⟩,⟨(R Z2027 u104 104),Z6320,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2977,Z7740,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z200 1),Z4680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1130 24),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2238 u108 108),Z6700,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3226⟩,⟨⟨Z455,Z4881,Z455,Z455⟩,⟨(R u90 Z1340 90),Z5848,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u44 Z2465 44),Z6999,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3489⟩,⟨⟨Z696,Z5054,Z696,Z696⟩,⟨(R Z1521 u26 26),Z6108,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u116 Z2691 116),Z7257,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4302 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z975 24),(R (R Z5369 u86 86) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2119,Z6454,Z2119,Z2119⟩,(R u90 Z3006 90)⟩,⟨⟨(R Z273 u38 38),(R Z4735 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1191 24),(R Z5732 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6767,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,(R u127 Z3261 127)⟩,⟨⟨Z500,Z4930,Z500,Z500⟩,⟨Z1393,Z5958,Z1393,Z1393⟩,⟨(R u113 Z2525 113),Z7080,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3589⟩,⟨⟨(R u79 Z742 79),(R (R Z5161 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,Z6176,Z1659,Z1659⟩,⟨(R u113 Z2745 113),Z7432,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4492,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z5406 u86 86),Z1023,Z1023⟩,⟨(R u44 Z2147 44),Z6520,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u44 Z3083 44)⟩,⟨⟨(R u79 Z335 79),Z4781,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1262 90),(R (R Z5795 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2352,Z6902,Z2352,Z2352⟩,(R u127 Z3298 127)⟩,⟨⟨Z565,Z4988,Z565,Z565⟩,⟨(R u90 Z1424 90),(R Z6002 u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2549 49),Z7169,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3642⟩,⟨⟨(R u15 Z760 15),Z5214,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,⟨(R u63 Z2814 63),Z7591,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4034⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4604 u38 38) u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1081,(R Z5463 u96 96),Z1081,Z1081⟩,⟨Z2181,(R Z6604 u104 104),Z2181,Z2181⟩,(R u127 Z3166 127)⟩,⟨⟨Z406,(R Z4827 u96 96),Z406,Z406⟩,⟨(R u90 Z1323 90),(R (R Z5813 u38 38) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2395 u102 102),Z6960,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3380⟩,⟨⟨(R u15 Z634 15),(R (R Z5027 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,Z6054,Z1482,Z1482⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7221,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3732⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5266 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),Z6264,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z7693,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4120,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5282 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z6278,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),Z7704,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z178,Z4634,Z178,Z178⟩,⟨(R u24 Z1087 24),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2186 u108 108),(R Z6632 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3200⟩,⟨⟨(R u1 Z426 1),(R Z4852 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1328 90),Z5821,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2400 u102 102),Z6971,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3418⟩,⟨⟨(R u79 Z656 79),Z5034,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z6068,Z1500,Z1500⟩,⟨(R u113 Z2634 113),Z7239,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4244,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R Z5324 u86 86),Z960,Z960⟩,⟨Z2040,Z6404,Z2040,Z2040⟩,⟨(R Z2990 u26 26),Z7783,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),Z4696,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5717 u38 38) u96 96) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2246 44),Z6720,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z482 u26 26),Z4891,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1364,Z5860,Z1364,Z1364⟩,⟨(R Z2503 u108 108),Z7041,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3498⟩,⟨⟨Z708,(R (R (R Z5079 u38 38) u86 86) u102 102),Z708,Z708⟩,⟨(R u90 Z1545 90),Z6132,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2706 49),Z7270,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4336 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,(R (R (R Z5385 u38 38) u86 86) u102 102),Z984,Z984⟩,⟨Z2136,(R Z6468 u104 104),Z2136,Z2136⟩,(R u63 Z3025 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4748,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1196 24),(R Z5739 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2318,Z6812,Z2318,Z2318⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z518 15),(R Z4937 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,Z5968,Z1402,Z1402⟩,⟨(R u113 Z2531 113),Z7107,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3614⟩,⟨⟨(R u79 Z747 79),(R Z5193 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6190,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2776 u38 38),Z7442,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,(R Z5415 u86 86),Z1064,Z1064⟩,⟨Z2153,Z6545,Z2153,Z2153⟩,(R u116 Z3115 116)⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1273,(R (R Z5801 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2361,Z6908,Z2361,Z2361⟩,Z3325⟩,⟨⟨Z599,(R Z5004 u96 96),Z599,Z599⟩,⟨(R u90 Z1436 90),Z6024,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7190,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3661⟩,⟨⟨(R u15 Z767 15),Z5220,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1787 u36 36),Z6236,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2840 127),Z7635,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4172,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),Z5294,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1977,Z6290,Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z7716 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4652,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z1091 24),(R Z5606 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u44 Z2192 44),Z6658,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3218⟩,⟨⟨(R u65 Z440 65),(R Z4857 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1332 90),Z5832,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6984,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3456⟩,⟨⟨Z671,Z5040,Z671,Z671⟩,⟨Z1508,Z6086,Z1508,Z1508⟩,⟨(R u116 Z2680 116),Z7244,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4272 u86 86) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,(R Z5348 u86 86),Z966,Z966⟩,⟨(R (R Z2056 u36 36) u38 38),Z6420,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u90 Z2995 90)⟩,⟨⟨(R u65 Z237 65),Z4712,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1184 24),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u44 Z2254 44),Z6742,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u127 Z3254 127)⟩,⟨⟨Z486,(R Z4910 u96 96),Z486,Z486⟩,⟨Z1376,Z5870,Z1376,Z1376⟩,⟨(R u49 Z2510 49),Z7047,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3553⟩,⟨⟨Z715,(R Z5141 u96 96),Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),Z7292,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4444,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1005 116),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u44 Z2140 44),Z6488,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u15 Z308 15),(R Z4768 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1200 24),(R Z5750 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2342,Z6842,Z2342,Z2342⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z544 79),(R Z4946 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1412,Z5982,Z1412,Z1412⟩,⟨(R u113 Z2537 113),Z7126,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3620⟩,⟨⟨(R u79 Z751 79),(R Z5202 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨(R Z2800 u102 102),Z7567,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z4000⟩⟩,⟨⟨⟨Z139,(R Z4544 u96 96),Z139,Z139⟩,⟨(R Z1072 u86 86),(R (R (R Z5455 u38 38) u96 96) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2167,Z6568,Z2167,Z2167⟩,(R u63 Z3140 63)⟩,⟨⟨Z390,(R Z4796 u86 86),Z390,Z390⟩,⟨(R u90 Z1316 90),(R (R Z5806 u38 38) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2378,Z6915,Z2378,Z2378⟩,Z3352⟩,⟨⟨(R Z613 u108 108),(R Z5009 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1452,Z6034,Z1452,Z1452⟩,⟨(R u113 Z2574 113),Z7194,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3697⟩,⟨⟨(R u79 Z788 79),(R Z5247 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,Z6248,Z1817,Z1817⟩,⟨(R u127 Z2852 127),Z7646,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4190 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u86 86),Z5301,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2001,Z6306,Z2001,Z2001⟩,⟨(R u113 Z2958 113),Z7732,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u100 Z187 100),Z4668,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1095,Z5632,Z1095,Z1095⟩,⟨(R u44 Z2199 44),Z6670,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3223⟩,⟨⟨(R u65 Z449 65),(R (R Z4872 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1337 90),Z5840,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6991,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3465⟩,⟨⟨Z690,Z5046,Z690,Z690⟩,⟨Z1515,Z6102,Z1515,Z1515⟩,⟨(R u116 (R u100 Z2687 100) 116),Z7251,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4292 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z971 24),(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2108,Z6444,Z2108,Z2108⟩,Z3002⟩,⟨⟨Z261,Z4728,Z261,Z261⟩,⟨(R u24 Z1188 24),(R Z5728 u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6752,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u90 Z497 90),Z4924,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1389,Z5914,Z1389,Z1389⟩,⟨(R u49 Z2518 49),Z7062,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3575⟩,⟨⟨Z719,(R (R Z5158 u38 38) u102 102),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6168,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),Z7361,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4464,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1012 116),(R Z5401 u86 86),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2144,Z6500,Z2144,Z2144⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z328 79),Z4776,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1256 u26 26),(R (R Z5792 u38 38) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,Z6889,Z2348,Z2348⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z555 79),(R Z4955 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1420 u26 26),Z5990,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2546 49),Z7136,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3637⟩,⟨⟨(R u79 Z755 79),(R Z5207 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1736 u36 36),Z6212,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7582,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z4018⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4592 u38 38) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1078 24),(R Z5460 u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2171,Z6588,Z2171,Z2171⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4809,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1320 90),(R (R Z5810 u38 38) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2387,Z6935,Z2387,Z2387⟩,Z3373⟩,⟨⟨(R Z617 u108 108),(R (R Z5024 u38 38) u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1471,Z6042,Z1471,Z1471⟩,⟨(R u49 Z2608 49),Z7216,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3726⟩,⟨⟨(R Z810 u96 96),(R Z5262 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6258,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2896 116),Z7677,(R u116 Z2896 116),(R u116 Z2896 116)⟩,(R (R Z4088 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4228,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R (R Z5316 u86 86) u96 96),Z940,Z940⟩,⟨(R Z2028 u104 104),Z6328,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2979,Z7742,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z201 1),Z4682,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,(R Z5656 u96 96),Z1167,Z1167⟩,⟨(R Z2240 u108 108),Z6712,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3227⟩,⟨⟨Z459,Z4883,Z459,Z459⟩,⟨Z1341,Z5850,Z1341,Z1341⟩,⟨(R u44 Z2471 44),(R Z7020 u104 104),(R u44 Z2471 44),(R u44 Z2471 44)⟩,Z3491⟩,⟨⟨Z702,Z5058,Z702,Z702⟩,⟨(R Z1526 u26 26),Z6120,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z7259,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4304 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z976 24),(R (R Z5370 u86 86) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2125,Z6456,Z2125,Z2125⟩,(R u90 Z3007 90)⟩,⟨⟨Z275,Z4736,Z275,Z275⟩,⟨(R u24 Z1192 24),(R Z5734 u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2295,Z6781,Z2295,Z2295⟩,(R u127 Z3263 127)⟩,⟨⟨(R u90 Z501 90),Z4931,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1394,Z5960,Z1394,Z1394⟩,⟨(R u113 Z2526 113),Z7095,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3595⟩,⟨⟨(R u79 Z743 79),(R (R Z5162 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6182,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z7434,Z2750,Z2750⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4500,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R Z5409 u86 86),Z1025,Z1025⟩,⟨(R u44 Z2149 44),Z6534,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3084⟩,⟨⟨(R u79 Z340 79),Z4782,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1264 90),(R (R Z5796 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2354,Z6904,Z2354,Z2354⟩,Z3317⟩,⟨⟨Z579,Z4989,Z579,Z579⟩,⟨Z1428,Z6006,Z1428,Z1428⟩,⟨(R u49 Z2550 49),Z7173,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3645⟩,⟨⟨(R u15 Z761 15),Z5215,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1782,Z6228,Z1782,Z1782⟩,⟨(R u63 Z2815 63),Z7596,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4036⟩⟩,⟨⟨⟨Z172,(R (R Z4608 u38 38) u102 102),Z172,Z172⟩,⟨Z1082,(R (R Z5477 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2182,Z6608,Z2182,Z2182⟩,Z3177⟩,⟨⟨(R u1 Z414 1),Z4836,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),(R (R Z5815 u38 38) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2396 u102 102),Z6961,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3403⟩,⟨⟨(R u79 Z645 79),(R (R Z5028 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,Z6056,Z1494,Z1494⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7227,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5267 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),(R Z6266 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),Z7695,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4156 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z885 u26 26),(R (R Z5283 u38 38) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1920 u102 102),Z6280,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),Z7706,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z179,Z4636,Z179,Z179⟩,⟨(R u24 Z1088 24),(R Z5600 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2188 u108 108),(R Z6640 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3201⟩,⟨⟨Z429,(R Z4853 u96 96),Z429,Z429⟩,⟨(R u90 Z1329 90),Z5824,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2401,Z6980,Z2401,Z2401⟩,Z3420⟩,⟨⟨(R u79 Z657 79),Z5036,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,Z6072,Z1502,Z1502⟩,⟨(R u113 Z2635 113),Z7240,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3758⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨Z961,(R Z5325 u86 86),Z961,Z961⟩,⟨Z2050,Z6408,Z2050,Z2050⟩,⟨(R Z2991 u26 26),Z7839,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),Z4698,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5718 u38 38) u96 96) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2248 44),Z6729,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z483 u26 26),Z4898,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1366,Z5864,Z1366,Z1366⟩,⟨(R Z2504 u104 104),Z7042,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3505⟩,⟨⟨Z711,(R Z5084 u86 86),Z711,Z711⟩,⟨(R (R Z1550 u86 86) u96 96),Z6134,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2707 49),(R Z7276 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4356,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z987 24),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u44 Z2137 44),Z6472,(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u63 Z3037 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4749,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1197 24),(R Z5740 u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2319,Z6818,Z2319,Z2319⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z4941 u86 86) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,Z5970,Z1403,Z1403⟩,⟨(R u113 Z2532 113),Z7116,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3615⟩,⟨⟨(R u79 Z748 79),(R (R Z5197 u86 86) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6194,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u38 38),Z7452,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4527 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1069,(R Z5416 u86 86),Z1069,Z1069⟩,⟨Z2154,Z6548,Z2154,Z2154⟩,(R Z3120 u108 108)⟩,⟨⟨Z366,(R Z4792 u86 86),Z366,Z366⟩,⟨Z1274,(R (R Z5802 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2364,Z6909,Z2364,Z2364⟩,Z3327⟩,⟨⟨Z605,(R Z5005 u96 96),Z605,Z605⟩,⟨Z1440,Z6026,Z1440,Z1440⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7191,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3686⟩,⟨⟨(R u15 Z768 15),Z5221,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1788 u36 36),Z6242,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2841 127),Z7637,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4176,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),Z5296,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1978,Z6292,Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z7719,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z184,Z4656,Z184,Z184⟩,⟨(R u24 Z1092 24),(R Z5607 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u44 Z2193 44),Z6660,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3220⟩,⟨⟨(R u65 Z441 65),(R Z4858 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),Z5833,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6985 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3458⟩,⟨⟨Z676,Z5043,Z676,Z676⟩,⟨Z1509,Z6088,Z1509,Z1509⟩,⟨(R u116 (R u100 Z2681 100) 116),Z7246,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,(R Z5349 u86 86),Z967,Z967⟩,⟨Z2083,(R Z6424 u104 104),Z2083,Z2083⟩,Z2997⟩,⟨⟨(R u65 Z238 65),Z4716,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1185 24),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u44 Z2255 44),Z6746,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u90 Z488 90),(R (R Z4912 u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1377,Z5874,Z1377,Z1377⟩,⟨(R u49 Z2511 49),Z7049,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560⟩,⟨⟨Z716,(R Z5144 u96 96),Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6148,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2727 113),Z7296,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1006 116),(R Z5394 u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2141,Z6492,Z2141,Z2141⟩,(R u127 Z3051 127)⟩,⟨⟨(R u15 Z309 15),Z4769,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),(R Z5752 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2343,Z6847,Z2343,Z2343⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z545 79),(R Z4948 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1413,Z5984,Z1413,Z1413⟩,⟨(R u113 Z2538 113),Z7128,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3632⟩,⟨⟨(R u79 Z752 79),(R Z5204 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6204,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2801 u86 86),Z7568,(R Z2801 u86 86),(R Z2801 u86 86)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4546 u96 96),Z141,Z141⟩,⟨(R Z1074 u86 86),(R Z5456 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2168,Z6572,Z2168,Z2168⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z400 u88 88),(R Z4797 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1317 90),(R (R Z5807 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2380,Z6916,Z2380,Z2380⟩,Z3355⟩,⟨⟨(R Z614 u108 108),(R Z5010 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1464,Z6036,Z1464,Z1464⟩,⟨(R u113 Z2575 113),(R Z7195 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3703⟩,⟨⟨(R u79 Z789 79),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6250,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2859,Z7648,Z2859,Z2859⟩,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4192 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z5307,Z917,Z917⟩,⟨Z2002,Z6310,Z2002,Z2002⟩,⟨Z2961,Z7733,Z2961,Z2961⟩⟩,⟨⟨Z188,Z4672,Z188,Z188⟩,⟨Z1096,Z5647,Z1096,Z1096⟩,⟨(R Z2236 u108 108),Z6672,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3224⟩,⟨⟨(R u65 Z450 65),(R (R Z4873 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1338 90),Z5841,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6992,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3467⟩,⟨⟨Z694,Z5051,Z694,Z694⟩,⟨Z1516,Z6104,Z1516,Z1516⟩,⟨(R u116 (R u100 Z2689 100) 116),Z7253,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4298 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z972,(R (R Z5366 u86 86) u96 96),Z972,Z972⟩,⟨Z2112,Z6448,Z2112,Z2112⟩,Z3003⟩,⟨⟨(R Z270 u38 38),Z4732,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1189 24),(R Z5729 u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6753,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R u127 Z3259 127)⟩,⟨⟨Z498,(R Z4926 u96 96),Z498,Z498⟩,⟨Z1390,Z5918,Z1390,Z1390⟩,⟨(R u49 Z2520 49),Z7067,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3578⟩,⟨⟨Z720,(R (R Z5159 u38 38) u102 102),Z720,Z720⟩,⟨(R u24 Z1617 24),Z6170,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2739 113),Z7387,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4480 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1016 116),(R Z5404 u86 86),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2145,Z6504,Z2145,Z2145⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z331 79),Z4778,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1259 u26 26),(R (R Z5793 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2349,Z6890,Z2349,Z2349⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z556 79),Z4963,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1422 90),Z5992,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2547 49),Z7159,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3639⟩,⟨⟨(R u79 Z757 79),(R Z5211 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1737 u38 38),Z6218,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7586,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z4024⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4596 u38 38) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1079 24),(R Z5461 u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2179,Z6596,Z2179,Z2179⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4810,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1321 90),(R (R Z5811 u38 38) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2390,Z6944,Z2390,Z2390⟩,Z3375⟩,⟨⟨(R u15 Z621 15),(R (R Z5025 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,Z6044,Z1478,Z1478⟩,⟨(R u49 Z2610 49),Z7217,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3729⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5264 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6260,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7688,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4232,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R (R (R Z5318 u38 38) u86 86) u102 102),Z941,Z941⟩,⟨Z2029,Z6336,Z2029,Z2029⟩,⟨Z2986,Z7755,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z206 1),Z4684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1168,(R Z5662 u96 96),Z1168,Z1168⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,(R u63 Z3247 63)⟩,⟨⟨Z472,Z4886,Z472,Z472⟩,⟨Z1343,Z5853,Z1343,Z1343⟩,⟨Z2478,Z7036,Z2478,Z2478⟩,Z3493⟩,⟨⟨Z703,(R Z5062 u96 96),Z703,Z703⟩,⟨(R u90 Z1532 90),Z6122,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z7263,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,(R (R Z5371 u86 86) u96 96),Z978,Z978⟩,⟨Z2130,Z6458,Z2130,Z2130⟩,Z3008⟩,⟨⟨Z284,Z4738,Z284,Z284⟩,⟨(R u24 Z1193 24),(R Z5735 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2300,Z6782,Z2300,Z2300⟩,Z3264⟩,⟨⟨(R u90 Z502 90),Z4933,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1399,Z5962,Z1399,Z1399⟩,⟨(R u113 Z2527 113),Z7097,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3596⟩,⟨⟨(R u79 Z744 79),(R (R Z5163 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6184,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,Z7435,Z2753,Z2753⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4502,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R Z5412 u86 86),Z1046,Z1046⟩,⟨(R u44 Z2150 44),Z6536,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u44 Z3087 44)⟩,⟨⟨(R u79 Z343 79),Z4783,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),(R (R Z5797 u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,Z6905,Z2355,Z2355⟩,Z3318⟩,⟨⟨(R u44 Z580 44),(R Z4991 u96 96),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1430,Z6008,Z1430,Z1430⟩,⟨(R u49 Z2551 49),Z7176,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3647⟩,⟨⟨(R u15 Z762 15),Z5216,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1783,Z6230,Z1783,Z1783⟩,⟨(R u63 Z2824 63),Z7604,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z4038⟩⟩,⟨⟨⟨Z173,(R (R Z4612 u38 38) u102 102),Z173,Z173⟩,⟨Z1083,(R (R Z5478 u38 38) u102 102),Z1083,Z1083⟩,⟨(R Z2183 u108 108),Z6616,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3184⟩,⟨⟨(R u1 Z415 1),(R Z4838 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1325 90),(R (R Z5816 u38 38) u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2397,Z6962,Z2397,Z2397⟩,Z3412⟩,⟨⟨(R u79 Z646 79),Z5029,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z6060,Z1496,Z1496⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7234,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5277 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1896 u38 38),(R Z6268 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),Z7697,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22642 ok22642)
