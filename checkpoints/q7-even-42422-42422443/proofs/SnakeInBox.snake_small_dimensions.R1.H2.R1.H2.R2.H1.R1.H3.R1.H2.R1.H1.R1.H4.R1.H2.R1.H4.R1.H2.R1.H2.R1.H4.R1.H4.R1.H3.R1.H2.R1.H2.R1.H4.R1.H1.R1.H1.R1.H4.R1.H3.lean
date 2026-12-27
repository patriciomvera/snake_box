import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s33708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 134153975529546) (lf 57349)) (node (lf 129204361715851) (lf 9150404794865009737744) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 9297996782744185028662) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566740) (lf 1004413779926663224) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624369291) (lf 963877532305375248) (lf 9002902928456405270596) (lf 13624369291)) (node (lf 65424633258007) (lf 1008908577555300380) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827023) (lf 8855446067257749012544) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 1062977068226936936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101165808402568) (lf 1080959579020197934) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564847) (lf 8043618178033072422952) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 1004411577682149384) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 8707610890496253411364) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274378863047984037892) (lf 1135024766928781398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832722117) (lf 927836086876094508) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091565) (lf 1004403883113906214) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424567) (lf 7748542329347709157414) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 882803388063383602) (lf 2483101701)) (node (lf 59926403915789) (lf 9298086833846011674640) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120885333) (lf 9150548930943806783542) (lf 8120885333) (lf 8120885333)) (node (lf 16712130803) (lf 891820484734795844) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 119857706909724) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 117653516222492) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 9150566958536455831630) (lf 942183) (lf 942183)) (node (lf 1153060609606975724) (lf 97865662087176) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270363) (lf 107214866645050) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 9298086847040151207976) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 1004396184787566604) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293449) (lf 134151425392676) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360903) (lf 756683904920027152) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 8855419034664868462636) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 105014769614890) (lf 16175194287) (lf 16175194287)) (node (lf 3547567) (lf 909820588183748650) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 61026049810471) (lf 783718697226534940) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439131) (lf 1116994970223018042) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943288) (lf 1004413780866187334) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 44531361898505) (lf 1008913530189774888) (lf 44531361898505) (lf 44531361898505)) (node (lf 136902151184553) (lf 1135043453861691420) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990851) (lf 1080987063388209236) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 6272631652368769122316) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 1008911876090232867) (lf 1826971) (lf 1826971)) (node (lf 14430101703) (lf 9150593959243499175976) (lf 14430101703) (lf 14430101703)) (node (lf 8255283307) (lf 122604942393356) (lf 8255283307) (lf 8255283307)) (node (lf 3490079) (lf 7748515306650433257508) (lf 3490079) (lf 3490079))) (node (node (lf 57727112224777) (lf 7600815242275805528080) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 9297996778346138517550) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323209296) (lf 13289119814) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3293515) (lf 108863999754296) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11342520455) (lf 3473791) (lf 111056043720764) (lf 11342520455)) (node (lf 16308953267) (lf 1008900880973791260) (lf 16308953267) (lf 16308953267)) (node (lf 53332555767837) (lf 9298086860234290741312) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255135803) (lf 1062960575552520266) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 981879287706239020) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026781) (lf 783718699776720936) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 9298167939321234718810) (lf 15638241477) (lf 15638241477)) (node (lf 8658067569) (lf 120955675049996) (lf 8658067569) (lf 8658067569))) (node (node (lf 1843361) (lf 117660831105108) (lf 1843361) (lf 1843361)) (node (lf 15570878600) (lf 8855256905078282829868) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930661) (lf 860288694903832612) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309867) (lf 108862791794726) (lf 3309867) (lf 3309867))) (node (node (lf 1044936279962452104) (lf 8855211853688846254096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1089990970954113218) (lf 1135002771931168814) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 15838576735) (lf 16846332147) (lf 16846332147)) (node (lf 3424597) (lf 16375513148) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548869) (lf 3162467) (lf 15838576720) (lf 548869)) (node (lf 8633859947400709554314) (lf 9297996761853464100880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839052823) (lf 8265006136212335362102) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028069) (lf 1044940129259290680) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559947) (lf 1134996725959720976) (lf 9003074065242245660740) (lf 15944059559947)) (node (lf 101717107957927) (lf 927847081589604380) (lf 101717107957927) (lf 101717107957927)) (node (lf 8657838161) (lf 9298239982621621616704) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658419804) (lf 6125057697579801018376) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 878307492667850806) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 9297996775047603634216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 105012487913480) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 765702101975515172) (lf 3162371) (lf 3162371))) (node (node (lf 15369314469) (lf 1117012567442522202) (lf 15369314469) (lf 15369314469)) (node (lf 14832722061) (lf 8855364991469339918380) (lf 14832722061) (lf 14832722061)) (node (lf 15906676909) (lf 1004413778718703654) (lf 15906676909) (lf 15906676909)) (node (lf 3359035) (lf 9003056034351061729318) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 1044932977064640562) (lf 4630814725)) (node (lf 95119232770189) (lf 1080943082922999824) (lf 95119232770189) (lf 95119232770189)) (node (lf 189122443133012) (lf 864793388674187322) (lf 189122443133012) (lf 189122443133012)) (node (lf 16577880279) (lf 107764957970500) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 136350381572124) (lf 9731956871) (lf 9731956871)) (node (lf 12416639145) (lf 136347495596060) (lf 12416639145) (lf 12416639145)) (node (lf 1892581) (lf 9298167932724164952142) (lf 1892581) (lf 1892581)) (node (lf 1153060609204256988) (lf 9127460872) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 221199) (lf 1008913531397734458) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 1080956277062533160) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 1004400582834143244) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293453) (lf 7453313358275015016484) (lf 3293453) (lf 3293453))) (node (node (lf 8486285992611741450374) (lf 864770297587531792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 9150666019036560490540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 1062972119015325738) (lf 16040911023) (lf 16040911023)) (node (lf 3260741) (lf 990885382684540970) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 8560280143281303289912) (lf 13356032135)) (node (lf 131403384971431) (lf 927833887449874460) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 9298140900131284402234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238713) (lf 990900776048754758) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10035389081661512728584) (lf 1116985074618228776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33539064487979) (lf 7084324435803647606824) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 1135039055815114836) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 91268860657676) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 1080969474624847936) (lf 1564815) (lf 1564815)) (node (lf 14430036103) (lf 9298275998224501112872) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 990868890211549196) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 8560280132286187012132) (lf 3227941) (lf 3227941))) (node (node (lf 92919941079177) (lf 8264898028930557345808) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890756686) (lf 8855301942174068244526) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 655423) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3490127) (lf 120958627840056) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384585) (lf 107215269134371) (lf 120952453726268) (lf 1384585)) (node (lf 1466533) (lf 837765192095219740) (lf 1466533) (lf 1466533)) (node (lf 15101305051) (lf 1080969471202066496) (lf 15101305051) (lf 15101305051)) (node (lf 16980598971) (lf 122609640030288) (lf 16980598971) (lf 16980598971))) (node (node (lf 1499287) (lf 1116987276527599660) (lf 1499287) (lf 1499287)) (node (lf 68723570860061) (lf 8855220874082240544808) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676901) (lf 9298276029010826690656) (lf 15906676901) (lf 15906676901)) (node (lf 8658034785) (lf 801717703512834060) (lf 8658034785) (lf 8658034785))) (node (node (lf 303139) (lf 123158389325908) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 837764094328520748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 909817291058266148) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359023) (lf 127554489745446) (lf 3359023) (lf 3359023))) (node (node (lf 58827026571307) (lf 6862972500923845558288) (lf 58827026571307) (lf 58827026571307)) (node (lf 1089990970954113218) (lf 9298122879135705120814) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 16376389748) (lf 16577880243) (lf 16577880243)) (node (lf 3277145) (lf 115461874925636) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 129756465823826) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 8043645186436697161744) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804116164807) (lf 9150512902146787754038) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 1099000916973879352) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887652990688889487364) (lf 100066497314844) (lf 9003074085033454960744) (lf 9887652990688889487364)) (node (lf 7010591510958326464662) (lf 1080969471201902620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564941984) (lf 1008919572671791182) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852565098911132447113276) (lf 8560027915313891016712) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119859250946186) (lf 1008906383028650038) (lf 119859250946186) (lf 119859250946186)) (node (lf 1153027620231119008) (lf 8265006128515753967656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 990866691188293640) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 11006345252) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 1117015863829921888) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906414733) (lf 1008900880974118956) (lf 15906414733) (lf 15906414733)) (node (lf 7584211051) (lf 1044926379995160614) (lf 7584211051) (lf 7584211051)) (node (lf 3522875) (lf 108863060230186) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 909828284765143096) (lf 4764803079)) (node (lf 95119165653132) (lf 8855401004873196158992) (lf 95119165653132) (lf 95119165653132)) (node (lf 51133398278219) (lf 9150449853951027707962) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 990899676537126980) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 819747502097350696) (lf 13892706443) (lf 13892706443)) (node (lf 12416639145) (lf 1117010363385823260) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 1008923970718318676) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 129751499767816) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 1135009371618508858) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 8265105207707556298792) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016101) (lf 882810539720867852) (lf 16712016101) (lf 16712016101)) (node (lf 3490065) (lf 8560118002699601379364) (lf 3490065) (lf 3490065))) (node (node (lf 31338833174565) (lf 1008885487810871312) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 8264961095818015064110) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 14966784056) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 107764085456946) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 107757508788284) (lf 9740061023700435124228)) (node (lf 1071961176664260750) (lf 1008898681950502940) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 9298239979323086733370) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 1062972120894373958) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720655664502898824) (lf 783720904101576748) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550600218) (lf 8043555127638289121320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 9150566962934502342742) (lf 7852630117) (lf 7852630117)) (node (lf 2023647) (lf 8117333081340843999244) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 1135012670153392192) (lf 2214830097) (lf 2214830097)) (node (lf 15637995717) (lf 8043564137036567134252) (lf 15637995717) (lf 15637995717)) (node (lf 16040943819) (lf 1062972117002059788) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 93469628776486) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402121) (lf 6420241635954756255760) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 8265069182209072152622) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 14094426194) (lf 140753663541480) (lf 140753663541480)) (node (lf 3260753) (lf 13153894460) (lf 3260753) (lf 3260753)))) (node (node (node (lf 5033517067) (lf 819744752043212816) (lf 990907372917112892) (lf 5033517067)) (node (lf 16443187365) (lf 1080959575597105180) (lf 16443187365) (lf 16443187365)) (node (lf 1826911) (lf 8265105220901695832128) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 134155384815696) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 864786796906020910) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 7084369471799921393704) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 1004393985495842824) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 990868890009960460) (lf 8657838145) (lf 8657838145))) (node (node (lf 1351843) (lf 136352529055828) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 9297996777246626889772) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 990882084351082532) (lf 16175177963) (lf 16175177963)) (node (lf 3506479) (lf 8560118003799113007142) (lf 3506479) (lf 3506479))) (node (node (lf 102816082665643) (lf 7895990169053459496976) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995625029) (lf 8855446057362144362542) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 1004413779524010034) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3440987) (lf 134153572876356) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 134155183489116) (lf 1335435)) (node (lf 59927477723179) (lf 9298023783451228373008) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553951382) (lf 1116992771199762486) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 122610311200828) (lf 8121147479) (lf 8121147479))) (node (node (lf 11611021453) (lf 113260637044764) (lf 11611021453) (lf 11611021453)) (node (lf 9076653868811560468630) (lf 981897974504865820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 8265105228598277226574) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 7231871349203642138632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020239958042) (lf 864793393975787578) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 565315) (lf 8043708250025619996712) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 1062972116733624328) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178761) (lf 11006509092) (lf 3178761) (lf 3178761))) (node (node (lf 96218610196615) (lf 1117024657037197347) (lf 96218610196615) (lf 96218610196615)) (node (lf 129755929673868) (lf 8265105209906579554348) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449731119) (lf 14966669354) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 129753781469226) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3228021) (lf 1044936275599523896) (lf 9597689991)) (node (lf 1062944631225090188) (lf 9298167898639304491024) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 104576584825608357357961242) (lf 9298086856935755857978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131113) (lf 1098986074036666436) (lf 8121131113) (lf 8121131113))) (node (node (lf 7600842263877932630150) (lf 927833893154439208) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515689) (lf 1080987063388209180) (lf 1515689) (lf 1515689)) (node (lf 1892515) (lf 1008926169741606996) (lf 1892515) (lf 1892515)) (node (lf 974943) (lf 990866690986704904) (lf 974943) (lf 974943))) (node (node (lf 1826977) (lf 107215269298240) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854511682) (lf 8265123222106065813544) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145129) (lf 909832137485139980) (lf 16175145129) (lf 16175145129)) (node (lf 3391773) (lf 909817289648865316) (lf 3391773) (lf 3391773))) (node (node (lf 57728185999399) (lf 6346436645261274316816) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 8043618181331607306286) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991999184976) (lf 1826876) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3342663) (lf 129754318340146) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9731907719) (lf 3359103) (lf 1098986069003108412) (lf 9731907719)) (node (lf 63225878470707) (lf 864785690750451740) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718605909) (lf 8043708263219759530048) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 1004418179181199434) (lf 2056315) (lf 2056315))) (node (node (lf 87970662154376) (lf 878307491996762156) (lf 87970662154376) (lf 87970662154376)) (node (lf 1126004372998078618) (lf 9297933724652820332584) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564517) (lf 9298167937122211463254) (lf 7852564517) (lf 7852564517)) (node (lf 1827007) (lf 107761535320076) (lf 1827007) (lf 1827007))) (node (node (lf 6509830161) (lf 1008919577168183374) (lf 6509830161) (lf 6509830161)) (node (lf 15570878660) (lf 6863008545114027376684) (lf 15570878660) (lf 15570878660)) (node (lf 15772246187) (lf 1004396186398179364) (lf 15772246187) (lf 15772246187)) (node (lf 3424553) (lf 97867675353126) (lf 3424553) (lf 3424553))) (node (node (lf 1044936279962468516) (lf 774698306382430224) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438020456222141603906) (lf 981880382318870574) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 15570821224) (lf 7852679219) (lf 7852679219)) (node (lf 3195219) (lf 14093533244) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13624254603) (lf 864770297789153296) (lf 1062970465587003452) (lf 13624254603)) (node (lf 1499191) (lf 1116992771199516700) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 8265123235300205346880) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 1099000918718709842) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319049) (lf 1008901980485435427) (lf 1319049) (lf 1319049)) (node (lf 516143) (lf 8855256902879259574312) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 860285394489851912) (lf 7047274535) (lf 7047274535)) (node (lf 17249050817) (lf 6789149506826970382372) (lf 17249050817) (lf 17249050817))) (node (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 15772246155) (lf 8265006130714777223212) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 1099000915631702052) (lf 15906726061) (lf 15906726061)) (node (lf 3227955) (lf 990883183661121574) (lf 3227955) (lf 3227955))) (node (node (lf 129205167038635) (lf 9297942718657935556624) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852499029) (lf 9298239972726016966702) (lf 7852499029) (lf 7852499029)) (node (lf 13724936103172250681444) (lf 1062972119552196658) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3277149) (lf 134153707094086) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 14093533264) (lf 90117)) (node (lf 129205167022219) (lf 7084387473004291375120) (lf 129205167022219) (lf 129205167022219)) (node (lf 5839151175) (lf 7600923349557583544374) (lf 5839151175) (lf 5839151175)) (node (lf 139104933028083) (lf 945860937456959544) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 1008895936393117712) (lf 8117513256112264724548) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 1080966172666970140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 9150593972437638709312) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 1062977062656868447) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 1135002774548742190) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8264979106917989695528) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 909832137216704520) (lf 16577798375) (lf 16577798375)) (node (lf 17248952513) (lf 9002758795676143108132) (lf 17248952513) (lf 17248952513))) (node (node (lf 10773348921001831055364) (lf 1008926174237950042) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906463941) (lf 7896134299634698403884) (lf 15906463941) (lf 15906463941)) (node (lf 16175177901) (lf 91265840939046) (lf 16175177901) (lf 16175177901)) (node (lf 3178809) (lf 8707773021182350671910) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 97861904072754) (lf 4630585349)) (node (lf 59927477723149) (lf 963849490866536464) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120967255) (lf 9150593966940080570422) (lf 8120967255) (lf 8120967255)) (node (lf 16712130791) (lf 1004411581708681284) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723147) (lf 123156241842204) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023593) (lf 119852807913500) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 9298140911126400680014) (lf 942187) (lf 942187)) (node (lf 1153060609606975708) (lf 101164197019656) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270351) (lf 963877535123947578) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 963862685006069800) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 12818939916) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 828752495416639524) (lf 3326217) (lf 3326217))) (node (node (lf 127005875364007) (lf 774698303697944592) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 8855446056262632734764) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 1004418177033715754) (lf 16040943823) (lf 16040943823)) (node (lf 3178821) (lf 93463857561642) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 9002893914660080746552) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 819747494782369820) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733373595) (lf 1135009369000935482) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 108864469598278) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44531361882121) (lf 1080956280485314600) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711688377) (lf 6420241649148895789096) (lf 16711688377) (lf 16711688377)) (node (lf 1990819) (lf 1117015860944044116) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 90169349013516) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 1008911880586788928) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 9298167911833444024360) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 945860934504169484) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 8707745998485074772004) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999369) (lf 756683907872915472) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412305) (lf 864786791604420654) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132188991568) (lf 14966898758) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3342667) (lf 111063023042616) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11342585993) (lf 3506559) (lf 1044946171204288572) (lf 11342585993)) (node (lf 16308986035) (lf 1080958476085461020) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057693) (lf 963875879145603136) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599027) (lf 1062972121162809418) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 1008900885470511148) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 7895990182247599030312) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241445) (lf 9298276025712291807322) (lf 15638241445) (lf 15638241445)) (node (lf 8658067553) (lf 127552744914956) (lf 8658067553) (lf 8658067553))) (node (node (lf 12953329809) (lf 119857706909780) (lf 12953329809) (lf 12953329809)) (node (lf 15570862216) (lf 9150404810258172526636) (lf 15570862216) (lf 15570862216)) (node (lf 68727060930605) (lf 1004403882979688484) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375405) (lf 111061815083046) (lf 3375405) (lf 3375405))) (node (node (lf 1400875) (lf 9150359758868735950864) (lf 1400875) (lf 1400875)) (node (lf 119861130453186) (lf 8043744282121173909550) (lf 119861130453186) (lf 119861130453186)) (node (lf 16443662547) (lf 15839518828) (lf 16443662547) (lf 16443662547)) (node (lf 3178841) (lf 108864805060676) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 90119) (lf 3195235) (lf 16375513168) (lf 90119)) (node (lf 8633913990596238000266) (lf 7600923328666862616592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7986667543) (lf 8855301946572114755638) (lf 7986667543) (lf 7986667543)) (node (lf 16980582645) (lf 1044936275599810616) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944059559941) (lf 92369915805724) (lf 990902974870585418) (lf 15944059559941)) (node (lf 101717107859607) (lf 105558753935388) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095471648) (lf 9298276011418640646208) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658419772) (lf 90169080578056) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 927841589735833654) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 7600923341861002149928) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 122604673957896) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 8117333094534983532580) (lf 3187075) (lf 3187075))) (node (node (lf 15369347237) (lf 1135026963804553306) (lf 15369347237) (lf 15369347237)) (node (lf 15906463885) (lf 9150512896649229615148) (lf 15906463885) (lf 15906463885)) (node (lf 16980484269) (lf 122606687223846) (lf 16980484269) (lf 16980484269)) (node (lf 3391803) (lf 101166478721066) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3375473) (lf 990889780731052082) (lf 1105927)) (node (lf 130303739125925) (lf 1116971880478834704) (lf 130303739125925) (lf 130303739125925)) (node (lf 189124053745748) (lf 7896071256936496496698) (lf 189124053745748) (lf 189124053745748)) (node (lf 16577880247) (lf 122608700489796) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 136352529055772) (lf 11745239183) (lf 11745239183)) (node (lf 1515703) (lf 138546787287068) (lf 1515703) (lf 1515703)) (node (lf 1925349) (lf 9150666037728258162766) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 115457848393736) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 1080966176089964602) (lf 778267) (lf 778267)) (node (lf 1459221260487139394) (lf 1116985074618368040) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257833) (lf 860288693293219852) (lf 15638257833) (lf 15638257833)) (node (lf 3326221) (lf 828752496758816804) (lf 3326221) (lf 3326221))) (node (node (lf 8486322021408760414342) (lf 927820693310242832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 9298239971626505338924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 12819251250) (lf 16040714415) (lf 16040714415)) (node (lf 3293509) (lf 8707854088174666743850) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 8707908139066776682552) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 92364614205468) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 8855446063959214129210) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 1004423676470984774) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10035389081661512712200) (lf 1134999473395925027) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 32439015923739) (lf 7600833269868454576168) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 1135043453861691476) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 747674507984289804) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 1080971125838446656) (lf 1826959) (lf 1826959)) (node (lf 15503777927) (lf 7084333445201925619756) (lf 15503777927) (lf 15503777927)) (node (lf 16846266603) (lf 1004423672578670604) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 8707854084876131860516) (lf 3260709) (lf 3260709))) (node (node (lf 128104447402149) (lf 8855193839290336739344) (lf 128104447402149) (lf 128104447402149)) (node (lf 1513262256791076880) (lf 9150449847353957941294) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153054011731837160) (lf 1564752) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3539279) (lf 127555697705016) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1138699) (lf 89619861569552) (lf 127550328799292) (lf 1138699)) (node (lf 16443138213) (lf 95663149137948) (lf 16443138213) (lf 16443138213)) (node (lf 16980353243) (lf 1116998268757901376) (lf 16980353243) (lf 16980353243)) (node (lf 16846315739) (lf 122610311200848) (lf 16846315739) (lf 16846315739))) (node (node (lf 1761431) (lf 1116999921515298860) (lf 1761431) (lf 1761431)) (node (lf 35738221912093) (lf 9150368779262130241576) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547845) (lf 9298276037806919712880) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 7305739392490930634764) (lf 8658034753) (lf 8658034753))) (node (node (lf 319523) (lf 131948912214051) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 8264979109117012951084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 1004413778584485924) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408175) (lf 129753513033766) (lf 3408175) (lf 3408175))) (node (node (lf 58827831894059) (lf 7084333429808762830864) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241820755) (lf 8265123225404600696878) (lf 6241820755) (lf 6241820755)) (node (lf 16846315731) (lf 860288695843356722) (lf 16846315731) (lf 16846315731)) (node (lf 3293529) (lf 120959433146436) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138823) (lf 3424615) (lf 134154512400466) (lf 1138823)) (node (lf 24741897609229) (lf 8265006115321614434320) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211661586583) (lf 981884780365381686) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 107758515421244) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997285959254020) (lf 102265520603164) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653869361651925158) (lf 1116998268757737500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 1080977167783460942) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792886373586534460) (lf 9002749773083725561864) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 1008913531129298998) (lf 51131384569869) (lf 51131384569869)) (node (lf 140750441922720) (lf 8855301938875533361192) (lf 140750441922720) (lf 140750441922720)) (node (lf 9076870068535266164902) (lf 1004423672310235144) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 107763145932836) (lf 3293443) (lf 3293443))) (node (node (lf 56628540153895) (lf 1117015865977405536) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906611341) (lf 1080958476085788716) (lf 15906611341) (lf 15906611341)) (node (lf 7584211047) (lf 1062972118746890278) (lf 7584211047) (lf 7584211047)) (node (lf 3350935) (lf 11409162282) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3539313) (lf 101160438956088) (lf 2617434119)) (node (lf 129753983303844) (lf 9150548910053085855760) (lf 129753983303844) (lf 129753983303844)) (node (lf 67626206978123) (lf 9298023806540972556346) (lf 67626206978123) (lf 67626206978123)) (node (lf 9150697582724241866934) (lf 1004423676336767044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 837761900606865448) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 1008926169741606940) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 1080981565829988436) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 134149546344456) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 927847087293972544) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 8855401018067335692328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899561) (lf 1004410478438940684) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522833) (lf 8707691955289546227748) (lf 3522833) (lf 3522833))) (node (node (lf 22542605918217) (lf 1080943082922541072) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 8855256906177794457646) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 516156) (lf 62129856946257) (lf 62129856946257)) (node (lf 3227975) (lf 11946033202) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188972292462395396) (lf 3441021) (lf 945863679390810172) (lf 1188972292462395396)) (node (lf 1071961176664227982) (lf 1080956277062172700) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555817045) (lf 9298276008120105762874) (lf 53332555817045) (lf 53332555817045)) (node (lf 1121531563521933496) (lf 1099000917913403462) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 79724123619464) (lf 819749701120606252) (lf 79724123619464) (lf 79724123619464)) (node (lf 102816351084699) (lf 8264916056523206393896) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 9298140915524447191126) (lf 7315693637) (lf 7315693637)) (node (lf 2023615) (lf 97865930522636) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 1135014321366990912) (lf 4362346525) (lf 4362346525)) (node (lf 13356277897) (lf 8264925065921484406828) (lf 13356277897) (lf 13356277897)) (node (lf 16040943787) (lf 1098983321835044876) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 765703200144965670) (lf 3211559) (lf 3211559))) (node (node (lf 128104447385737) (lf 6715389541134645952528) (lf 128104447385737) (lf 128104447385737)) (node (lf 63228026216531) (lf 8855364992568851546158) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663525096) (lf 14966997074) (lf 140753663525096) (lf 140753663525096)) (node (lf 3293521) (lf 13288128572) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9597722763) (lf 837759150552727568) (lf 1044950569250865212) (lf 9597722763)) (node (lf 2007225) (lf 1116988373152940060) (lf 2007225) (lf 2007225)) (node (lf 794719) (lf 8855401031261475225664) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 1004423677276291154) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237129) (lf 878307492130979886) (lf 1237129) (lf 1237129)) (node (lf 532543) (lf 7600878305864728363048) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 860280996443275272) (lf 7449944167) (lf 7449944167)) (node (lf 17249050873) (lf 1044912086343712780) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368227) (lf 138551552344148) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 7600923344060025405484) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 1004423674189283364) (lf 132507057873069) (lf 132507057873069)) (node (lf 3522863) (lf 882796790993616934) (lf 3522863) (lf 3522863))) (node (node (lf 96218878664843) (lf 8264925050528321617936) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045651) (lf 9150593962542034059310) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 122607492530226) (lf 2007157) (lf 2007157)) (node (lf 3473755) (lf 13288210502) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 129757942218856) (lf 1597579)) (node (lf 59926403964941) (lf 927820693713305616) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108007568553853078) (lf 1135007169977679926) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 129757338239036) (lf 8121147447) (lf 8121147447))) (node (node (lf 94567664820362) (lf 10939432988) (lf 94567664820362) (lf 94567664820362)) (node (lf 1515577) (lf 1008919572671741980) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 8855401038958056620110) (lf 942181) (lf 942181)) (node (lf 141304224653533) (lf 8560036922513145774088) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 878307492936286266) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 8265069178910537269288) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 1004392886252634124) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211529) (lf 120957285662756) (lf 3211529) (lf 3211529))) (node (node (lf 127005338443943) (lf 1117024662070427760) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137682572) (lf 8855401020266358947884) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194347) (lf 860288695306485802) (lf 16175194347) (lf 16175194347)) (node (lf 3473729) (lf 134151828045866) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 1062950674377441336) (lf 10134560903)) (node (lf 129753983254668) (lf 9150666003643397701648) (lf 129753983254668) (lf 129753983254668)) (node (lf 104576584825608357357895706) (lf 981886979388637242) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 1099000917779185732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 963877533915988008) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 1117015860944044060) (lf 16711622825) (lf 16711622825)) (node (lf 1990891) (lf 1080983764853276756) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 9002956938666584981512) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 963877535526600768) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 8855419032465845207080) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016041) (lf 909804096918732812) (lf 16712016041) (lf 16712016041)) (node (lf 3490077) (lf 90165322678308) (lf 3490077) (lf 3490077))) (node (node (lf 57727112241161) (lf 6420223621556246741008) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 8264979110216524578862) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 13154902084) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162443) (lf 134152364916786) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907719) (lf 3383707) (lf 108857020432444) (lf 9731907719)) (node (lf 11289920813158002606098) (lf 927836086473162780) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398294557) (lf 8265069192104676802624) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 990902975072010314) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570224147) (lf 107213927120940) (lf 5570224147) (lf 5570224147)) (node (lf 1126004372998013082) (lf 6715398561528040243240) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778560549) (lf 9298276023513268551766) (lf 6778560549) (lf 6778560549)) (node (lf 9445859000902036996286) (lf 111060070252556) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6510092321) (lf 1008919579315667022) (lf 6510092321) (lf 6510092321)) (node (lf 13289160840) (lf 7084369473998944649260) (lf 13289160840) (lf 13289160840)) (node (lf 9224444023324234301610) (lf 12819136548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 101166210285606) (lf 3162411) (lf 3162411))) (node (node (lf 1044928033423917192) (lf 7895981161854204739600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438002440724053245970) (lf 1008901980485746734) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 15570108511) (lf 7986896947) (lf 7986896947)) (node (lf 3277139) (lf 14764703804) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476787339) (lf 878307490117713936) (lf 1098999263142838332) (lf 11476787339)) (node (lf 31339772796967) (lf 864793387331960860) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 8855419045659984740416) (lf 1843423) (lf 1843423)) (node (lf 68727732084829) (lf 1044956066809110620) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1515681) (lf 1008901984982138926) (lf 1515681) (lf 1515681)) (node (lf 1581247) (lf 9150404808059149271080) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 105012487749640) (lf 7986798631) (lf 7986798631)) (node (lf 17249018097) (lf 747687702123823140) (lf 17249018097) (lf 17249018097))) (node (node (lf 24741763391493) (lf 1080981569252753494) (lf 24741763391493) (lf 24741763391493)) (node (lf 129207314800843) (lf 8855301941074556616748) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 12819152934) (lf 16175177957) (lf 16175177957)) (node (lf 3277107) (lf 1044926379994873894) (lf 3277107) (lf 3277107))) (node (node (lf 129204227498123) (lf 6863008529720864587792) (lf 129204227498123) (lf 129204227498123)) (node (lf 7852433477) (lf 9298276001523035996206) (lf 7852433477) (lf 7852433477)) (node (lf 13724936103172250681428) (lf 105015708975160) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3318163) (lf 13556645962) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 14764703824) (lf 155653)) (node (lf 6862972516324592599178) (lf 837748701165731856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151127) (lf 864791189650931766) (lf 5839151127) (lf 5839151127)) (node (lf 16712114419) (lf 1004418177973239864) (lf 16712114419) (lf 16712114419))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 9002956971651933814852) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 1116994970222805020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321745) (lf 9298167925027583557696) (lf 6510321745) (lf 6510321745)) (node (lf 68727329235005) (lf 1099008066416705644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 3959660571) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 8855274917277769089064) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 909801897895477256) (lf 15638257863) (lf 15638257863)) (node (lf 17248821441) (lf 93469494558756) (lf 17248821441) (lf 17248821441))) (node (node (lf 10773348923200854310916) (lf 1008926176385433690) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713357) (lf 8043708252224643252268) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 1004410480183771174) (lf 16980484325) (lf 16980484325)) (node (lf 3211577) (lf 9002956955159259398182) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3260781) (lf 945853783786094642) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 981863889644453904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8120967253) (lf 9298276005921082507318) (lf 8120967253) (lf 8120967253)) (node (lf 16712130775) (lf 909834889686761540) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 123158389325852) (lf 5301985295) (lf 5301985295)) (node (lf 1405189058262908968) (lf 123151745450012) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 876611) (lf 8855446074954330406990) (lf 876611) (lf 876611)) (node (lf 1153060609606910172) (lf 9127297032) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778273) (lf 981886984287633466) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 981877083783987240) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 9396019212) (lf 16175145191) (lf 16175145191)) (node (lf 3178765) (lf 7231952429390097743908) (lf 3178765) (lf 3178765))) (node (node (lf 6715398561535624495238) (lf 783705503086903312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028331806795) (lf 9150593961442522431532) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 1004423674591936554) (lf 16040943791) (lf 16040943791)) (node (lf 3195205) (lf 990885382684377130) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 8117513249515194957880) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 837761893560287260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410684874907) (lf 8265105217603160948794) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 122608834707526) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10035172900632860393480) (lf 1116985074618007587) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622825) (lf 6715389554328785485864) (lf 16711622825) (lf 16711622825)) (node (lf 8929278100447367282850) (lf 1135030259721961556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 738667308729532428) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 1008911876090257472) (lf 1564823) (lf 1564823)) (node (lf 13893165191) (lf 9150666016837537234984) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 945832893937762316) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 9002893903664964468772) (lf 3178789) (lf 3178789))) (node (node (lf 10920940896786378440740) (lf 7895963147455695224848) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 62127843434513) (lf 7896071250339426730030) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107241) (lf 13557555274) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359055) (lf 12348686392) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1187977) (lf 3539327) (lf 1062960569982206012) (lf 1187977)) (node (lf 1089973376620322978) (lf 1116987273641295900) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718556701) (lf 981890277923520576) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 1099000918181838922) (lf 16980599019) (lf 16980599019))) (node (node (lf 10256777044238822162438) (lf 1008913530458210348) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33539064438813) (lf 8043564134837543878696) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 9150666047623862812768) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 129751768203276) (lf 8658067521) (lf 8658067521))) (node (node (lf 15100813457) (lf 119859854393428) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 7084387488397454164012) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 1004410480049553444) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391789) (lf 11140726822) (lf 3391789) (lf 3391789))) (node (node (lf 32438747504683) (lf 9297933711458680799248) (lf 32438747504683) (lf 32438747504683)) (node (lf 133055269986498) (lf 8265105211006091182126) (lf 133055269986498) (lf 133055269986498)) (node (lf 16443662515) (lf 16376127604) (lf 16443662515) (lf 16443662515)) (node (lf 3211609) (lf 111063828348996) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155655) (lf 3228003) (lf 120960372670546) (lf 155655)) (node (lf 8633913991695749628042) (lf 864770298930003984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426781003799) (lf 9150449851752004452406) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712114405) (lf 1062972119954849848) (lf 16712114405) (lf 16712114405))) (node (node (lf 24740957921293) (lf 94568939094044) (lf 990907372917112912) (lf 24740957921293)) (node (lf 135802102669479) (lf 963875879145439260) (lf 135802102669479) (lf 135802102669479)) (node (lf 140752589668572) (lf 963883575726997582) (lf 140752589668572) (lf 140752589668572)) (node (lf 114852675792889672658288700) (lf 6789140484234552836104) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 864783493069537320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 945830694914506760) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 97867541135396) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284316102818) (lf 1080987066810892384) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15906611397) (lf 9298086849239174463532) (lf 15906611397) (lf 15906611397)) (node (lf 9298240007368016167084) (lf 1004418176765280294) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473723) (lf 11408998442) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 882806686598266936) (lf 1006706695)) (node (lf 130303739125901) (lf 1134986279256752144) (lf 130303739125901) (lf 130303739125901)) (node (lf 189124053827668) (lf 8265006138411358617658) (lf 189124053827668) (lf 189124053827668)) (node (lf 16577781975) (lf 945863680263340100) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 138549404860444) (lf 13892722831) (lf 13892722831)) (node (lf 16711622839) (lf 981902372551442460) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 9298239990318203011150) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 120955406614536) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 1116994973108994106) (lf 188431) (lf 188431)) (node (lf 1459212463387459588) (lf 1134999473396285480) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803301) (lf 1004403881369075724) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375377) (lf 7748461263454904713252) (lf 3375377) (lf 3375377))) (node (node (lf 8486322024707295297670) (lf 79170474573840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644899552838074382) (lf 9298276000423524368428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855513644349823500462) (lf 14966734898) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342661) (lf 101167015591986) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 3375485) (lf 9003074058645175894072) (lf 1122313)) (node (lf 855780147877691534) (lf 963862685005709340) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029609626) (lf 9150593969139103825978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284712) (lf 1044943972181205062) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88520417976457) (lf 1134999476013858856) (lf 88520417976457) (lf 88520417976457)) (node (lf 67623924949035) (lf 774711500521963560) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 8265123247394833252438) (lf 7047258181) (lf 7047258181)) (node (lf 2056383) (lf 93467883945996) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 1116998271643877440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 7600842279266732589100) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 1044912086343999500) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 9003056033251550101540) (lf 3309861) (lf 3309861))) (node (node (lf 101716168335497) (lf 9150341744470226436112) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513271052884099088) (lf 9298023799943902789678) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507124990184) (lf 778320) (lf 132507124990184) (lf 132507124990184)) (node (lf 3211601) (lf 129754720993336) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2885787659) (lf 756694357259911184) (lf 129749620490300) (lf 2885787659)) (node (lf 2007219) (lf 963865983540641820) (lf 2007219) (lf 2007219)) (node (lf 16980386013) (lf 1135012667535818816) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 129755190755408) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 1135001675037114412) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311917) (lf 9297942731852075089960) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547813) (lf 120959097626716) (lf 16443547813) (lf 16443547813)) (node (lf 8657969249) (lf 7748461250260765179916) (lf 8657969249) (lf 8657969249))) (node (node (lf 352291) (lf 131948912214083) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 8855274919476792344620) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 122606553006116) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3440943) (lf 134151559610406) (lf 3440943) (lf 3440943))) (node (node (lf 90068884478223274941366282) (lf 7600842263873569800208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933445) (lf 8855419035764380090414) (lf 5704933445) (lf 5704933445)) (node (lf 16846315699) (lf 1004410480989077554) (lf 16846315699) (lf 16846315699)) (node (lf 3359067) (lf 127556503011396) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 127558113624156) (lf 1335431)) (node (lf 59926403964965) (lf 8855301925681393827856) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108007568553951430) (lf 1008906378532257846) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147507) (lf 122608700391484) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940491) (lf 105564055535644) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651925142) (lf 1135012667535654940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668512) (lf 1117005965339295822) (lf 140752589668512) (lf 140752589668512)) (node (lf 139105067245805) (lf 91268592222216) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478020867438799962124) (lf 1080963977066709046) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1153027620231119008) (lf 9150449844055423057960) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 1044909887320743944) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 108862657576996) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 1135030262339436640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129757137682628) (lf 1116987273641623596) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584211023) (lf 1099000915765919782) (lf 7584211023) (lf 7584211023)) (node (lf 3375425) (lf 120957688315946) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3178869) (lf 945857082320977976) (lf 4764917767)) (node (lf 1062944631225090188) (lf 8265123208911926280208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398212635) (lf 8265069188806141919290) (lf 51133398212635) (lf 51133398212635)) (node (lf 2039929) (lf 1044942872669577284) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 864783498371137576) (lf 13892706439) (lf 13892706439)) (node (lf 1581241) (lf 1117012562409111580) (lf 1581241) (lf 1581241)) (node (lf 1990887) (lf 1117010363385823316) (lf 1990887) (lf 1990887)) (node (lf 1007711) (lf 8117396129536604045320) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 927848738507571264) (lf 1319055) (lf 1319055)) (node (lf 1876165) (lf 9150548923247225389096) (lf 1876165) (lf 1876165)) (node (lf 15638241449) (lf 891817738975625228) (lf 15638241449) (lf 15638241449)) (node (lf 3227927) (lf 9002839860469435924516) (lf 3227927) (lf 3227927))) (node (node (lf 57727112241189) (lf 1116971880478375952) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532684431) (lf 7084387489496965791790) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186217) (lf 1564732) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260743) (lf 115460666966066) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188972292932182022) (lf 3506557) (lf 990899676335603772) (lf 1188972292932182022)) (node (lf 8781505959233624260750) (lf 1116985074618007580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 927847081992372288) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315186360) (lf 111063492853834) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87970662170764) (lf 837764099630121004) (lf 87970662170764) (lf 87970662170764)) (node (lf 855786745484361882) (lf 8855211866882985787432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693605) (lf 8855446079352376918102) (lf 7315693605) (lf 7315693605)) (node (lf 1958111) (lf 101164465455116) (lf 1958111) (lf 1958111))) (node (node (lf 6509830173) (lf 963883583041880142) (lf 6509830173) (lf 6509830173)) (node (lf 15637995657) (lf 9150368781461153497132) (lf 15637995657) (lf 15637995657)) (node (lf 16846250187) (lf 1099000914021089292) (lf 16846250187) (lf 16846250187)) (node (lf 3227943) (lf 7453250308979743342630) (lf 3227943) (lf 3227943))) (node (node (lf 128105521160329) (lf 7084324422609508073488) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033618214931) (lf 9150512897748741242926) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 14765514844) (lf 1990771) (lf 1990771)) (node (lf 3342673) (lf 13556596796) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10403029131) (lf 864770297587589136) (lf 1098993765584617532) (lf 10403029131)) (node (lf 2007205) (lf 864791188308672540) (lf 2007205) (lf 2007205)) (node (lf 778331) (lf 9150548936441364922432) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 1044950569250971730) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1515671) (lf 95668451049518) (lf 1515671) (lf 1515671)) (node (lf 516155) (lf 819747496795750440) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 12818907144) (lf 7986815079) (lf 7986815079)) (node (lf 17249050865) (lf 1062926485121630220) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400995) (lf 981902379597906006) (lf 1400995) (lf 1400995)) (node (lf 15772377291) (lf 864785692092792876) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 1044940127917113380) (lf 16980484331) (lf 16980484331)) (node (lf 3162419) (lf 909818389160493094) (lf 3162419) (lf 3162419))) (node (node (lf 129204361732267) (lf 8855220860888101011472) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158341) (lf 9298167915131978907694) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 1004418177570586674) (lf 68727597867093) (lf 68727597867093)) (node (lf 3490139) (lf 120959567364166) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 106663500660870) (lf 3342697) (lf 134155988795496) (lf 106663500660870)) (node (lf 33538124849165) (lf 7896134284241535614992) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798001593970114710) (lf 8043744286519220420662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 134155384815676) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 13086916636) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 1080977167783411740) (lf 35737953558569) (lf 35737953558569)) (node (lf 827459) (lf 9150548944137946316878) (lf 827459) (lf 827459)) (node (lf 139104664527069) (lf 9002758780282980319240) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164998020038606860) (lf 927843788759089210) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614467) (lf 8855364989270316662824) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 1004393985764278284) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227913) (lf 127554355527716) (lf 3227913) (lf 3227913))) (node (node (lf 100616656707719) (lf 1135039058432458864) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062970471896088716) (lf 9150548925446248644652) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194343) (lf 1004410480452206634) (lf 16175194343) (lf 16175194343)) (node (lf 3506497) (lf 801734196187250730) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 1098979471933276216) (lf 11208302727)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 1008908577555513402) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121131065) (lf 909835989198389318) (lf 8121131065) (lf 8121131065))) (node (node (lf 9346855575561) (lf 981877088682983464) (lf 9346855575561) (lf 9346855575561)) (node (lf 2039993) (lf 1135030259721961500) (lf 2039993) (lf 2039993)) (node (lf 1925315) (lf 1117012562409111636) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 8560280116893024223240) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 981890282822516800) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 9150566937645734903848) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579048063144) (lf 1004413776973873164) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522845) (lf 990882084149493796) (lf 3522845) (lf 3522845))) (node (node (lf 31338833158153) (lf 6715371526736136437776) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998018190) (lf 8855274920576303972398) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577312605488510992464) (lf 13154115652) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3195211) (lf 12348522552) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11342520455) (lf 3408255) (lf 1044943972181000252) (lf 11342520455)) (node (lf 11289920815357025861650) (lf 94563637493788) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605853) (lf 8855365002464456196160) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 1004423676739420234) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 963864889196724268) (lf 5570453523) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 6862972514117985091624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 8855446081551400173658) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 9395896332) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 1080977171206242382) (lf 1319057) (lf 1319057)) (node (lf 127556637982856) (lf 819749695819005996) (lf 127556637982856) (lf 127556637982856)) (node (lf 1941613) (lf 14966620196) (lf 1941613) (lf 1941613)) (node (lf 3244331) (lf 11140562982) (lf 3244331) (lf 3244331))) (node (node (lf 8560118005452542083208) (lf 8043555114444149587984) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 102158438020455122562727954) (lf 1080959575597416494) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 15571083368) (lf 7718199347) (lf 7718199347)) (node (lf 3293523) (lf 15570108476) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624270987) (lf 927831143100301328) (lf 1062977062656868412) (lf 13624270987)) (node (lf 30239992635415) (lf 927843783054671900) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 9150566950839874437184) (lf 1827035) (lf 1827035)) (node (lf 68727732019261) (lf 1062972122370768988) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1515657) (lf 1008901980485607470) (lf 1515657) (lf 1515657)) (node (lf 1564859) (lf 9297978760649094119464) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 882810539452432392) (lf 6912794663) (lf 6912794663)) (node (lf 17249018081) (lf 7453232293481722200100) (lf 17249018081) (lf 17249018081))) (node (node (lf 10773096719422698307588) (lf 1080981571400237142) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314768011) (lf 9150449846254446313516) (lf 129207314768011) (lf 129207314768011)) (node (lf 132507057823917) (lf 14966636582) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309875) (lf 1062940778772791334) (lf 3309875) (lf 3309875))) (node (node (lf 102816082649227) (lf 7084369458605781860368) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045637) (lf 8855274924974350483510) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 1004410481391730744) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3375457) (lf 127556905664586) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 15570108496) (lf 286725)) (node (lf 8633913991695816810658) (lf 8264979093723850162192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7986667591) (lf 7896071254737473241142) (lf 7986667591) (lf 7986667591)) (node (lf 16980549875) (lf 1004423675531460664) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155085) (lf 1080953530431176720) (lf 9003002007648207601732) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 1135009369000722460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8657838173) (lf 9150666030031676768320) (lf 8657838173) (lf 8657838173)) (node (lf 68726792364093) (lf 76974940848136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 864791194952532022) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 9150422822457658785832) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 1004413776705437704) (lf 15638257831) (lf 15638257831)) (node (lf 9482761497348356702400) (lf 765702100633337892) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 11611218085) (lf 1080983768276009050) (lf 11611218085) (lf 11611218085)) (node (lf 15906611403) (lf 8265069181109560524844) (lf 15906611403) (lf 15906611403)) (node (lf 139104127590573) (lf 1004411579695415334) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309881) (lf 8707854085975643488294) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 990889780730888242) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 1008885487811330064) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1549304248956272724) (lf 7600923351756606799930) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16712130743) (lf 1004413780731969604) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 131952334995484) (lf 9731956875) (lf 9731956875)) (node (lf 12953526455) (lf 131948912214044) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 9150593980134220103758) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703836) (lf 107761266884616) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 221207) (lf 1008908582051905594) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 1008898681950863400) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 14966423564) (lf 16712016103) (lf 16712016103)) (node (lf 3244301) (lf 7305739405685070168100) (lf 3244301) (lf 3244301))) (node (node (lf 8486322024707362447522) (lf 837748699420655632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100948774286038799349235726) (lf 9298167914032467279916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 1062954526829281322) (lf 16040911055) (lf 16040911055)) (node (lf 3227973) (lf 1062942977796046890) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 9002956965054864048184) (lf 13355901063)) (node (lf 96218744414351) (lf 864783491727163420) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 9150548933142830039098) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 1004418178912763974) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10035389081661512728588) (lf 1116985077504344104) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1531963) (lf 6862963506918730334248) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1117024657037197396) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 8117306059743079727116) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 1008913531800387648) (lf 1826967) (lf 1826967)) (node (lf 15503909063) (lf 9298239969427482083368) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 1004418175020449804) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 9002956954059747770404) (lf 3195173) (lf 3195173))) (node (node (lf 10920940896786378440712) (lf 8043537100045640073232) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62128917192721) (lf 8265006131814288850990) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 14966931530) (lf 141303419347177) (lf 141303419347177)) (node (lf 3457359) (lf 115461069619256) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11342585993) (lf 92369916026920) (lf 115454224498748) (lf 11342585993)) (node (lf 1515699) (lf 1135001672419213340) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 1008911876090396736) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599003) (lf 115461539381328) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237127) (lf 1080958479508570156) (lf 1237127) (lf 1237127)) (node (lf 68723570860077) (lf 8264925063722461151272) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 9298240000213807661152) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 134149814779916) (lf 8658034801) (lf 8658034801))) (node (node (lf 15101075617) (lf 123156241842260) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 7600896322462261133356) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 1004411579561197604) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457325) (lf 120957419880486) (lf 3457325) (lf 3457325))) (node (node (lf 25841543503883) (lf 6715398548333900709904) (lf 25841543503883) (lf 25841543503883)) (node (lf 133055538421954) (lf 8855401021365870575662) (lf 133055538421954) (lf 133055538421954)) (node (lf 16577880275) (lf 16375513183) (lf 16577880275) (lf 16577880275)) (node (lf 3227993) (lf 13153992772) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155659) (lf 3309923) (lf 127557442535506) (lf 155659)) (node (lf 1417261) (lf 7896071233846752313360) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 9298023804341949300790) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 1098983324787834936) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887580933094851559428) (lf 95668450738204) (lf 9003002015344788996178) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 1008911876090232860) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709958095008) (lf 981897974504915022) (lf 123709958095008) (lf 123709958095008)) (node (lf 114852675792889672121417788) (lf 8117306057544056471560) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 981884785264377910) (lf 14698373275) (lf 14698373275)) (node (lf 106115624272032) (lf 7896071247040891846696) (lf 106115624272032) (lf 106115624272032)) (node (lf 16577781927) (lf 1004418174752014344) (lf 16577781927) (lf 16577781927)) (node (lf 3260675) (lf 101166076067876) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 1080987068958376032) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 963864884029325356) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 1004423674323501094) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 107763548586026) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 891813885987225656) (lf 2617319431)) (node (lf 130303739076749) (lf 8265105194513416765456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 8855301948771138011194) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 1004418178778546244) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 774711505823563816) (lf 11745222795) (lf 11745222795)) (node (lf 12953526455) (lf 1008923970718318620) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 981902372551442516) (lf 1876163) (lf 1876163)) (node (lf 1056863) (lf 127552476479496) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 1116999922454822970) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 8043744278822639026216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145189) (lf 122604942229516) (lf 16175145189) (lf 16175145189)) (node (lf 3457297) (lf 8117396144929766834212) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 981863889643995152) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 819750795330633774) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 12819300408) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 11945869362) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 891820483057057852) (lf 1188959098322862084)) (node (lf 1071961176664260774) (lf 981877083783626780) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 9298167921729048674362) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 1062958376529264710) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720655664502898824) (lf 1134999473396146216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550665754) (lf 7895981175048344272936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 8855419057754612645974) (lf 7047258149) (lf 7047258149)) (node (lf 2023663) (lf 765688906493804556) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 1116999922857476160) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 783720898799976492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1062954524816015372) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 9003074047650059616292) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160359) (lf 9297915697060171284496) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 927837186387722286) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 1826896) (lf 140753663541484) (lf 140753663541484)) (node (lf 3244369) (lf 134152767569976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 5033271307) (lf 774708755769425936) (lf 134148203872316) (lf 5033271307)) (node (lf 1515685) (lf 1008901980485435420) (lf 1515685) (lf 1515685)) (node (lf 138553499295962) (lf 8043744292016778559552) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846250203) (lf 129757338239056) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 837765199141748782) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 6863008542915004121128) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 860264503768612872) (lf 15369543845) (lf 15369543845)) (node (lf 8657969217) (lf 8117396131735627300876) (lf 8657969217) (lf 8657969217))) (node (node (lf 417827) (lf 131954482479188) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 9150422824656682041388) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091627) (lf 1004418176631062564) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457327) (lf 7453286337776762372134) (lf 3457327) (lf 3457327))) (node (node (lf 90068884532266470469812234) (lf 783705505637187600) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852433491) (lf 9150566940944269787182) (lf 7852433491) (lf 7852433491)) (node (lf 16309182643) (lf 1004411580500721714) (lf 16309182643) (lf 16309182643)) (node (lf 3391835) (lf 129755526299716) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 129757136912476) (lf 1597575)) (node (lf 33538124898317) (lf 9150449830861283524624) (lf 33538124898317) (lf 33538124898317)) (node (lf 999917328870719638) (lf 1080963973643927606) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147495) (lf 122609640030268) (lf 8121147495) (lf 8121147495))) (node (node (lf 11610988683) (lf 107215269134364) (lf 11610988683) (lf 11610988683)) (node (lf 9076653869361651826838) (lf 113255335444508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 1135020364117213262) (lf 843877) (lf 843877)) (node (lf 139105067180253) (lf 6789149491433807593480) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10478164982626875817996) (lf 1135007172595253302) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1597507) (lf 9298023796645367906344) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 1062954524547579912) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 111061680865316) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 1135030264486920288) (lf 100617059377319) (lf 100617059377319)) (node (lf 120959836651660) (lf 1135001672419541036) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584210991) (lf 12819185706) (lf 7584210991) (lf 7584210991)) (node (lf 3408193) (lf 127554758180906) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3195253) (lf 990893079265771576) (lf 4765048839)) (node (lf 129753983303820) (lf 9150593946049359642640) (lf 129753983303820) (lf 129753983303820)) (node (lf 104575551798932480008470554) (lf 8855364999165921312826) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147509) (lf 1062972120760156228) (lf 8121147509) (lf 8121147509))) (node (node (lf 13892968591) (lf 878307491728326696) (lf 13892968591) (lf 13892968591)) (node (lf 16711688377) (lf 1135026961187029020) (lf 16711688377) (lf 16711688377)) (node (lf 1892547) (lf 1135024762163740756) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 8560117987306438590472) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 105564055699520) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 9298122875837170237480) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 1004411577950584844) (lf 16712081641) (lf 16712081641)) (node (lf 3375389) (lf 891802890870947876) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174537) (lf 1134986279256293392) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 837765193840148526) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 778300) (lf 62129722695761) (lf 62129722695761)) (node (lf 3293511) (lf 127555295051826) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972292932182020) (lf 3539325) (lf 1062957271447273532) (lf 1188972292932182020)) (node (lf 1466419) (lf 1134999473395925020) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 7896134310629814681664) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410180968632) (lf 122609103142986) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 87970662170760) (lf 864785697394393132) (lf 87970662170760) (lf 87970662170760)) (node (lf 1126004372998078634) (lf 9150359772062875484200) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 9150593984532266614870) (lf 7852564549) (lf 7852564549)) (node (lf 1958079) (lf 9395732492) (lf 1958079) (lf 1958079))) (node (node (lf 4362346513) (lf 981897979403911246) (lf 4362346513) (lf 4362346513)) (node (lf 15637979273) (lf 9297942734051098345516) (lf 15637979273) (lf 15637979273)) (node (lf 16846250155) (lf 1004393987374891044) (lf 16846250155) (lf 16846250155)) (node (lf 3326247) (lf 8707628905994274553894) (lf 3326247) (lf 3326247))) (node (node (lf 828755251310133384) (lf 7600833256674315042832) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 63227757748243) (lf 963865983540953134) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679251) (lf 14967079004) (lf 7852679251) (lf 7852679251)) (node (lf 3162451) (lf 655420) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11476770955) (lf 864780748316999696) (lf 1044956066809086012) (lf 11476770955)) (node (lf 134152768077988) (lf 100061195714588) (lf 134152768077988) (lf 134152768077988)) (node (lf 778327) (lf 9298122889031309770816) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 1062972121699680338) (lf 2072701) (lf 2072701))) (node (node (lf 12416376969) (lf 981880387217866798) (lf 12416376969) (lf 12416376969)) (node (lf 516151) (lf 8264961092519480180776) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 14966390792) (lf 7047274567) (lf 7047274567)) (node (lf 17249050849) (lf 91270471270436) (lf 17249050849) (lf 17249050849))) (node (node (lf 1466531) (lf 1008923975214694486) (lf 1466531) (lf 1466531)) (node (lf 14698504331) (lf 7896071249239915102252) (lf 14698504331) (lf 14698504331)) (node (lf 139104127639725) (lf 1062972118612672548) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195187) (lf 91264834306086) (lf 3195187) (lf 3195187))) (node (node (lf 102815948431499) (lf 9150368766067990708240) (lf 102815948431499) (lf 102815948431499)) (node (lf 6241820741) (lf 9150666020136072118318) (lf 6241820741) (lf 6241820741)) (node (lf 112434676557187077582389332) (lf 1004423675128807474) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3539291) (lf 129755660517446) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 872488965) (lf 3178861) (lf 134156257230956) (lf 872488965)) (node (lf 59927477723173) (lf 9150512881256066826256) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510272597) (lf 8265105215404137693238) (lf 6510272597) (lf 6510272597)) (node (lf 7986667575) (lf 891820491177246788) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 117660831105052) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 1135020364117164060) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 8265123242996786741326) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 93467615510536) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020239958028) (lf 102265520816186) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 680003) (lf 9150512894450206359592) (lf 680003) (lf 680003)) (node (lf 13282196226605860044840) (lf 860280996711710732) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260681) (lf 129753378816036) (lf 3260681) (lf 3260681))) (node (node (lf 127005875314855) (lf 1135043458626453624) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137633420) (lf 9298122878036193493036) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194319) (lf 891817740988891178) (lf 16175194319) (lf 16175194319)) (node (lf 3522881) (lf 828755793951522858) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 7748515317645549535288) (lf 13355786375)) (node (lf 25841409253391) (lf 774711497837576220) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139091) (lf 1080966172667183162) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121032761) (lf 909835982755938374) (lf 8121032761) (lf 8121032761))) (node (node (lf 44531361898509) (lf 1008898686447255592) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526441) (lf 1135039055815114780) (lf 12953526441) (lf 12953526441)) (node (lf 1925283) (lf 1135026961187029076) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 9003056017858387312648) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 981891934036115520) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 8855446054063609479208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 105012756348940) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 1062939679261163556) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999397) (lf 7084306408210998558736) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 9150422825756193669166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242064) (lf 14966882372) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3244363) (lf 107764488110136) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 3441023) (lf 1062958370958917692) (lf 1122439)) (node (lf 12550856883) (lf 963864884028997660) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057749) (lf 9150512907644345892928) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255332443) (lf 1044946171204460618) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 963877534184423468) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 7600842277067709333544) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443580645) (lf 9150593986731289870426) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 115458116829196) (lf 8658067577) (lf 8658067577))) (node (node (lf 1581217) (lf 1135020366734786638) (lf 1581217) (lf 1581217)) (node (lf 127556637982856) (lf 8264961094718503436332) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930667) (lf 1004400584444756004) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260715) (lf 107763280150566) (lf 3260715) (lf 3260715))) (node (node (lf 1044936279962468488) (lf 8264916043329066860560) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 1116988373153251374) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 15839256684) (lf 16577896691) (lf 16577896691)) (node (lf 3342675) (lf 15838576700) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11476885643) (lf 107212048072720) (lf 1099005860212703292) (lf 11476885643)) (node (lf 65424633258023) (lf 102260219002908) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 9298140903429819285568) (lf 1827031) (lf 1827031)) (node (lf 70926889558109) (lf 1099000919389798492) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12416458889) (lf 1008913530592428078) (lf 12416458889) (lf 12416458889)) (node (lf 1564855) (lf 7084387486198430908456) (lf 1564855) (lf 1564855)) (node (lf 108203214782563847118569510) (lf 891817738707189768) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 17249018049) (lf 8560036937906308562980) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773348923201055662114) (lf 1117010368419266646) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8634058124478159274122) (lf 9298023798844391161900) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 1004400584578973734) (lf 16980517101) (lf 16980517101)) (node (lf 3326259) (lf 8707745999584586399782) (lf 3326259) (lf 3326259))) (node (node (lf 129205167055019) (lf 819734302656217104) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544308438262509879364) (lf 9150422830154240180278) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936101522781798484) (lf 1004411580903374904) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3408225) (lf 129755928952906) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p33708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ae06b91e9808244f2128c1a50356142c12841a98952138c32b81a88eb321143ac4781908a1e028f3c5a10b95479605591e382ba035a8f0c5fd0662477e3d5883ca3bb057c18951db808202bc89e51d982c2040232bc03d0cad475e0248511069d02be05980af00390cc618c8330802f12dc00b913ca3ab0bfc31380e90529427e085909ea3a746ec2e443e5864e0f928e8c3010156174a8e7c0eb235d47360b891a1239712a40c651c982a60b848e3c105023147160aa880702321cf63d0873ca38719a416b51c183fe0b5a8dfc425084231c28dec42508422cc28ddc59d0b3613128dcc2ff01d20a42421c845108546de283853ca36b13bc0c651b38d7e1b1c34f43e58bde0f92497c92f1155466e8cd8a93150a0b7c53251b18dea160435051af88fe18b41a3841aa35b11fc3ae91a10c5a106a497c94f05c224ba8d5c3250ab213128cdd19b16fa0b845b751a9845e0632248c47b02c21bdc24842d985fa0b628d3d19f234146966b983eb1add468e08582daa34300f40d543e188fa11fc1f0519f8a1e142c36d519d83e20b5a12dc16f04b5466e17282eb186131065548c4105c231aa8ccc2231d85465e33482d8a32b0c9c1f2519389ee00c428e80532323206c390c7fb0e41463e0ae8100a1c705cc28381a686230bec0af83108ed3438c3b44717813e091227dc4fb0bb609fc25381950e2e204216dc2fd05b5463617e866905b5462e2ac80830415094e1808252a3133b3476b82191dc9461e266851ca30b16a42d284c4a307100c215432d86320cb28c0c16d00da07ba24ac701092945fe8708724a2fb3a8c0618ed4a2f71b1c35e8654a2f31b84346517781d610623e0c31d0a8e1f048945175804e0cca894c16d00e207ba199c4d306651eae3fd87aaa16704c409d81008ebb1444859475589ba141c332472f85f61c1489447138e0a124a30ec3c702b21bb4239859705f2027c16387fd1002216c417873f0ed22164397882d22e6091406380c90b7e17040f184f9005e01b400f8545099207bc3b0875d0ff62104389880d0eaa0044253819501c2187409786bb0206196416d51738b2e0be404f8242a2e302ac06a516f8df20c4a8b6c6e5061145ae23986ed078e122a8b4c1630625459e18c84d3065d45960369114a1b7134486d516389aa15140b6806d21fe07b48b0d0e10e89457e33286f30db5422638290888eeb191432586da81b321243ba40d381b204d4069508988f6059c24a4f439e86136426a90889e873d0c2688f44a2bb3c4c0d98f5e850b0bdc142515b80460cbc027871b8e361e928acc4e3031944b6179912ca2af008c19751558646010c05b834ea2a70a24859515189c608a40c6514f8f2a453642d8768a29711cc245811722931ffc39cc8510e71451e0af914581d604028a1c6ed08e616541d585c12283438c3e246658cca198c262513f9e323d940d98ea8831b05c40c6513d82e606a2859c17321650c5617d8314a277137c324853ca273041c21d51378b2e170289ac597032209121ddc481016e0eea899c47302b644b424591318f3a200e4028802a25f0bdc14e912d82b60c32895c2f70322165c122812d050d0abe074815f055e0402894c1670629443e253910f0ad5449e2678182a24b13f401b833ea24701fc25c84b7003944860c08051223f1d1c38dc84b0e3544762d085cea237087c0c2465780920d7a329c6570d7e194a88cc8230e91445e0e08180a22b007c0618090a2271c2c3d15111894e443e40f8849101143fe0b4802521fd44362db910b8a86159a884c16904220612883c5450436159a24cc68309314416197856b22071e9c411c8411045440634185fe8e231c4441d85fea1ff08840c250fd8c6203c414a47bb8f7621243d150fb8f7621243a250f981f203cc0a650f78c6203c420c50f58f76212439250f38c86191c36d50f18b3e173a877c54f098a006c10545d38b42094a2b6c077013515a623d8494893315b424c85688b9b173436085d28e2b150c2b5470d89961c6c390870d0e2a20dc40d90ed8bfa128428e50eb8ce20b5a874c4c50b5a178436d50c7800e001486343bb8b560eea873c30104a1432e24085ab077d1aa610c8f0a8d4f1a9c35e86a88013002400190caa18f176412d475789020eea38bc7170ead1ede3fd87b68eb7431c3ad50e58d76170442c90e390b620aa3d7c8490f751c2e38587aea19b001c00290cca1c321243ad50df8f621ef286ec007000615140f650db8d0615aa86cc0eb0299435e40a8835219d1f6e38887daa1ab002400090d389ee0cf2868c51d102f1c3440b50cf8a3a12842fb50cd8592176412e477b8e221dea3d8c70d0f61432e2a1836a8f830dac3e08760a19315ac3dd90c79092207a862c6e10b811d4e4258752849b0c0412647c18e2a1f023a8c8490ea11de63bc90c390821d72860c0cb217f200485ec82f0e5d42ee077801ca17303b400e50b781ce0072189c2fb062542d62e784dd0ba142ce02481aaa16311f41b783baa15f1e2442d884c86170bcc18550ad811a0312855cecd04423e62854cec31e3e429e10d8f04a14b088477350a39456289c2118a22a14305cc00b84b7035906060b48180a13f1b1435e81f705b542767ef85b71fb9426e02080450299426684c84250842333284cccdf083e334284bc22304323b3284ac219043e3c12849c15b0611) (ReplayFast.packedGroup 6 0x24a953c67105b54a960f1855d046d4a8e17786e506154a860a8929d24db0ba4936529f813e031a94ec4630dc6122a94dc6f923b94a660f886bd0d820b6c09e925ea52f200441690bd0ffa453404f8597226e1c5c0dd80c8a52b497c36482daa5270414948c65d05a14a3e2a78206a1b311fc86c528d8dca4a2e185868f251320ec3cb521b8dea486a943c70524e546b637691ad22d54a161b283a8a5071bdc236920aa503136c93fc02924fb0cac0c1927b8e9e1eb293cd0b9052d49de231926ea4eb19cc227527382be49c615f8314a4df05541e3808d22d648744008129217a031a936c10508c64712935c15d019d49a61e39216a4cf03a414a52158b2a4852932c09f24c70c2c91180c6a4c302a406b525f83e2439a92ec7ed0e6d496e2c192598a72173292bc73d10ad495603380d2a4a702b406b525182121984168524f821210ea926c0e9052d492e03291e2a49300f489e5247a35a122a922c5072279490e911830aa48311b4249523f8b2a0ea291ec10708ba48ee32d843aa4731e4c42a523786de113291ac4d5044243fc919d1190ad548760aa921ca4630dcc042522f86de0eea916c36f2457043c339844c8d5b0d041de85c38d9e106a2dec5c30d5a16f2914c1550915489e0a992258dde0c2a911c7310f3948863b3879aa43f1bc4185521da2d6452408d521b8afe43c290cc0ab23f9485e378830b226344c4245521581420ea2909c0ad23dd484641685c0a41f199c226520d8f3e20ca905c165092548261fd8fbea40f041c32d920587a210e2901c5950b81480624591ff900620c28fec5a121cd47ee2d590e6a3f3166412251f79d4e0fec75951f581921cce39985c0a3e71f6c3d451db8cb610e28e0c143020146b6347883b0ffd469e8b590bf019146760dd8f1c807705842b44039807200ec0a6519989ba14f2860c3c7218245aa8b6c12f101d459606385bf0e671ccc41951638b3e0ef28adc4d723c1455e26e91b6a297167c2e451438682106a89cc0a1019144ce78984d71e4144be2d0824e900f1e4440351278d1a1344347461d85fa1872882c3192209433e26590ce84a305cc12841a982e606a227dc16b09f544260b991a6a20305548a550ef8632456a86bc4cb21ad434e0b991daa15b05cc8d6509382ea43ba432c4d92201218e179913290c30f048a1485f82a242b242ec30123811f0603887c090b7087c8cc471785f21c5a42cc30123391c4e23d87128eab05cc3aa485185e645b2199c3190665213e110916290970c648ab484984364592422c7030b9d210623a9138905f0c6c869480589b244223fdc169224d1fd6378912e82fb05a40be430d85e60c32121c2f9048507be0b681ee83db05b40f6448b88e6122a19cc31b06710cfe18d833e850f0bdc143419582d60652122c2f904890dae18e836a85070bdc141418382d2060a0bfc16902fd06160b4818484bb05bc12e47a185e6424a184c2f306110c1e1798306860b0bcc182432f86320cba195c31906550f6e18f83da86770c6c19d433d86360cf21ecc31f07b110de23a8436887711d421d43a988f20ea239ac7a10e691e7e3d0879e8f231e843c847738f421dca399c7a10e6504be402812e8e77201439d47c9900a1f223c9c8050fe91cc640287308e9f1e4c3a7472b8f261caa391c7930e451dfe3c9877e8fd71fec3f547d38ff61f4a394c7fb0e511f763fd87dc905b20bc41647c7905e1f1a3b7c82f0edd1d9e417876689ff211427f47e1908a1f8241dc851109d1fbe42887ee8f1721443c5476590a21d92405c85b10151c3e42d870e8fdb216c3f647c590b61f123c4c85b0f1120a6414883a8ff320a43fc47e990521fa23e7c8410f9d1efe42087be8e4f210439347e590961f923e6c84b0f991e1642587848e8721243a1470990921c223ebc8490fad1aee43086ba9027219435d481190ba1aea407c8630d75203642f86ba9017216435d44ff902613fa253c80d094d202640584a68e87202425347419022129a39fc80f094d04be3a0812e8e6b1d0c097470f8e7e04ba072c73501c9004638780108e131c24008511b82d2134488d42cf85ea0b3a168c2f505a110e623a8438874f11e41d343ad88f20eb21d5c47907550da618e836886db0c741b64367863a0d9a1eec31f07b947360e491cca3e3072c8ac51c385fa470a24ac47b092946860b991a0a2ef11fc8bb51ab82ea46aa8cbc2fd232d454e2889152a2d705648b5512d8de244b2894c547225143fe26a90fea24b0c6c89245d38602174a875c2fd21d5093e180824e84ab0c0412a43bf89020efa102c175040908260ba8208840f05d4103444788fa111a1bfc32506fd0ee624083b8876f12041db43bd89020ef2149c2ff05250a5e17f829685330bfc14c42dd85fa0b7216bc2fd05ad0b5617e82d4835705cc0d541a782e6069a0d6c1730359082e0ba820a87d30c9c1f443e3864e0f8a0d2c1730349107623f841c883711fc20d441988fe1062148c2ff05210a5617f829484cb05dc132420d82ea08321a7c323069d0f9e19383e6882b11fc20a441788fe105a187c2fb061d47be2cf90b0889f11f4227444b88fa112a224c47d0891113623e844c891f11ec247448d88f61232249c47b0925475e19191d6a3ab0acc8ea51a989d246a21f0c32707c1462e0ba918aa1ef11fc87b50fd85fe43f28f6c5a10ba1)) (q (ReplayFast.packedGroup 6 0x507c0678d5a99f3437c1b540cf819e0bf41808d7b05fe069c25981a5002608346cb40cfa84650946bd91cb041e0c0417f82fd034e12cc0d28013041a50049c893d9029204dc0678237285233fc67e8cf919f60e0ca13542985fa36ec6d58db51a460e341648dd527d2044c4d354259af6472ca008e0f0dae1b1411785cb2849509e1648d091a060e8c3e054259b5636ec1c786c50d9a1a9417e8dcb1bbe36d46ea85b705921a1c62854239c1e3762a0fcd7b283e5086a068d5aa83f35ec194941d9c1e4f641ae541b9af6083c9e98dbb1bbe365c1c882131a45383e17f8d7b0602438c0e78145026e07440804deb9c1e09b46f554198bc61312a0bc4bb0419505638d8330a827153c1065411a752060239fc7b70e7d472e17f83012396069a9e9c2fd05fe0c0410393d30409503e11593b4a81b07249c8540b85fa0bfc1325409853a3062a03c4e50d3a1842a02c03100a54ece2f19194a5eb4bd49d95403839a4e42a00c2fd05fe0c049f381a6a7ff01dc10653fd80da02429fdd3d905fe0c0427884f7035a00f467f53f98d9a0bf436b82ff0602083c9fb84b30ab606b40098204a7ef0bf4180820f042a081c6cb53f58e9a1eac42553f385fa0c049f8c559010608329f7c0210ff54fb6956851aa7c7133c0df93e2a7d7151c1b553e98186372a9f3c4b504c91ed63ed87b4a7cb133c9f1d2af0ff54f8626c8182a7bf447c0c053dd88f2029409753db8e1620ba9ecc2ff06024f5e288804903594f5629b864ca7a712cc00981aca7a318e42fe53cf8e8a1d343a487af0e52208c1b58091078a159a9e6c4db00524f0a9e5d2d302314f0603793c0a7934b3c0c253c789ee0ce29e2c5b70acd4f0e9d48184a7831d343948092a77f1d2c41485f8a77b178c30853bb85fa0bfc9dcc5ef04c94ebe9d78090a76f000c00281ef0ef209729d3c2fd06024e9a9dac2fd06024a3a9d9c06d01254ec6164854523014ebe3938748a75b4ea40c153ab8ff64ea63a687ab065d4e9e03b8204a74b13dc018833ea747051409b939ea74313dc8c3539f80d204029cec5dd01ba0f6a9cdc185273317f49cbc8290e954e562ec85fca727178c1f3539185fe0c049c7c03d03494e3617a865d10154e2e377926382ae498a9c4c79f10254e1e014832b24f749ec0c052b782ea05cc12745ed8bda4ada9c2c65d0d1d4c0e00e80af26054e0e380920aa703058407584930d7e106a9bfc6c10ad14df609a8756a6f715741cc52bb814a4aea9bcc6bf26ef1b3c2e5537580fa01cc1cc537382be0c3a9b8c021037a13649b7c05326db447c0c1536b805e008c029871b06594da6087867308954d9e37e86508153029c054801c80b3016400e536582c2490637b9240a447488c18642cf820a1974167471388da4d920b3c1670e254d9637b858b0d494d8e371845509154b460ac83c325a14d8630f80e3050d4a4e17881e525254d7e231811aa6bb118c596535b837a3c729acc4db06614d5e15b86ff06294d5678f81bf20354d4e7518fcb03823c3a9a8c07702ea0072848c45d08b63312826ced504423c3a825d04d209618f4848504d8c7218fc82652038a2e480a9a7c0f10839429679090a5203d4d3632d845922f14b6605a859f25b14d2e1ba844ca16b1af43368671216a13129a4cc95078628aa9a3c0690572451250fca1f19ca28ec1e18caa943f287c1e383c5194d287e51b83c1143d4d162d580b707794d0e1098d5aa46302c491853419e223b5c1098f8ca62f038c98b525185be0794928533f86a60d440f0533d85be4afa99dc2d1266e0c2a99cc2d1266f1e2c3cb533580ee1d9a979d2f3065d1d9e2a782088ec7165c16f81e5044e1d8c3b3914d0f36090c0919224a43f056c90f524f8cc2493a999c18704754b1e40592c6a66302840a883c3265f4a7485fd0bf018d4cb60f882daa2cb1bb40ac9164a65702cc0d08252a63316ac98c5329849a050c14c53278cb61a3a983d30702314c963e38800a64703c420d532181d6106a98fc1e323f5491e3719246a63b02bc129531b864e0c942245319816e094a98bc61f05094c561dd918b23f54c4e1bb810d08994c361b7930ca6231cd43e5530f81c6187c8b6530d8d7a1b04226930b827a1d5a984d25702354c1e39d878ea60b1334197525da4ba046a981c1f321cd4c060759142a5ff0bd43c4870f059e037c12b8294a5fb041c21c52fb827a113297cc817101147ee05b91faa5ef024497ac72b0f594bce28e88170f494bc61a083bca5df19c40fc82daa5730bf495c403980720072976c341076d4bae75c8f7903663cf2974c13d01ad4b9e17592d4a46f199c91b52e58b02173a971c793020e196c097840508714b861a283b8a5bf438c96ec75d06c1485e0ad9216a5b7043c16c52d9868a0ef296bc34106b14b56185811b25a71cec3ce52d18142031a967d27b066145962ca80a122c94b36804821f1e314b2e37a858122394a5694c81f1062604c409a9294a5931b2492f5291834200722f4c5e90c6545a63819168a2df0414174929082c7058c8b752c7905616fa958c597013e1ff4400914d217a20b48b992b1018d4b1635f86c70d494b0e3958826a58315fc35252bf83ca3e3295ec6290db54aee2cc83a8a57319b416c92b78bd21b6a95ac70306254ace2cc8242a563086c2df52af8a3a4ab640b8746a5571b0412952a9804e) (q (ReplayFast.packedGroup 6 0x39861a7803f06c53956037854321920daa721c1f702160b5271ec0dd04ba37ac0c24e39a3e60cc2712c42f06d9387e21e83e69c0700a49ac4dfb8de2122a6f5c0d90e8937469518dc18e1e1e526d0d233030535ee0a992d487bb03741ee4d4f89b600a40c24d3189b600a49e443dd8bba0f7268fcdb51ab635ec698802909b64f0c1078211043e347c9da8d4e9af7356c6bd8dba801f003c12e4d7b8052136c6bd874d1b3f1eac6cdc4db00520cba6bdc185041e08449d38d969aa715142b548478f3e211a624cc49189e115c5434825a30e206c3d5832a8eff20a4412474184ba1dfc3a04d438dd60c325b8c2ef16e134e62ae82329a6b12ac695c4bb0c2133be67782691ab5345e11493a69a1318ec8cd4cef99de136c26c826d1c71340e2a2856699ff00bc0d9936e99e700a49d64cef9b76099c001802919de20fc3a78183036236ba677c02904ce09b49dd800319de350c6a98d2b07ea33fa677c267281612ec13693bb04ae33cc6778d031a12345c31e8d9a9a2f345c31e8dfa9a2f00a496788049a1300a40018cff1bd5340e17e830127fd33be9dd826d19e600a40018cef19ff06c493e4cf39bca0fd46e84cef84ce502c2ea82571bd617f413393bb04ae37ac1fa8e028f7318ec2fe40cf84420602001cd170f72000c0678cef0052506a677c0cf1a72000ca1184cf1c3e1fea067c0032846133c6bd93d9019e00840c087450e9a1d1c3858721102e372c6e084f70062146c02883c50679033e0678dab1af633d417e82ff060200f49f381ac8f73000ca1184cf1af64f6417f83011a2e1ee49f98cef007a06b425993f71b9633cc2a28d9f1c9e33f640e874f02fd33cea1185b70006133c6d04cef9a2e1ee41b2800319e633bc1108215285533be2ae8d170f7233cc67793f30006508c2678d7b27b206043a388171b96393c67f8747102e1d3439480032846133c6bd93d90b6e393c69a88491b3d33ce2ae8cef27e6000ca1184cf070a33f410a8dbb19e64fd43fd4cfd8aba33bc0019423099e06046848d0319f91ee60019423099e35ec9ec87b91c8638f42db85431b42083c10a93d31b3d36860bf8cfba232159a3dcc0032846133c6e58e4f103a1d3c0bf855d00064fe46bd413f806233ea067c0032846133c0b48d7b27b20514366813f0da61ee40678e251b420e141c7844d28520c6c27b8d1703021d143a388171cc2393c72a85430e8617542ee8e6708360fa2730c0cf27b636866bd93d91a2e36846e04d17a846000c6bd81af0382345a6d0d4231b4238943dc8003099e06043a388171b96393e27b8e298b6e146a6d0cddf1a46052406783831c4a1ee40019423099e35ec17f8301214205cc09f8da1272200f40d781ad030212cc3a687291c52021400e4e29819e0e3471287b905fa0c04106806b012637540898db49b4338943dc80032846133c17e830119ea07049f481810e9a1ca49fe80911b4201aca094d358006508c2678d7b27b2472c69a4da19c4a1ee40019423099e35ec9ec8d1f1b3e33cc6d080310382030c8904e259a72033a707c0512322146a69cc329000635ec7148d391c1d033e0678e251a4638a66bd820f27a6000c1098d969c4b1ee40019423099e06143dc80032846133c70fc74d0f560cbc6dd4d3f8c7e1472067c0cf1b75340ea118d7b27b2387c27b8003099e070401881810e8a1d343a3870b0e42205c19e80510a360f1471440cf9a061ee40019423099e34fc0e0927b019d34fe68187b90006508c2678d7b1a1206040d78d17a72233d2684c0032846133c9d44d038f7235ec6dd8d03272206bc0019423099e4eaa681c7b91b7635ec10793d30006508c26793d9065e1e8c3d78d3f19fe33cc10a8d170716340c68480710a8e0e8c1b54d3f8f5a1d3c3dc8003284607043fd47b9800600a401287b91c1e34fc6dd4e0f9af6083c9e980031a3e0854a0d4d3f800600a46bd8d3987220e149fc941a8f73000c01080250052508c2678d7b1c9e34e43dc874f02fe06bc0df93911c1e0e4467e4d399af6508c001802127f60094014800127b234e470f8d310716389467d8e289a7335eca11800300424fec012800127b20e441c18d351a7e33ec69c4e4f9af6508c001802127f6009401484cf19de4e440d7817f0e8e205c6919401284933be0018021004a00a4a118d7b27b233f46778cff1a2e0e1468480091a05383e67794031a5533ee1d1833c819f000c010832e800735eca1080cf000633ea6d3c2c9276d000e6d38e0f1af64f64a118003070a0d72001cd7b27b237146e08003019e372c004c3a30012437c86a4da7a84235ea001c0cf1ab6000c6bd940d19f733d400f8d228007000c7078d7b27b233ec1c283911cda39847408e4f074643543d987bf06d6151c6d3822927a533ee6bd940d2839033ea0f8cfb019e50966dd93db8722377a067ccfb019e06bca0f8e0f1af64f646ad940d1bb237046dd8cf5070a00c4a128dcb1b8a20541d193da99f7033c7078cfb1ab63764a138ddea857347c9f98d38a84f35eca0681af284e206c390942919ea348c01893e900a150a66bd93d91b81509e6bd81af27b23704a12c4f72803132428d85b71b95472e27b851a99f7033ca0f8e0f1ab637646dd83831af650340d78cfb1a4635ec9ec8cf527d2014438c870b1b82372c6e283a3105d33ee6bd940d27b233d40188dc0819f) (ReplayFast.packedGroup 6 0x11ec09c848101aa287c6e747b984de363a1e9c08f1bba35dc1e984cb28710f4e0049413011e35dc1e980270f710f4e6ee8009011e35dca0983d3065e1ee671b83810f7105a613781690bf91ee673e8da90d961b0c23d814108fa09d4742869f04d20b6c70d8df905921a1462443d39aee4f6473b87a910520f4c1c08e7d04ea09bc7428e0d0bae0fcc3dc43d39aee38dc9ec8e7704ea3a142eb83f504de47840b4c63b1c19023e0048ddd011e36640b48d1907a64f6473b4d1988fe120427c84f71b250f4ea098dad004a0f4c68c93110382445c3a6872100a2030c73743d388fa120426794131b5a371c385802508f60f4c0c0874d0e8e1ca43d5881727fa0cbc28d8e3706a639bc72883c5078e0ce464f83d119210f4e0df83d29b8f504c6d68025099e1d140c09117037e34641e9c0fd1c190a2614481a482d336640049413011e36b46ee8179010e1b5436185cb046a05a49ec8dd282d305a4267854508fe12046e38dc323ae35f427c83d29b8f151427b83d39b9e0c7c23f847d0b6e4d3c5cd83d31741366600494131b3136b611082131b51023e0049413011e084c6cc408f804a37742678dad0f5a0cbc0474dad9bba1d3ca16408f80120e0c6df4009811e00246d68ddd099e371c6f1822121fe150ca184dad804a3774267838d1b7e0cbc3d6874f1b720874a164d5da55e0602004c08f1aba009c004838d1b7d00266ee86d50d86172c00f8027010e36b40049093804e36fa004cdc71b9e007c0048cf706a6370a6d6d3d91cee38dc68c83531cde39442018a1c9abb50d46f194370be64f646d68d5d041e1b2c0a086d109d2063413482d90be2424ca1dcdb9042e3662849c6d50296153c10390930336094a6d6c08f071a50dc6df93d91bba132c6d64037874600da6d6cdc71ba6357403783f506621e8c3d687a901b21cac41480931b72175c1348dad0bfe0374174825ca87309d47425435a86a50de6ae82751bd150d604785f30d861574365847b08fa50ce350846ea86311ec23e8749104615aca17c67708dd445e2679116a857133c0c0531188fe1204018802f1b2739448eb8d929c972aa40468a2a9c0b39e431d8e049c83153c1054e1184f63612683c4f909ee288e6ab91d71acd05ae65e8cc308ae2aa2047c08f02d6507c6838a2327b21b0c368847d0c9a384421883eb1979384623d8e7907f2330c2428e689a1f343c1a98e46944705ac047941f1a0e4f6423d847f08fa384473c83eb1445384631c8ddc9b1f18e431f8e109a0f4f646834d13a6220ea221ac47f090213e427b8d8523ae388a008c31d07ba03740084433886a10cc8b64a23886232e42118cae935f11fc2408d9523ae394a0b5c08f1cfe37749ec8e731cba26bc71983ef02d526be0438329072d1f6e23f848109f213dc6c791d71c95023e047941e87ab153c2c6408f87c2377423d847f0902341c0478e731cd605ac1ea87db06a6392c20183a319311f6e7358087029611ec23f813908fa034468980c3146a0f4451743d59cd6021c6ee814b028e11fc09c8481083e10941ea8e4b23ae0d4c6c780d11a2606ec06189c514660b1408043d58d8611fc3688481066e0e8c1b08c9d01fa19520b5ce6b00de0c7423f8481135e05ac3ed8e4a82d739ac043814b08fe04e423e848123ae0d4c6c780d11a2605ac01781bb1446007c0618051144a1c641ea8708935f39ac043814b08f611fc09c8cb10806392c1a980d12856344a047c3e1010e37740a5847b027212046858e69090a023c64883a31c8e0d4c068942b1a1d023e734806f010e052c23f8139090239041d18e4723ae0d4c6c680d11a1e00bc0dd801f018601444d7871d08b61c9c0474e4188f611f42408c9f08b62a6a685c3eb1a1526be23d847d135e118451a4d0b886211ec23e8cb9090a11ec23e8cb908fe32bc6ee86c30da2120420184231c8a32f48eb83530caa362c68582c503762c92683c087029611ec23f81391cb2397472b83eb090a32c42018e4106a60344a158d06935f11f44d7542d899e00940c243dd88620f726afc4310f461f5c1ee826d1abd2036421880ca857030c51354298806121465847db88060e8c6464037806e13f419e40118fb60042a13c7bf21bd508e2ec85fea84309cc08047118e221ea2a0fc087072d507625d83e8a83711ec23e8aab197e115c662510589a64412a09c47d09025036041855906fd502e009809aa7d30a5414b8261033e13129f3c0a5256528c60348b2e943b11fc24093e9143a326c9f383c314614fce9f9848aa8071f943d24a2388fe120464683c31445500636a86c30b954fee393871ca7cf052c09c93e6a7f31bbc2ca8157078a4fde908830ca7eb1bb41e3916b27e747fc2e04a1d829611fc09c848107820f1c9f38a1ca7d3052c23d847f0272120464c8cd5078a28bc9f3c06501a14846908879aa7b74a2434653d988fe11f41f143e18bc60f8268ecd3723ae34729e9caab279f115455153c98ce6043c16d528b8dca196c94553c382be0b0c18a53bb82e605c40ec53b78df619529d6c2b1052d4eae31f81b90a394ea637e920aa6ef01bc2a193cea6df1bec9bb864ca69f44449e252d58c72109a967c667088d393e2648e4f24fb4ab40c0527b80de024286fc06f0a860daa09fc4f7027d43262a2821b2301428627b851c9d031b1c35f8e6d8c1e1a82733c631269d)))) (q (q (ReplayFast.packedGroup 6 0x460b78010a5e713349794e3d8bba38f297cd2b7260542d636490b4a52305dc94852e78982007272ec6291cb934760128d1c9893134462452af899a49fa714c4c91c514a8e013832ea53f13249e2529d89b64e1a8b2c3c522c949de0aa935ea4cb055c93241a989de06a2884d391221149a61fd8e609c0b14047024d9382b2364a067c025019d0cc601383308e2b134c38a510d8992443291bc2f927b9481e10c93b0a123115c84851e182ae4a7a8d6c2f124ed46960ac9268a30f116c903513585f244d2731c21b1cc50676076819ca2eb0bac91351178042445a895c0e927590b3e17482ce8e2719a438950ed82a64a8a860c1552539424e23592369cff05848a2485d8ce2217218cc31922e939f6150861b22551e8637887a09ce708b499a4e6f815a458a735ce6b1cde24c417088ac9cdf0b8c17788929cd724644a882e91129398e036854503d9398626b83309cbb130c26090bb003a0d2420d4e5786e602c41dc4e4f8c624c8a71bc5010a061b6a719c463235938760f893c89c3701dc03990e69c33122c99283aa9c2b17341c880d29c13074c8ac4e078d9e1b242f891ba9c0b152426e84c48087010c0a6419d833a0a5a6fcc1c326b537de05285990759378e00181b5036238226e3c003036633d26d6c47308ee335a6d2c5a309893676234836f261a124c0988135089a1b243ab4d93813e0f1c85f916a9b1f055437892e690c71bc44314d7381420f142ca83aa9adb17943084d5f80ee082a6aac6c10d921a7a6a5c6f30c9934be37f93c29a5b16549fa4d2182aa046250ec15907864d8a003c00707c2145469087db000e145420180090126500450e8d409a4300246a340079a420f843ed838f070a1b54361847f090214541c885c9000e39ac7398e5d1cfa34062db83a30806326a003c6d50d8614542e4847b090234b40038d2f1cb234047344d2f88fe100c1f58431196616dc72b4d2d9a5a1b5436185150b9211ec23e8e771cd216dc2428cdc9a5b11fc23e840307d632ba694c40327392c8e5918423164d34863ed83370a2a0d6268ec2211c9d342e9e98aa49a0f324c66083c31451340624285b707463292511c47f0902288a3edc7db1b8526be9f681828fb7120423f91d71af91ee623d8481198601949a44435a72e060a0b4c4f709f21f6c4d786390da21454361864d086a1ee40028169057203f459581c110111f6e13987b88ea7208c2b2443589ee13e43ed89af07c21d4c68083ed08691f6e27b84f907de4f64680475389ee13e428a83e11a020fac00487db071e1d4a3dcc4f709f21454004875327b234043dc83eb07da1f6c1c784348f7313e427b87b90a2a00140b481bf0c7e1b443618655028e04e49cf8b2a9a0311fc2408d8d23ae391a678c1e10355202623f84811a02475c67847b988fe12046ff91d71b011dde0e093ee8ea711fc2408d1c82d311fc2408d06812700140048ddd27b2024c6b78d1b07160e441c98d6b1aca35cc26683f11abe0caa0a0c0770411024e0a0816901264f640048ddd0ea60e341c183911a9634f46858d468ea7133c9ec84351c5e36141398dfd04da37b42ee80dd04f6096c3bb877b0ea61d2c0ca8001030505a6240847f23ae0024693839106b105060498ddd099e33ca049cddd037e09cc6d84005812600141c98ddd000a024c0a0826f27b21ee413a88091cee3a141fa85d706561ea44148168901337740498005028209bc3dc86d50d8617241c7838927b21b443278d21101234a436186d10c9e024c002838f1bba11ec23f84811b1e0d641b18e610952287c04c8067031934a673485d71ce1348623f848109e22666730835890130c646948e711cca16dc2a189991a4220224cccd8f133134a669485b71b9d34a618c93d91a520fd47028e59133214642a192f89a530cac3d28d21902e363c28c47b98daa1b0c2e4838f071237740a093d90da238dc21a8dfd1c5e389c71585b7063e150c13a864f1c7618ec2eb89990e861d0640a851882831324266838f1c6d024e0048d26811f1c2c892406b82b24302002c6cb0d860014352800500d609d40478e851cfe1a1c70e408f811e1a043428e1a811f39f43418e1880d71b0c6ee847b0da211f413a826f0c9e375c6f48db10c7633a467184531995001e73184311ced001600484e90daa1b2c36180050a9e08ac13a86a30ba21632002c0050126001c0a086cb05b6377436186d104ea09a4137864f0d460e446908d2f1aaa34a40478d2c800f0e446a540059bba0c642668d2700d60e2c8d48007000a09d4134826f0f7239746d287db1c3239fc6fb85470bb20b243a047b99b1e06bc6f484cd07fa0cac3d487a51052205c876409382821b2c16d8ddd0d861b446ce8e331c2a09d4134826f1c76193c3518ded1bfa023e34282c90c76314a035cddd260a349c3d291a9102e09d413781af00d61f6c7038e7f0c76461a035cd8f099a461c9d084a109f226bc1fe91e0801300240478383212611f4240854d06fe01ac1c18387282637746df93050f5a1caca1d80931b72044c6eb43d38226024a047c3d3011e00246ee86d50d8611ec3dc8d931ae64f648d285c91ada16dc2428cc09b5311746ccc4631971364ea098d590a8a086c26483811aca009c19787a710464f146b64d198e7a204a624c6810bed1ee613a80871bba1ee436882750d86193436a85cb0296) (ReplayFast.packedGroup 6 0x8ca0bed11f02f93ade1f68f4684e3522c138918e9d370a8c1508b5a9d2f06f474a427184e209cca4142718afe09c2748cd311d4d1406010804f223e0612138c6c90d821404138838f0d4939b61c7869e84e31b042808e6d04e21b24350860b28fa0d8a744cef91d2e3a4474481b91d193a5e74b81bf03623a6a74bce971d6d3be677c81c3036e06f477f4ef99ee23be40dd8f309ee307040d98f70aa2f142c89e45019cda09c41c883630a0214f4305949aa61b00a49864e97836a3a5aa8ac4f9036a4f92899d13309b2136c7f844138826113aa87c723009d4f760d993dc9cdb1614736519da33a3abca878e8aa33b54548ce8ef6aa2b07040d98f68aa273abc0df8e8aaa231e8c3d7836caa1f07040da8e94aa1b175c2ff550b8f760daa74fceb11d16085474f50fb836643eaa84d009042a3e4a7cbcf971fba084478e55078c1e181c8dd54a785c2529a57ccaf91689494e37693f284e3019c13880d2a1f700bc87d427180ce1b0492986c90d4a09c41c7948b231e073c1b14271a916541c138918eaa0f0ae40eb55058d821b3ca7950fb89aa008487d5503a16e040275dc3ed07f63aea38dc84b00461c6a7b0c031005e3d82919c221246554062f783e6a9ff13540c154fd89a63d0a616cc2d151d53ee78c82211db953e67cc94f8a12b3e3c10a8f129f233c5410a8f909f3342547cc82111e3d086e7c6821b1fbd425e10b90971f3153e67c68fdf042a3c42908c6ef2422489a616cc2d05ca2de2a76c11925a64892a53c1051af55276a768a6305be2a0a929d253264a161403380d329d252748c252538afe152403182b9294e494a9adc4db26b509c6138949aa9ef1bbc18642838c360a0a8ffc6ef0b7d34267eb900b200e34247e24b6ba3fe16f2540cb6b15020b7c53054f58dde16eaa79c60b0ca153c61b783b8a9df1bbc2dd920d244953b617582e116d92dae17582e116d54fa6154948527d1523e8e1948f232d53ae191832106bd53a6191832106b5313e62782e305de2a02627cc4f05c22af2a73c0990731495e32e810524ad53960438230a9c7196c083845d0871495e92b868e98a707c41194807a182201c8b74a8598a60b8c1778a8498a72b041708c52a9c3269c50c54df80d2077aa6ec13b0286021485b54b98dae1b542a9820d297201ec0a654db80d2075aa6cc17529af05c411849a7934e26a41748a02a15f42bc8b754d5a35e13124d3c2e305de269aa69c069296153462c384c4a99f1b24a5a85811cda46eaa51c25f29460b6286ec4db21b953363718e18a9970e441ad53dfa7be014aa5dc233062601dc09894baa99301241b0544d8d921b3ca2654c78c0e098413b54b980fe52e2a62c6eb0611530e5478c2d05d2321261cc2e118715306284834ea97f02b41dc54bd8dd21bac64054bb8d920b64a5c5121804244820cec19d003952e62a9820ca96f322454882e9185d52d630391b0a96706749735463a8e2518aa45c133291552c60c382b903c152be04c80d2a29305548a454ad8b161a82a54c6d70d921b5436094a8a95701d4039814ca953467c0d654a78a02142c0ef54a584be465ca51c13b05294ba609892e8a94304f416e50afa15e4e12a4fc0df05315276303949b8d921b0435083930d454ca60ba817302ee4ca2a4cc39106c5525e3e4879ca92b05cc0b881d6a8cf0aaca33549382060b72a48c13308314b6e13192da81db0a5414980ed2279523e0858208a8931194a24548d8afe1732a45c14301ad52262a4858ca90f097c16c548582e605dc14954838d921b043505481909a1a32a3fc477230e196c3f78810a8fb140429e547b88ca51e616782e9020a4c1a6d2c5a71b4951de13182d8a8eb298c1778baaa8db0b14a365473871a0d8aa38c32706461052a37c177064e17bc262546d8d821b3c028c53b0ca900b60168050a8d723a447584c491cb238c47284c4a8d3098414a546784c2499aa32c6c10d9e18141568650a64b05d40b99324a8c742ec20d546184ae17c2a2fc161092951762fa868ca8b701a40f0545982aa26a2a2bc46b089951562738362a8a70194069545187ce1052a27c07b04115136227813b0839512e32d810728931a3492bd2570231511e1778a60a88b14bca2151eba49247aaa21c57b0b99510612f90fc81e303c414c543f81fa0d8a8e2d1c50915275e1e383c113ad50f6234848ca8770f94227543782760a62a1ad195088d44c637891310f414d7e27b93e4a39700c49af91caa86319e4405542d821e0f9aa08c33506b94ff60788296a1bb00a4a084827903e209c870874f21ba0602428c2ef10a14fbe3f78796a7db041c9849326a7bb008401790fba6da014208fd0fb06d9047608e8121023d34662398d1924ed452623190c12292047a8aad1d722aa09329e9ccc718d20a7c60b4af996260a7c57c49c1939627049e2c3c113914f0e02281aaa763043c16e53ad809244f238dc71b00ad0a2e022828aa6b700bc9ad53a198ba0f0c64053918e320142929c15d24a54e1e3ae835a8ec31c843b0428b851606aa9b1c02322090cfe385833ea6bf46440285253a4a616b2895c19722554d6e011935a97130f0c5c4535b80a24d3e38d884aa66b2de41e08b72a64b02ac12645b9900220b42dc5323849216b2988c06f00214c362ec915aa60b2c5c1788a46a6072b6451f82ef159139b636486c11cd9)) (q (ReplayFast.packedGroup 6 0xc2271ac4751b7a258c69d4d6988ea11dc6b48e3524ea4d9466952759ad211dc23a8e351bce00ec37e8cd11c7f17d46574e359ad2379c71083411c6a55446de4e35a6ca35a2710c1612a9e15a435f86c10dee106cab88dbc9c270d0c2d383bc9b7b11e423a83cb191d35c61fd8e349ad310a4239847508f2327cade8477199a260c1938e5721763526ac891430d9e18a41db8d3b86e21312692c3b707721b3c20ec143083934161db83b90d9204f42274ca188d633623fcc3b707721b2497d47e7888e1124364930a8fc74ddc87f47d1821e49d23e7c46b088d0f2e23c8475079519bea2683b68cd719ac33784c48e83167c3ab456589b20fcc342950c88cf140c31484c4879732842fa8ca286d3379c1b483cb0b6e11e423985652b4e119c3a087d1278e1f3c3d947d19c420e0471f44678b6e11e423983c90fa21fe41fc84668e83132c3a08e488f9f1f3c1e445659bce0da41e585b7099611e4239863907921f443e687d30fd2208440d92d50a3214841fc849f035e159c2b2820f0d06384c1a991b50fc63444add8d708fc7379c26583690b6e11e423983c90f9a208431c87d31036146424f8567041e14840d783cb2b4e15943418e13236a0e3c1c08d692b6a34ea1e5c4cb28050da61b48de70996500c6de43699bc20e441c683831bce11e423987e307f2352472d83690f7a1ec43e693c70796392406183531a211f8e6f3847908e64b543f187e70e161ebc3e793c7079634941b480c31c7e0d4c68255c18a9a1312adfc7cf0f6556f623c847508ee11cc6668341193d56ee2db847908e60f243ea874f0eed56e624f8564ab4f11e423995a7079256de3e687bca5ab11dc23992d48e8313dc9e386390e161d02adac47908e616dcada83c888530cd4214449984461262adac7d52b671d3c87f4429885236f2ad8c20f1a9d500e23b847307f618e41959403084d0da623c847506d110a66f384c707f60cac3d487e908ee11cc214446788ea11cc23355af835e33ca1ecc47508ee175c1ec55ad80f20072233c68108cd56ae3eb87e2ab5301cc03c8756ab4f11e423a854306cd4f1e23c8477278d0da60378368a9ab0c8419a94d4ab4b1c0424655a38bba096aad0c63f0a411be637c8310ab3f0fc4698559d8a860db2762c3511d894fce2ca846107824fcaacdc46305de4692898c15b2261566617f86270db5565e0b0848eab2b1b041de509ba13606b2ac9d16103095646316841aa73713649cd5307820a4c1c8b7558f8bd6179c36d558d8c521b6c2f5841cab17141c0d555898bc2177c36d558782a20bc4046811aab0b0bb418555838a6e1722ac0c6fb223955fe66c82e3188947e605291f8aafb16640c88716aaf7188c31084c4a9a315dca6855798a760aec0c381e08b7f16541e285bea447055c911557782ae02843778595078a47d2abac3412ae7450cab8c143077949ee29b93b6a1eb49ec87a90de8c971924325851505361dd4350858f0aba4832911d223019155be16281d8aadb167cab5c7010ba155a6379869ea26f0d049a247698a2e1b9c04f91370ed244d26a5c6031a95559e312841a80af0bbc6bd405580ae000402a55658dfa1232aa0d01907ee3fc2a9fd53f2a8206fc0dc8ef6aac7143436d556181863b9aaafc6fd0925557695b801d015e00f4129555b82e609521cec32506420e72822c3ef2089490e0ab830a9a571394695858c8197490c0655559895212cc2c6538b878a4e2aa9fcfcb2a7e3c3aaabc58b0d4d55560a882f1011a4fb2aa9c54b0b19172e36486bd0b954cee292852f0cc942760c88f5c8ed742747eb42d1857a4932091c6c90d7a173a090c2df03ca1bbc2cb81210486048c094933a82431dac8a6878b0f2a0b440909224800f001c6ee555182c2553e37e8568aa9b1374259854b0eea14f29f9c6ed02aa4fca522c2e31489547e191951eaa97020c00e55499512309c1748c60a987291c58b82e915fd2afe1718abe989f313ca61554796722d0c22e8a50949f11845275545899a4a8aa7ec4d32545468e0fb91a2a647154c99154bd8aba53f2a5ac6e72979198e33194b4aa871be493954698c5651a296dc67325b549a60119268819f135406754678c56519a9fec63127f94eb628893ac886711d421952e388ea4b8a689c4791a2555067b481b11e3954fe0da8f5aaa3f142426250ab87f634c2854c63d0c7e4072767d0a92a3e42ac1098ee49d8b0e04a5f41c7838e1d643cc4ec19d8a088c10c821f1d813b168538ec5042a3b3a853c221214d54f607b814caa773c646988fe6aa73453489a55378682393aa9ac1b5255d54ce6338a8b08ae3192138c06504e1023e04787a299e7136c6795531976e2f0c1708a6aaa5f54a47ee552d89d20632a95cf19200e06d47b255299e2206d47ae4eff8bb23bfa57ac29f15e92c06083810516015476a8e9527853a0a8c611450b8a16069a906d20d29ed480637692010b7d549657782e1148516e637685b909154c8e2859322aa473a8c7e581bb1eb554865648ad7053e2b12a8fd0a9042a42aa8bfd01b1d62070478f4c2d909245fc7314a81950230b2906d20d29e95466a8c9224aa3b320c1508c08aa372c4457b829f1681546690691fea7d701c49f54f71804e3dc288fd49d16f53dc61fd915a96d32dd452e82e116d109c613880d2949f114c5274eff87fa456a77cc17502e2) (q (ReplayFast.packedGroup 6 0x11cc65c47d98c9611dc23983671961192e325836708ea11dc6ce8cae8c9715a409981350d590d9e01d87d90c6a0d9c01c847708e6211c3f28aaf08ee11cc66c847108ca33b43f3859f2b12192c30847e788ee11cc23a8ccd0d6a04ac0928cd519b217cc1b7922d0fce31142f182e90c2225dc275941e8fcb0d9c23b8473108e336423a8ccd0fb218d401c81250d5e11443f2855d280e178c557836f0fa23114429c2e924ad1f961b3847708e6211c66c8475199a00e42f986b50256049442984eb09be452c66a845106de0e64557808712ee0ba4622810f0fa20f943f24977a61245e2429c4510fb218d401c884706ce11dc2398cd908ea33342f986b50c2217842f1836f245e113c3e88be5155e04f462291ef05d233548bc8853109a215ca338781229a1e7c60f8e7d21da2cc49398c70908f11d4239847706ce333401c846b08ea11cc23b8ccd0cce0dbca1a85e30fcd1fe608787e58ce60b623ecc03b08ee0d9c2398aaf1b5a00e430582bd19b21f64177831118e11f661b3803b1b5a11cc23b8aaf0072182c66c846512f218144bb860d1b4a0af423a8ccd0be61ad4357868d10ae1e7c1b78757026a02b418a8a2f248631c22f3c5b71bb50ed6312914286cf0ed41b38143007211d423985e7130a260c1a08d4909d6137c1ac464b89ca137c2e445e786ce04d42b44429861a211c32044278d8e10441d843b5876a0dbc97643b586ce050c36783b50835104e25884c30c210f2e26f861086cf00e41b392f10796178c1ecc3411b790f2e367834128a10df61928d3a86d30c9427295c086cf42c4364836702760dbc20983b886cf1b3c8a140398072565c1e5846900710d3636086bf2ae90cee25a84b9069a35a201cc3cb06d210a46f3847708e60cec1b3837d1ae238b41ec832700720d041a189770cd6109c3ab86c11b4a179c66b85f519b211ac35145e786821b043678e2d0776194429d93ad08ee11cc2cf8cd517ca14ec59886d708e20494a3282b7183e31c496d81910c9655fc6c14427867602c423b847300720d044bb83d9064e0d1400e403987b20c9c19d8de707960d9c1be8e2d08e211dc239835b0ff20edc1dc84410d9e1b5c09a81430162450c4bb803887b3379c1e5836706fa38b419d8d051bce0f2c1b3837d1c5a0cec3f38451085211dc239832306820d0c4bb866b07622abc2138ca086fb0cec23b847307b20df2213c47708e625dc09287d10eae31143678da528c251e21bec37d067611dc23985e686fb0cec1e5842908ee11cc1938427067611dc23983d886cf0cec1e5842908ee11cc1b3837d07b20c8423b8473084f32c41ef89671ad10df623b847306760da41b38de706fa109c1a885e79b7a32c2213c47708e60d841ecc34119610df623c847708e60d4c1ab93451c9a39d41ec87d90f621f9419c9125084e13c46c8863d24920734705436786d2379c1b3837d06ae38fa1b3cde708520f2c19d836706de0c8423b84730bce1fe41a0834512ee007433593128bcf11dc239846b194e465466c85e70bea36b415e86530ca20d4436083b6994f0d0498086cf076d0df66f383cb06760dbc1b4847708e61f9c1c7837d07de39d468683511d8a030c6de8a2e86fb0fbc6a2436786760f2c1a185a706de0eda19dd2d508f211cc1e58de71c42324468a83f90676329c688433b88f211cc2148369079611dc64c895912b638c41be8c911bce0fe433592fb07be131429f8d1506a211d46a68e5b1c9200c419d87b30f7e0d9a6a6c3cb1bce388468a8ca788e611e42358ca71951345623c847306d20f2c7108e3106fa32446f38d151cbe0fe473d838f071a35342358e830186007c65495a70ac643d297dc44f0276105c1a88e3f87de39d21bec47908e63244710847908e6256c4ac847719320f2c1b484291bce38fc1b083ef06920d1c1be8e749c7f10a423c847312b6256423b8c99079638fc1ef92d506ea131296ac47708e611e48e78c989c7f10a41e58e3106a211e4239895b12b211dc64c841506ea119a1bec3df098a0df400e4e3188e611e41e58de7192238fc716c3fb07f20fbc718843d1c5938fe23c847312b638841ad83630a0a2564214847719320f2c96a83df098a379c33592fb021a11346538e3ea6171bcc15e8650994f114423c8473192211dc64c812b024a17d46538537194a0af454d914718b60bbca7652fb88f211cc4ad8e2106b6256423b8c990692007296ac47908e6379c21483cb1c420d8c1ad850508ee3264648895912b619ac223844f027610643128ca70bea4bec6544e219bce0da41e58e2108f211cc6488d7106aa11e42398c9108ee326407592d4a5f711ac1e552d59bce10a41b483cb1c420d6423b847308f232644ad89590836559c2338ca70bea38fe6548e3586ea11ac2ba83949c4311e4239847719320d4c1ab8c9107f239ec2358ca901d6559c2fa8ca69ad336941db83bd06f6050cac884c4876304f41d8844e879711e423a847708e635a41e58ccd193e56f46dec417082a050c36783bc879711d423b83cb1b7a55446684dbd88ee11d49b283cb19a638fc6f343cba6ca35a46f38dbd1c4238d41a083ca9c6b553c31294909b7b38d46b484190266553c20a93651bce0d046de4e3588f211d435f86cf0ad204d471a8757191d38d66b486bf0ad204cc20b83230c5a18943149365085238d46f35275a5a6) (ReplayFast.packedGroup 6 0x5102985c4692b2d293e5279546a6131a6c34b86daa5fb563c1f352fb82aa115c8e252f785c64e12923c46302aa491a73dc323068e506473d52f18a92152c36d52ed8b1215e426252dba30a13142a790e6a5af1af42f852d58de61952628c43d08dd2afe1dd8976950752dc55f8a8305de314255fc2e1157d2e264f08b8917454af658e83c3167d4ab636786c10ca94a26301860909892cd6212841f166940fe81f83ef20854a1610482050aae0b62939c00b03d9495e13a8652a45b0ad49b94ec58a9e3b128f6c1c9031926f64df829f1379477e588829f15ed45e611d8077046505061148140a1eb08f49d65097839246a20f7c6bf0d9e1742007c2c9001e07ba762ce41040e01ec1294e97a75a1d748fd90fd23ad3a0e15393728e83402c1fd8fe6815b02b43a04e7d81d639ee3128418824b197c0924e7582aa115c2454e638a9e08b46af4e5f8df614dc8f64e5b8afe1bd48f34e4d81d24f0a0cac5d90329392684b918890b7216c78f821d1dc903c631880f09c7f07e433882dc9c6b13e49d543d7805e38d218fc031063e1c2c38483d7274925de4bb91d69c6b06dc02944ed89da0632718c23d1cc538b60d590e30082439a710c16101d20ac49cf42d18c4e0b42705c46110c5032e0ab82eb011a032a6f5c25f23a90afe15f93729bcf0b84913475b843215ac3ad91289bc311749f64ddb871a1a821e9c06f07a50cc61fe83309b5b10f49c94d918f3a1f241e2859501424a1405083c50f3a1e6c398882d018e16fc043855d0735360e00395889ae311fc95e4d69878a54626a6c4e903c135267c58fad05923ef26a2c6e5020e11746bd4d3b81424e2a68ac2e1244e041499c42c18dfe0b041884d118d063f5a686c70306213416336947699db55648cc4cd98a16438c2e84b6b878e2dac8b54cd3836206cc7514cd19d2e3d6a667c60b0ca5333631386548fc713543f14ca581ba568a651c0dd1bd6568a299c4cf02fd14a629485330989104e2098276981f17d46074ca1aa024e4c13b47e3804a08843f14c45896612ac29e4c1f87460dea60ec4b7095e14f2556c4b9096214f2518c1752ab525de87b875c9097393c9d693fc908f0c0438085a10db51f9e31382948ea3135467d80ce8d73182c98546b5853a06447ad419589f209ec0dc851d102a1d4406c8195001a096a357c22b2a59179e36a86c30b9d11c61ab8ddc886b4bdc425437baa16366a1b3c3f50662477ca86433b89b210d4a86412b899e070488b92ad2141049622d92fc80af178c8bb403980ae422419d80390be61ad423c847502560494357836718b20dec2388ca3191e2a64177944888e311b402b437bab2e015a1b3c05706ce11a4247436782c2015e19d847908ea11dc2398c9f193225644ad85e70692192c23c847306760d9c23b8c990bce0d1c1bd80eb00ae10644ac895b08ce11d464f866b0d71015e23b847308f20cec64c803906ce179c1a3837b06a2256c4ac8475193e178c26280571c6a184202bc47708e611e419d8c9900720d9c2f3834706f60d4454d835508ea327c4ad89590cd611c409586af0c92451c8a28c5b026e43cc2a885491c6a0e541cc8ca908a2021c02b46b986ea113a1bdc47908e60cec648847719321ae4312836708ea327c4ad89590bce0d1c3358349153600e42f986b50256049435787e70c96182c15e826d1952451c1bd47e799222a6c4ad89590be603f432586550c1609b437f837b19511ae62f3847708e611e419d8c990692256c4ac8475193e192c35c47e584da43f23ecc5df08311ae623c847306760d9c23a8c9f12b6256423b8c990bce0d1c33580390d72112c23586110bbe45da35cc47908e60cec1b38475193e256c4ac84771932179c1a3866b0072178c262934b00720d9c2f1861108e611e419d847508d6327a337c46b2625192e086801c8bcf11cc19d847908ee326401c85e70bc6177c20a45e788e60cec23c836712b6256423b8c9908ea327c01c80eb2642559c35f8611239e1b1c262846b0aea1a92214c6250dfe1952213c3b10d15107613582d886cf00e42728de10072137c2f3833b0072139426f847908e61734652433b86760d341b3437ba8920b64627436786ce0cec36086bd00720dbc9d9837a86cf0cec21486f7084e18d41b380390c2200e426f84eb067610a4382841d084e11d423b834d18de0a8c518836288530cec23a847308ee10a220ec33b08ea11dc239841d08530d34666441d884e11dc19d870108ea1074667870518de10a401c864b09ca3782325c33b0dee109c31a83670c2200e2214c0390be61ae409286af0b6e10a2213c33b083a11d423b8473199a1bf4668441d869a0cea0b2c165091d0d9e19d84270e0a1bdc37e841d0072179435f85f30d6a11d409286af08ee0d9c6698c6f19a2565c228866f0c960a6c14f9267183919be23a847705de2ab2325c68d251253121b3c33b0072178c36086bf06cd109e20e80390bc60cec36086bf08ea11dc2398ccd06cf0d041b3441d8072178c19d86c10d7a0dbc1bd43b1a5120c2a1bdc3b707621d5a1b3c41d07790cee01c87d90676178c1b383411a490d9e325836708ea11cc1b78cb886771f6401c833b09d6137c96b433b8fb21f941bd864b06ce11c4239896706750dee1938325064619ba19dcda5067635a433584c506f61d5c0a484270db51f96325836708ea))))) (q (q (q (ReplayFast.packedGroup 6 0x25a2260c2b7289213044bc842512c1130646d896109820bbc44b42b7a8921f3c389897f12c2130447582b70035130619083270982414c81083ef04da4162475c2ef11b711b44c047138f9e236c84495510e252396190832307da0fbc20190808e27006c17582ef11d6267c389892e91bf1e54a7b48db8f9e254c260955112e1130619384c08f9f512422883270f9e12bc4a984bd09830fb41fd902504da41d225ec321064625c44b48d2f00360d641ad853700ca25bc8d2887e895f12bc4b88d2f00360b8417782eb124225cc49f88da895f130425784bd096e107c4c98d2f00360b8417782eb1252265c49f88e48f9f11444bf89791a5e006c3e782e105de0bac491898111be24fe33486f30c1652b23e7cd2f00361bc41908323129e25543e78975020e24fc97d47cf82aa0c9419387d1124651e43e7898092a70c84191832720a6100c827494f86460c944a794bf1101253e8d2951912f9252e0ae9170928f4f2c921493b85e64b8c49d493f8782399c4be493b8f3a43b249cc325064e472449a89230fa225d249ac153020e046248dc65b0dca1a32484c1b1250123ce0de9280916f4cdc1674897a112006a43dc08d1af51de601484db1c720f7212ec0dd059209743bc91288f770e8c95187bb21bd21a6192832712ca4b3c98d844712e604c435e849325952106697801a8f1718741e39296873b008426a8cfb03010c7e9a78052862f1b1c35e865085631bcca79412580e2151ca8840c78d8e1a8200dd4910562254c00d8321064a049406392470135031e0928087018e252c43d8a1d11e6114418b8d93128d04961588953024a251c236939e862f0ac42368952824b031c4a5887b143a23cc18f84511b260ac44a9812508d624fa092c87b143a031c4a593ed02b223cc2cb845124020494376916b25620ac49fa84c91caa1ff48a6871709f245cc2a287ed10d20c5c88788970cbe210218fc0c712960ac44a992cf073a24fc2ae93c71235049643d93ed02b2031c4a586ed143a23cc2cb809f0562254c434831708a248048b593f51c321ff440092b1099213dc8a687c50fda42f48b9923f019201b42a3801f221e15ac235881f112e24fc49c831f0249031e158895306420c942bf839910f60ac44a9801b0f1611b44a393ed112e054449c8a1d11e6027c043809b2a3224d492d88b7018e1cb48a6957d084a242449d8627129d1e2e15889530afe1e2a9f6c3c70786252ca8c89349277107ca38893a9ccf14dc1ac491b943a23cc2cb887b11b305641e3920085630ac444b478b86420c941ca42b1a7da287447982f906420c94aa3894f1cce1b7caba9571128e246c174955b10162044426878b25262364158815110f60264a7383970aba114434742b19236551c4a786df27da55d450e88f305f2399cab889472ab620443c582cf04ae204c082954f064a0c9c39a80df290224ec07189092b0624fc23484470d8e499c14c82b1002d560e50e88f305f2551c4a78e670dbe4fb4aba9571128e556c409891b020a553c39a94811276203c22e92e2aab711d423c893f1b3a24d248dd55b2a8e253c36f9575143a23cc17c8e67064e0c9448d87d1127e51fc49c548181be5202abfc7c122e54fb619283270cba4fb2ab8d5472ae2253aabaca1d11e60c8c192858f0b320edc49a55718846556ea24893aaa9f28744798323064a027c052887b297e24d2aa3c9392aa2251c20f94191275546619183252749542e1d1906ca9db026411854eb8156492aa5bc3c12401287650e949186420c8c032835a8dff1bfc18851f581420f142ca851723e952061918327082d51de1788ed6a8a31c0c8ee53858ac64e124cdd45113261bb44cd54518dce1ba44c74a1da45a287215bc2b70e5d4b3e1928327259d49b693690c0a5974b2c232846312d14b2e44e845f1149491e2c583948e131c2438c80529ccf0c8c193861b0c322424733893a943b287443d8fab126a0c841929451128e0f0c96583950aba160c2bf88d912a6225c2319246a5973eac49a887b143a51444a383c308a24b2c2ae85830afe23644a99247112d519612f8276a48f0564371848b0ffe1ce4192832705e2561caaa9247020624fc32c844ea8c31becac152cb9f5624d443d8a1d28a2251c1908325112e51841cc92cb010e4cc44a9546180360c84192809b0731514643d870128a24474236895308d224fc44b84510aba160c46c95550dbe55444a7545180360c841928395072e160c04d4a1da8062872a26c53b29d551261918327283f03ac20b5403809a53a250ec87b1296287445b8069280550663129470a8073eac49a83c51d512876a74894b10f63eac49a83c50142013450e895328064d944a354038f9e24fc0ac80c9217a20048b593c788a624e23e7c325064e199c3e74a1d929628740d78321064630741ac4a1d809a3eac49a8a1d278d3eae2d58faaa78f01349e3803b128d4fb648d865b0fa224fa9e3c0a1078a056406490bd1002430444b4a1d864a0c9c35e86c10dfa1bcc7d5894712a624d40ac83c30142032485e880122d628742288447127d3eae1918325016e0efa7a5c0fd0ca51aa67d586a91e953eae108821f1f554e962cf83b6a19702dc86547e784be1f9a1b3c4d706cd4e7e1908325072d148e25484b50a46474a9c5c65b230e1b7c2fa87ed29014dde1538d0ca6971d7498c5339855a) (ReplayFast.packedGroup 6 0x260c451845b12cd226e4a988a108a6226a4a9c45708c2258a481c2e311a92406480888d05c22352480c2df05d6224a473c8e712920b7c49548ff82ee05d416a82d7027a1b2451848fb82ae01aa47bc2e3248523d605b85ab146123c618492b702e605d412688ef826a4dfa468cedd04263c6225ec595078247fa184c8ef061223440b88175111e12f4a7c488f82e205d49a044bd91de0c242588019097e12f42c6867707263f6c44788ff013523be18488d1245a23c416f82ed11de1a4c48144bd911e0c2400c809b072615fc9c1890311f6118c7ed430982e205d425e830890a305c40ba8233046215740438de08613223c428869311de23d491688f112021bbc0bb817102a60414170827705360c243ce873b12a92146481922d11e2223c177815312a621443ce873b12b623bc43488f708ba24d24add22d11e20bbc0a9810512ab045404394d892a723d40bb8171053609da47ad22d11e2252c48188f505de223a47ac88f1296240c2f9922d11e223d447b8953129d23d691688f11202252c48185f30dde21a4477865d11ea1a344a9c8570f3e43b247ac46511e9253e22e891a929705c40ba89398b1608ca491c1771f5d24860b98f5c922705c40ba94ec921b1b849c24869821e21a247fc90311ea118494188fa8d2705dc0ba91c28d231a4c355869091d7136c9ee48e58a0e07448d048c182b60f042ca872c9177005c37d853723a522ae8de8b22914b13e426781b50a39227e3118512913b1b949ed8306912f0fe41fb83eb2109221622d846508c2338243fc15502a60544509486982ee05d433982dc9083118c34747cf802e02c405a801c8e5b1bbc9fb47138df6479a260c6fb27a912f62c18232896f334c66844af8d921a8a1e8c18703ad014637e8050864f0bcc0838dd0863f008c18f43258cd246c2191d019201a0fd47f5432188ca3f6a064c6f525c903167c58f0f042a3f3200dc2e9238d005ea2480170192559400d80c50646265a062c01b002e0324ab28969114a03141908327259e26141e8845b21060fec305908e8647005c0649565003625a445280c5064e4b2c420895307da41c2064c0172b2e006c38980c48037031420f842312e2031420f889d018a107c241801701922104697801b05c20c8c37989210c1619a43514323924603120b3c45702aa1b8ca2540c98192115c062841f090612f2064c0c5083e120c00b8869097903164b0889f002e0c9419380c512f2059c0b084930036557c36e86bd0dee054c4bf8447130225d417784650bea512a062c89f002e0c8419388e508c2031484183fb211e09d413684c120e1031644f846111ca005c19083ed07de421c13a826d09824152035c5951ad1005e44b80c9115601ac4c7801706420c8c3e74017810e0c841918325095e2304a488885114a0544697835906b6006c28a804d2aee256c7d583b911fe005c04e82d1018a244ca9c872c80d722aca2484b7083e25bca2484b7083e0324043845106420c8c1ad804d00ca01ac43f48ab86420c8c7338897289212dc389944911d612da44bd551289212dc064808708a2225c4558469211211b44c4801b133e25c40838153230e0bbc92e4897a89212dc0648087084211a4844846d003622744b9896505de3512440cf0f21ba3efa25bc88112f212dc00d8d2f11c9220644b84b7896e11b406480871302227c17784691a8a25d225bc0c906420c9c4bc88e512c212bc15e88bb096e0ac4305862707b60a7448644b792f2021c2288981113e0bbc4a794e912aa0194998888087b740fc1fd83ed208d09762ee825c81bb460c20180dd0bba56ac1ed40c9896e0324475944911c923ae20f842312e123964b0842512fd12be034944c819334bc00d8635096e120c0648451057a09d449c85150a6e239420f889d095e12f2472d41906460c944b0889f12fa23ac9f982ef12aa2604a8283b6896f12dc472944912f12396064827512d20c8419388e5202624fe1fd8fe8925f182c494c6f30d421b1c35c40c9925e0c8419180c91252107c21183590a6e25c2494c0c9096e24bc190832306b214dc389c713132503261908323125203241ac484185de2102494c4b7125e263c20f896e856f1bbc2e040c9896e24fc4a588ff125e0adc12b8321064a0e64a48855d183a14541908323064a221404f835b009a03241e2895b07720edc09e81430d9e1b24494882b0b7653d4420899a92530c94193844f130a027c17c8c1d08ee45348b9824503c6063c16e82991252244c330861f226a202c460853b133503262de88310e6203240a888a4929712dc49f85151f5628744ad894b110a500cabb4c1d8b2a165c4ad8fab11fd24fe28a892f08a20c841929491127e4dec5b5493f883e21fa49cc32106463d2c1af492fa89224bc4bc84b7a8be0c8425b8323064a0e64aa8835b06b201a48cc492f92c20adc12b8451084a25fc8ea890d113e1304420894f12aa53a40328069110222ec1e1829d226123ae0aa842512fe34bc00d89390de2253c39c89550ffe122c1e1945311011306697801b05de260430582bd04ed0adea2482b70982227a46dd07507da4162260c2b7098223aa25ec8db0979248e4cb841f12e523ae452841f1139236e211896889831304210889c8983554445542b789820adc31a83210646517c3e7c35906b601a460e44c1856e130421187138842)) (q (ReplayFast.packedGroup 6 0x5dc0b9806b11d224840c8824111a603c446e8477014b1864405406b915e05cc7ae830902e6064416888d2806b1d7c39982c71cd60c24a2f87a1006a3be42ae8fdb08ba02944928919125636740a9859729de2474035851710e64ea449640a588ca24dc22e8465020a1574184815321da1e743ca879b0f1220b48b7840f048207ac0528d9d130d103e0b881731df63dd41c18d311ee507ae3e486e5061205dc0b98191048208fc052891512ba03c423c9237075a25ec207938c814b1b940b881732a5216ea01ac30910ce22d445988c30dca054c876865d020a165c68a877b0f3a1e543cb81eb08ba1f248a68789107622f41678d9d1df222e42ae8479014a48dc1d691f929de1a2c9c68035099613ea3d0c17102ea3be41c982308ef743b43cb883b0dca04140b8817525ee221c6bd475f8e660b1c73588ed12621d7c0b8817504663f6c1c38fd48ebf0414399895102a611443af89170f42265422b898b0f96257c3bd83c311121fd604c94528f970dbc24290608f4305dc0b9848f02660a6435f848c8ef70c24052859905f205dc0b992bb1a261f2c06f879f0f420a423afc8cd061205cc84e42c78e6605dc0ba886905ae0b5447a86590d7a040c098877b12a2233448b898b115a0a740a982c70ebe10ec2288457092626523afc7f70f3e44b4a7b8995092a2672163c77b119a23d448b82c706120644399895102ee05c40b981750d6a1d7c7ae477b82ee05d416a813102060b5c35e88f5058e1ccc184817102e62144445889d032224e444a894d0fea1ad43afcef71ea23d64894875f21c21dec3a28273100a3db23fac30910d222840c8817312ae23841c487f491c321a416384c302ee05c40b981751f063bf47aa8f6f09aa151447083e71f01255e1c58f62929b05d449c94d711191fd624988a308aa1fd49f7923a900b4334402493986121ccc0ba8851111623d444e819110d205c417788d7127a117449c823102e625341c98f66929b0b1c0b8817302ea3c047ab8f8707123e0c89490e10e8a0e3c6a78f7e92731ccc17788d711ff05d40b88d3891c317746d38e3c913b241c1778890911722d4177888a90a31ccc18488e1113a064442888ae91c305dc0ba82d70cb223d44348171120e234c487889102a6117447f489d82e605c477d817702ea3d4c16b865910d20b1c399889d11c2214643488b5117a222c372815310a123fe6a288872519238639982c710d205dc0ba82d705aa05cc7a9813102061af418488e1112a2284372829d060e1e743ca8793229a47e447f87c1247523fe22884550926228a470c17302e23bec0ba8f53058e23847be88ff1ef20e1c1c68f751ee644a48b08d4e9217054c94648ff82ee05d416a813105ae1af4434845108c61174249898291c305cc0b88733058e21a40bb817505ae19647a98efb1a72227646b88af11c2223414e845d02a6351444e928b004a1364ac990c891eb05dc0b9817505ae0b54363943691e305c40ba94f891cf157411c48878aba021c11c48839126023443947339a5e1cca43ec1b31d4921c604d888e8f430a6c182473382ee05c415a929b082510ce155817702e646e21d4c0eb2acd0c4e37685950e664b42184c30911060c4c992895b12ae0f0c4a688868627220c43e8309062605dc0b98175264a4adc897824d10da1b3c2c786c10d92221c04e813d026a4ca416e92710dda21dc0ad887310e211cc4b282f702ee05cc0ba90231f4625a47bb4313875221f4184817302ea4adc12686c1026a10cc18988b488670ae40b9817129b50ea64418159017611cc43e830911ea05cc0ba86f111e20ea42198961243e23fc95b824d0d9e163c04e932912de242a219c8f102ee05d47d982c91f250ea6163830302e205d44ab894d11860ea417188e7127226721d4c0a102b205c40b98175256e0934367858f0d9204f40a19329122a0ea414d94da87531bc417987a122621e7422887c907560ea419b8365083611344bd89870c3e038c21948f18612220c478817702e605d495b912f049a1b24a50892a92af23d40b98175225e2572478c6f102b223d44789217243e23fc48e886912ae115c44c48ff88a23642478c8f502e205d447f891d11e22354a6c8233010e15748b248f182e205d447891650432087c78448f182e205d410b821d1e11220e478830911ea256443e88bf129a26342ca847902ee05cc0ba9325256e0934441895b0d9e1b04364809d027a04d499482dd1222249c4b79271128525be17b817702e605d437781571f663e4c7b289698596259e166827d04fe45b24a6c17302ea44ba43ec30902e605d4897830911ea4c944b3887d12b6221c1e1895c90fb0c240ba8173049a04d40d781712a562ab49ab896706124adc367932902ea05cc126809d264a05c443e888712922454378829d227e0134911487d92ce1bb40b881732a5614541848175049a0274992913f1e323d9402681b11f8a21f4911894c92cf0c2499281af11e223d40b8817312b22634441895b227e3c647b2952b009a06d45568d2f2aee250a4a6c8f1061223d443b893312861bb40ac82bd23ea2532460c0a1244521f6478830911ea220c43e88c110ed256e478830911ea259c4ad888292cf23c418488f5078e0f144ac496590ee21cc170886a92c70f0c90b4961a34a485c4adc3c110f92556231921692a7056ca5b489b9136) (q (ReplayFast.packedGroup 6 0x211a120c6211a9508fe01c8dcc815f005c11e8309015d05560aa91c483d71174a2541e98c5652ca0f3c4d5104d07968fd915482c712dc77b8f0f036e3a2a084d5091e31037e4688f92806b3b341088ec2803300d49b28018815b487c8a782448033006401a858b1df20066056817702ea00d48e1830902e6006446a888d11c604140aa81e512463d741668241047e042446980df02c50426184823f048211cc17c819112ce22bc378810883cb05dc0ba8035238624040b1d29b11ad037e239830905f205dc0b986f1243e1e743ca812f081e202a00cc0ad02ee05d401a91c306120794493817702ea00d48e1830903ca224c0f381e902e2006406f82eb0422085c48c816301363b0a06fc17502e253e40bb80352386223c06f838b072215fc7ea8fd112563f5c1e0837a8213550c46b40ad806a4a6c084817702ea00d48e181eb015a235a0f5c94b006904260bb8175006a470c0f5827d0212246213ec20f02ee05d401a91c3003209f404d88831d9907ae0ba81eb05ca3e3213ec163006907ae01a81eb05be4a6c44a4109841e05dc0ba8035238602b64808f8c806b006401a820f050221c4056845104fe09f401a830902124e0c14c81e51126119448f4299896212fc01a820f0b1a09fc140827d0e6605d47d385631256229c4a4916f266e43b2084c0ad04fe09f401a83090212224c231892683d705d47c6410983ca05d41408f8c815b09fc1408035061205d405692bf112502b6084827f050209f401a8733061202b448c81e5020a4a4c3c7878d0f121cec3b7884d2b0e243443b894924264f9c49940ad806a0c2413e90ed0f2a45343cb87650f124a4c056879d0e7607ac140803502e23cf4109811c815b042413f8281006a083c18484b1097e05d47d293e7123a02b47d382270b1a484c44140ad84fe09f401a820f02e200640ba85631d8224ac04d83890159042613f828104fa00d4399830902e205d408483050e6600d413e828104fe04241848175059624640f28fa503d70a641c982c682130c2444a88a11126196c0f29251021204843c7878d0f12229c3c9876f0f2a10ec9f381eb06ca02b444c4305927a249437281e5215e529c1108f068597041c140827d006a05c40ba86e502a60c146bd427f850209f401a817102ea21a447a827f0596243c448815308ba3514182d0a725150b2e209817702ea0b5c35e886904fa0c1c228920b060a118c165430782ee05d416a80350532021c13f827d0dca040c16b8659050205c46bd83070aba53e2183c6e5251a1a3c0ad885711461e7caa88307053e22a2209c0350502083c00c8870860b228422a88a2859711744c1427f853209fc163c8f1006909fe0bb817505aa021c399889504fa21a449e845d11ea241c098810305ae1af432c828106120be40b983930926409c7d28f79128609fc12086e31a310a66140888f00690a0613e80350e660bb4178889484fb00d4399895104fa0bac456427d806a0c240ba827d119a24840c8891711ea4afc498427d857205dc0ba8309006a0a040f2893105aa09f4444806321650a060bb817302ea3d4c7ce8f9f04f646e448b427d806a0c24399895102ea09f499e893084fb1ccc4a881570612027c05d8035041e0be40bb801902e605d443482d511ea262c0818917013622b423a82eb011a3b2c774827b04fa370418241eb8dca490c876886a81bf05c47884035806a037c15d853b2775037e0b881770572104a01ac733061205dc0b88175058e00d406f88b511ae24640f582810322241c16582c905323c12165c17702e205d4786829983620aac6a4428182ee05cc0ba8f5105923d620f5c73303d622d206fc28112260c2406f82c70e66130c0bb8171096212fc0b984b902ea23b446a84fb0dca3d746db8f111f1a064412081b111a60c1c078879511ba4e3430c82d128d50a0606f8035058e1ccc14088ed11aa21bc27d86e502ae490c6db847885031ccc73581eb82e205d411994d902e63d747888f8d2a5e06cc2a380711d4a0e441aa8fd71fa2307c7e940df858e0c2417c817702e605d446688af116607ac372891310da3d746db8f8d1f5e027c0ab88f704820b2c3ce8795025e4e3406f82810c260a6445844fb9206235a01ac2c7006a1ccc735817102ea5364119838b1fa900d601a888c88f31e743ca830905f205dc0b981751eba3e347d78191048208fc16588d3271a04bc207c613293d07ae46682e3116501ae85f848a806b0b1c39983091cd61d7c01a806b03d604a408289191166249c87684630f3a1e5439d914d081e1acc122819108662412207c17102ea242c2ae8239010e04720f5c733058e39ac3af803500d605c40ba81eb0f3a215487688b51232250c32e86e308c621042ae8239061205cc219890703223dd41c48f7883d71ccc1638e6b0ebe00d4035873b03d61e243ca884d21da05c40ba8919128619743719277110e21020f5c73b0e660b1c735875f006a01ac0b8817503d6250ca72927683d71cec03581eb124e118c69041eba1da1e5c41d916f0cba1b9439d877b08c622fc0f588ff0d1507ae3bd846308ca1a042f98153061205dc0b8817504ee045404382390b06103c4c68191048253bc4888517055a2642035c8d711aa238c876810508c61e7439d8d20806b1d7c39982c71cd600d446b88d50dca43b432e87950f1245bc457830905f2) (ReplayFast.packedGroup 6 0x1b54361847f0902394c7428e6508060e8c1ab8ddd0b9216dc64d4471a7b2240c6df80931bae0e041c78809009a39dc72c8d0f1a8e0e8c2a187e321be35bc4ac87af1b1a207c0e491b5041e4a7c23849039206001c6df8e7110120d4c722840307de11c40038e710d8611fc36885150c72193465a47b7878e2c6a3bed0ff07c300949d74007901211ec23f848107c224cc717877d1a66255c713800706aa388c2018e2b0746323464c895b084a3272003c9330f6e37f46ee80070372202436186d10caa01a448a47b781fa20223bec3e1126638bc40481470da200241aa8e2304da03f448c82950efa23943db83191b09256e0498dd708f611f4305846e92b320240268d0f1cb239a473b87b3806e0e8ca1387b2926720240498dd706ae0f841a9838f071a0e046ee9401001211fc2408d511a7a35046a38d011a6d2026499829b1011255e04983891bad24ce67b8db1057a255c49980931bae1b2c361847b08fa0ae4139891508de35e40e081b30d4215fc2c28ddd236e36524abc5f31b620af40498dd70d961b0c23d847d057211bc350838d0afe1614a1f895186b6141429e494f895a14f24a6d3d91add241e4a58e3b07da241a4a5c3fb07de4f64717494980424f924a1c02119fd24f631e8de892730f0c5854937a1a220da499c26f101124c61518a84925b15c42e7492b84424372493c3ed25392496010802f0366014a2f3c5e7236d245623d847f122a22ac491cb35168124866b784031445247e31f92f2923b195c0d549199bfa051c36882951bda23947088ca4922f00840de833a842b08546a949118c7a456a487c505069d1ed620183190f6a4e72482d41d06fd0c662019124811f355c6bb8d671aca346c6b783190806023a480c025273510d6061843491ff136493f489b89b2508a2ffc21f02fe1d2c3a48829104605ae2ff84a321b5024e4808093000e3774487816b1232202431f8069122209d40da8d629013051c09c8100812711f423d86c30126244448084df11fe226c22886cb10121a942ba88938a56130a404c9010c0e23fa0b5c90508f611f40b546d985465022049c90104e6024c0c786d1028e0a5c482890111fe1b0c23d813908fa0c54a998db105460a743058c18812706bc48088ff0126182c48084df11fe114436586c3122e24041f08d8d06aa361c482847b08fe50a46c540938db2202419b809306b51b6648c81af120211ec23e889b0db21b2c0a386c302721b4413a826d052a247444981ab0026214248ecd81037a355a48cc2731201245e96091b69223241423d847d1221235646a8c90922b11ec23f88ab1655024e48088ff08a21b2c361891506ae024c35249159202051c09c942092272a945508423155124465258b2708ae2c92487c9010c1623fa485cdf11be60e8c6f7490591fe1b2c36184510d4a241448083e107d60fdc71783910706351c72c8e690746391c1a8800891ff242c47f941a921711ec23e88851216114c22c8abc921711f423d8885156e117c559490192162402486c45308b2116c55e857f15712416482845b08f611f42408a9908c2327a485c3eb07f2241e9ec8e78920b11ec23e84811536114c54c4903a7b239a2480c4510d961b0c47f86a3283523fe23d847d11fe4f3c55248ff88f611f46d448f780be007247ac423199523c66fa84031bdd23b61e28c9091d3028495948e38d9e1b042d385a311a61942239cde308e523862b8857b098523762ba858510cd235e03f80ff2a7923561e183c51981234e30686050985160637a8581100a173a468d3ad1c9d23365ea8c5f163e1ad460848c38bb2134434185450bfe20d487080d9001d0cce26b83fd0d021c441994125824a366a45fc639065622f63d487a51052205c86748b9811a4cba45ac23f0e1d22ce312865091631bb42e0488b813e222a39cc7392b0d1cb62cb872c915b13742c64043808e010a454c5310a4e130a453c45d2aa9228e37692289143043c3399486913b043c339936907ca0b6244cc08d24c5225604185590411224e0c7919f0a0e001a448c86f03f23a04261488f85ba053412391e891170f1c0ac91a691130f149e2473f8e7e0cf225cc4b90a0e14143e8c04b003914869b483890fa1034604a80d08a3f141c0b984df0c8e43ccac485570985125e29084970a3d221e2849562910701a4abc4017802e552a43bc01725b521ce00b928890e3005c976486f802e5342291c0170a4521b600b931c8a53005c294486b802e56b2335c0170cd5119e00b84668c97005c3254869802e5572433c0172af5215e00b927890ab005c99d4851802e540a423c0172a0d210600b94dc904f005c9f44805802e533a0cec01703391f9e00b8da48f97005c70347bb802e381202cc01700b11e8600b92f88153005c054478f802e4d423c6c01723091dee00b90b48ef3005c948475f802e434a3aac01723751cce00b87548d1f005c8af4665802e1992345c01721d1184e00b90b889f7005c85b44c5802e42ea00ec0170039130e00b84c4896f0d3401d447989a643ba239c0031aea06e46b0443b8a6e18949db44138d921742207c2ef129d0fc61f8877886f71b9497b42b78b2e0ada198c4d30f750c1e0018d8283d3130c0f441e7842a079a182c4c325cd0b3615687e68597371c6ad42c78cce515a14cc4d706610a06381911c84ff055ca7b427d88f6)))) (q (q (ReplayFast.packedGroup 6 0x34662ad846685bb19b416e4d0f8d8e343a326c8670c99344e3ed858c9a1f156c5924d018ce64ec2404c7670a9e513c40444bf8b0a15d459244b1897e12c42c64cff86e61d5a209c6bd0825052e455814a99f7241c0d24cf7a86a0fa2002c25f00093386180824f21ce010465a4cd3808206aa434c01310d124e649c89be99a30aac9334cb588fa06aa652cf2b1e4e0e8c7944c9b8a9619b4261462d9ae218b426149ff941a28ac14f89fe9437286c1e08a2698a3080426149218976248221ec43d2819307e9a2940c983b31441cc4c199986332c2318aa8966b2b0422f8aba964b18bc31584c2964719ac54cc64b089915562aa831494633b141274a238a9e130a50ec23d06120c042a782491319267e36584c282830504255818c81af04dc0a480d6817301ec05c499d95220b946174997932e18fc31e907e8ea71d4c40c499b90ce193a188c30f062204d49554997a07a18e481c41958c7606524cac47f0d8e4b524c9c0750135264637a88550d41263e27483d4931b260c2c6447f8c161bcc35040ab803202ac23f88769317262c17682eb155511fe2d0921925d211fc731498b98da0bc45454989839e46da290c0770ab2462c290837e930f4c1417582ed14ad2616adf83cc8ef30e443bc875d06b9260e43383309303098c13b497f8d321b0a45ec63907f622f4934477b80321dea07fcf3907463cda07bc0ff01ee1b424bec4cf0a36367c40d42a985524f5a4bdc02f09f2383a3bdc77b05b525e69db865309ca219a4bac019003925ce0c684e3288525c634086871fc125be37986650d3d25a62ca921092cf0bf4368801c92cb53ec80449619e323b7410e8fd681ab04dc0a480d4888f19ac223495f8d7e1b3c2e7495d9f223fda4add04d1f991df6110877c92b31b4c3628650823f150c08f407d810201f42f3492d8b3624b23adc5450eb5071e0e3830c92af19ac226431d8a860c7426885d72222442a3bec06f0ef92536085801c9297205c24b493d85fe03a40a64937a7925402499c15d01560532491c46728c524868d5854f0731245608386e105e21174993923923b504e62328138921717d42328690920f0114020814c886b008c21a419589960652478d1b927fa0f9246bc07f02992336790901d03823aca0cec2a903391cce26e87332aa5223e26a817e800b00144474043800a010a28fc0050a3d221e00288869013001446b47db800a4bc23bac00525f91b6e00293088dab0014ac646d1800a52aa365c0052b1d1b0e00295888d1f001484d468b800a55322f6c0052b31179e00290f88bbb001471b4481800a17b223fc005257111f6002919e88f700148844471800a1dd2198c0050d1d0cae00290f2863300143454315800a1b6a0a6c005029907466fc95128297248c59541398dbe5172049c15305c249d48e4408f800a05cc34a86990aea467c2614009899624dc2fe4007a32e1842002c809000e0ca46e78005010e009c00483550632024c2ae81391ace4f6419881d122ce35ac04787a32826240c8708e311ab104e6404800500120d540038027065204e49ec826f04ea09a47238dff120e394c6f785dd122104e6003832902720c5413a89068273052c0038005004e024c8b387a30e1620240048355027244949ec826911e10c560038005004e024c6e791670f461f5c87083311a524f6472c8e172826481c6d1414b9012001400481d309c6024c2ae84710bcd04e61348d7e81270c64404800500120d5400386c30da24f640498e771ca235dc1f6840304de09d470686511d0a18f423f409386322024002800906aa001c6e780270126375c1c3813903a2359c4a68d6b065a100c03783a30f461c2c3d78339028f127c1b541398126375c1c393d9101200140048355000e009c6e7832904de09d413481391216051c1d18e471ca637fc2ee89071221051e0038005004e0ca47328e010bb2252c48841399012001400486d503a61abc0a590e71206051c13786d104d20a5413a86c30ca204e418a8481119a24f46d84319800e001418c8d31043a36e218cd3d9000e136c0028027065e1eb43a78d4f043a0fb470b4005800a4f6400383ed1ba5074600383ed1299001669381d11bba001400389150fb60cdc194835883a3074440483551b850746002800700524d643d1870b12ae4f641958e5903a20c646c4432b800a001c01493590f461c2c6e780371afa074640486d50296240c873880902d300f40b98077003900160038005099a134c26b8ddd101205a40e991a9287105a60498dd7072635da002c9571b9e001c0e88ddd000a05a49ec8d6b06561e8c385847b0fb60e8c490833888f7001c0e88ddd000a0cac3d288170f5220a44a681692756358c1398d790bae4f420e8c80906aa255c6e780070daa11ec48181d11ace35ac19583a30f461ebc9f58d5900ee21a20e8c8091206074436a814b22a2439a23dc80906aa1b2c23e847b1acd1b2e23d8d5688fb255c23e847b84ea11ea23ecdcf000e35ac1959113006d11ee0498dd710121b2c361847b08fa074c8d494329233009c8ad4915aa6a001a23fc47f1969240e01e81d124891ee61518c708b930bbc89844718126375c23d86d108fa1ae423740078126375c6df838d101236fc1ab84710b920fbc481800710121b0c3688ddd0c9a18e43dc45c988e2240c6df80931bae0e044048353000e) (ReplayFast.packedGroup 6 0x151c7824d3d803234f26c6cf5f03623c4a36cc6d9180a0a846354d8b91ca362605785d29aa34fc41cc437f86fe0e62309c295290a184a148cd5102e60a426bdc5c50b8e141c6bd4cb9a32a113a42bd48510ad2bd6365841892b318a420a40a996562bd45864099930621cc4ac403790e6194200bc017013200da031c003036e33d202dc26305ad005e0318037015232e41ab82370032016c00b83989613000c0d88d5a95ff1bec3274a7595260a8453a4a479eba06e47ee4a45948e2912577caff15de0a7c5834a47a9860bbc1708b08948b295c5228a469abf4b4c08e45038976155c28183149a8f357c8bb4d3d8eaa351a606cbcb032230325cccead1ece06cc78d40a98b0600da031d4af006f34f401b8063292a02a201bcb99006e361e4578065015136161d480eb06aa04026b2c62525a918b631683148a471bec2914d3d9a7a0ae45cc803728be259e4b38ad29a7b14dc65cc5cd28a60e4465c49339c9a24ca352c6f50d4921f6788887d1eb92e665cc81af22b201941658b9da9160574a2986d11a7a25d24b9c97316f12e6603291e5173a06bc9d6806517312e7603281af173a46726b1c1730d8e2c9423d4d5f8d8e18b2326c8670c9a1a5418a4d198a5e130a5d2d3ad06b52e3e5c78f10973b17348d480d2973338541ae4b8f9a623f425b8cb5f03222d4a5b2c2e916c92d8e53282ef175925f61708b7092e7511c5d3496795ae109456643cd8d8e3462078c0f1079a2e942108b98879b0f3420f8b9c81e32e540788b9091a317943aa48bb88462b3a3bcce9b16fa0a745b146098846212c567451b831e069c23ec00308f90f3621280f188462e3a055d36f0c1222ea033c8d101e100de107806712e600da02ccc2905ca2a2a01bc0590afe016401b851b25d2171c26e945322d214940558e730ef60b9c02c9453006e137428d85c70a4a02ac73980670b5e02ec7c68fd7079a3a947888351275a358c290c1b31eb9146ea29801900b6025400e40cd9f1a3f5c7ae8fd30a8e3f5201bc03728a60164033820f08264ba4066854f1ce6357c03b91d10ef20b62066c03725d2104c8b480670b5e02ec90c8f9705b60b9c7888ea51aca133c01093ad0a423d7201bc03728a60164739816923a100de01b805b28a6104c066916900320b9c16d813b12cd00de7cb921928a6016403385af01763e347eb8037275a0f361c58fd3079a3f5201bcf11099e514c7eb80590b5e3d74a9784f90a362054385897d1fa60e2c01b8fd492fb16bc1a9897c921b12144864347868e0d24591421d9d8e085c7854211843a08447684d83a6ba292a086c4b5021a00726c0c13b010a184a6bfc25f05a919d6272861084273e9477882131e790436086810b0ce935e675a904903823cba67cc6fb03de195265cc06506c530ce12f8cd09843118422f8a56921b30844868885156530866628c21197107460e893529843115422e890d15492bce610829d18e92ade36a959109852a1e579829f1615290e9d68358930b1d741ac497b9e323d940d88fc492bb4574753489d9f163f147ad8fc30a8e3f0202cc0590b991f5652a8a43053e291a229c453156d011e02380eb069d14860dd897a888712a425a861086ff0dfc221839e80b3083c033915900b23c7c29080670faa53ac9d647d581760164290835106aa3fbc75888eb1ed50f361d183cd2b6e4faa290c0591fee083c0338d7922b23c7c8048e6f0b5e02ec29083571d62008401883851ffe0e8c1e6950f0fa9148602c820f00ce35e48ac8f1f201214bc29285af01763fbc6cd87a50f9a0f341d18fff12ba48648c591ab0a4250341c483df11392576107806722b22254a7c4071809205cc00e405980b2019c107915929f1016602c80709267057449991ea80b335e403b817300b101c66198d79150e019c1a8895d130a083c8ac8f050a8a0e140384c33950e019c1a8895d19f226168e8820f00ce45642d780bb112a3c5c78c8ef7130a3c52543c95d041e01940339159150e30cc7894d7d96220bac5284c33841e019c8ac84d301763bdc01790ee950f083c0338c32930b00dc1d1898492bb257410f80bb21f63d724aec20f00ca019c8ac8a8680e33bdc4ae80711e2d33e61079159021130ce8ac8e8a8a8f151c038c071074633e401b4a879d163ac410f8ea494f73c647eb821f20110b9e6198a8714f60b9c54a4d7b85fe130c592848101d935e610780d31c12216a6bbc17501ea0534025807f003935d66918ddf0442356a57ecafd162e0a7c5a44d719daa3f341118fbc8437392410d91889adf42547f74d659e223f7475281c11ac918ce7888fdd03823a92281c5030c652a1e16f82ed150d35ae76c82171f1d30ce17582f105ca30ca6b4c6f50d41359e7718223203535967888fdd1d4a3f4c26780212395358e7888f5d1d4a4d6c7e84d618a7207824becf1112fa3f426accd970422356a01ad341006a087410b8f049aab083c9da8d549aaf3ef476a821d1e1d216e42d8f111dae08847ef4d559b2e4d0c6914067a4aa496403383910a720d8a6a8cb250529353e59292669a97104418a4d478ab6130a69bcd3703ad082e03f820a9a8b19c433688a89a83177489d4d3d80b6498202cc059015134e626b84db297a3d3a054c0a923c534de283868e922b158c48a4d338d9e1b043284d279aaa0cc2690c5052b21346e36981450835)) (q (ReplayFast.packedGroup 6 0x4cd44e9829d1f9a3c3c7518fcf22fa134428046019a6618143c6454ba3ee06f479083fb1e2505ee7a090b300c6141c4998977281639da008cf410a0e42cc031893312ee502c024801322b20044622915702f6068472782091d9e03c20bdcf4112ee004471685070a7a137c15790b300c624cc8ab940b22b2216c3bc8e1680233d042838e4d02e614bc00885a10eaa51a40d3401192ee4b642978f410a0e393408090b300c624cca058049002600ac09a817318a2152c1ad8011034215c46bd4011871a171c297850722b2018c871899f10ee390478586c309021b2c9b480f1071a16bc784857f0022243478040119e1e3b547e18fcf1f5a3f1c7e4817b00de18040084e77a2b2216a628c9771e82141c85980631266502c024801302e6456442d895f28c603c24bbcf410a0e3934080813502e6562c922897723aa14c46288e771a653146283817318a125de7a092452b16141c7268101026a42cc8ac82af1e8a253c29e91571c5a137c7a590e723f63d447678f4f12ee0e6470f839e9ea31b24a7c949b05b637848cd8973084a2da27a5cf410a0e3d1471690b300c624cc8ab894f2b1645642b6885b1e953d3e72780f09e970e641cf8e1f21ee03c27a2cf41248a562c2838e4d020204d40b9852f0b42314662890e69e8345640b14f0ba81a462c8d583810d964da274cc1b11d310abe73d815f0202039c15791592b16058a748ce911d15152e26e8e730a96105a784cf191d5206f47e24f058bba130a716c4e1236d0a5e592829684ab16ac05b825499c345f47e2499f8a0e38b22a5c5a10032171c4cf85a10b8e152c2a787db0c623382780cf1b037a3ab277fcb2505253bf67f78fd104463b622abcecd11a50cae32386050aae0cac2ee855311a5155e0ba855711513bee07690e2809f008c0274ef9804e3bfa77bc6051de300644544d1389be190c323860b1a253ba626f853c9da322a4766c5530aae0caa765d03d07f640b2763cabf06c10ac623f86c705613b168da83629d830d1c1f34eb5a786106a73dce7b06c518061fc90448bf7180424d85fa9b5336a48eb45bf8b7e45046b94e799cf24662453c5630dc2229a74dc3d501093a161c283b69cf746d40e84e798a0a0d6a73bc5e50f19105e87b875d082a105c28793c29ce7212c0d293ad034e03bcac84e718fce0eda732cb41078e27320fec2d703fa0072654ca45150632a428b8c309bf32a9463382e118793396a5a8ce488a7221422f8452986b351416b4c319cca30c41748c8a985312ec61a4a3d947a37e463682e9185132a65228a830a2e2a1251ecdf905de0b8462149af89f226ba51ccc4f15060f1c4d34a21947a288451c83c5195128861e083c71441263626e8527131930e61778c389cdf42347d4908b04ba40aa735cf4507de3d02734c3fb07de414a733c98b172e2dd41778a5c9ccb2a145494e63878e313a72cc5ab2981395608384369ca71fe4237437d86860df2728c3c316e5343e1dd91d689270e3c2494ce78c96113a225c66b0895230e7eb900b1f663e4c4619008957f2afc9d64cad8d9e343a51eca3d19ce0f0c656499da93a267488f4e49aa7e1edc6f745479ff23db47cd85472001391e36986c50ca9333637e8ccc8c9f1b4c362864e9c8b13943ed86950b1935762678d5c9c773c4494e8fd08aab3f9c3a08d308aa315442aa4e39954e26b41e38aa49c6f2c9c59483c71385229645284cf24f932d62f68cb49c6300641984e2f87720edc9a28135028652e2715d36519d9383670689d8956f270450f45c38b862ada713c6f31335388e37986a29c2f3efc7878dff1a6138569a5934485a70b4c708d41704c9068e0fa81a2924312cc25589209c1f234c6994d519aa208da4c2c8e5130938365c883c71725381e56989b9078e2b525afc7e31ff9274e4e983c716bd10f61cc843d073d253e25a894e9c0b04f48734e01948a3f5a6cac9031b2937fe9048fce8c9b1bcc3264dfd9fc20fe47ed4919aa820fec1fc8fea920324047618f2112323c4a480d3cd1db224047f84df994fe2aac1718a8a9beb3d947f98fb30f6a400a476c3c711d930d6256858c957315d437980190c992a761e383c5186927068548fcb0c723f3a1b4c369072d26ce72e91af10e1222654e89b307862ae23dbc9c1257a270444487b692b318449de89589be71f9c1de4df18f1a094a6f7cf19279a3f9a6f6c6c70d92144a6f4d32b0f41378e7888cf31fa1378678893cd1fa136566ca93cd1fc63f947af8fe70a8e3e3a0d1c1a30985215e59288569bbb355c6ebcfbf279a3c3a6e9c2a3143d019e87b950100cd37469d6851103c9358e5c889d907862e02047c585011d25260e0894891330bac44c431387820c4a193c153064d21de00c8876842b1afc6b140d189aa0852053c0a701a121b695b886c80c7018c6d7405b8cda016a584cb091b5d373e114856c828308a40a0498f8456263a470c01911c137361e292149b8f01844ba4dc38032130a23ec18f08f911de23b930e928f05444a3493b88ba24ea23ace7b2acd0c9e23a832692a716544a94dc18dce480a43dc2eb10f536fe22d938a8ea308843a84db9838656826dbc2e9260d1a2e2a4868a9b63521400e4da987764eb26d3c029122136965b18b7c98a30074a338c50917722ec56b4da39e263fbc1108ed89b3f4ee40fc946e9b2b3c5478b8ef71e32) (q (ReplayFast.packedGroup 6 0x110c5668ad90bea407c7598f6d1e42057626a89428213517c00840e780225544008835b0a0a42cc166814502c2517c8ec803b00862ab402386c10eae0dcc00e40578022554402b801100323b1416e8095a8e6565a02bc0190022456416e945f1c5500460088109012a157407380570ca617cc0ae8ad315921bc40ad8ccf15b228fc177846302ce214c568826d0ff22b1a0aec0950212015c32984e5255a051455c80950212015c32984e504ea18d407382cd0022261c7ee8ea51e22008426791931fa60574aac8c2910ee4eb4128c9431eb9057600c80a78ae225e202bc0570022259a02bc01104a2039c084801100ae0c4c053857f0129015e00c80a7012a051400886990d2a13942ba805702950166175805880af03ac31685c30d9e015ca8f40a7812a0adc00b815d014d0ade0738095021200444c382b7132e13949de86110bbe45dc0a542b7930e2d0452a89cd162a2d2404684631abe487a053c4b1014d039e686801902be0404073809502120b34859929b003a0adc1b184e707063a6a15bc0950212526204ac2b702ba0b349358019012a214215bc3d31a5e0adc00c81090ca609d400882dd132a0cc216ed4f905ba216a053c0a710a10f4e084801121660f4c4b39373043653e4043827504d2270416a8b4116562c5452a8b0708c204146c743d380320adc084801112660b744b3937310b609d4189c9c1168227345958b1514aa2d1423082eb23490b76486856c85b7057c42842b7821217320bdc0eb1c9e56440d54109859a478c0bd82db02120adc6978145002242cc1e9801905ba15748ac8515006a2b4c56a89b9147e0cc45b5845721262b4215bc10905b605ec0a282cd00220adc697926b00320b743db855d22b21454280803515aa26e45658ac9062628fc5b5811311f50b7626e854f07aa219c37986511c8a177443942b7859a478c16d810900221edc8ac839107263f9c8028f1907ee4a02084c2db02f6456428a82cd00220b74697810923f6147c9358ecf15a62b544dc8ac915860f1c0ac8597056e4fd441888330e621e7c8f09225022628fa28fc2cd23c605ec08483d38032026c47195a8821305ec69782dd05b6456428a82cd002204249358ecf0f6e2b4c56a89b915962b2418986ed02b2165405095771a5a007c2e08861106220cc3e4879f1b9a4894a0293fb07a5042616691e300220b6c3db817b1a5e021c16e91590a2a1404084831395aa26e41898aca85bb05ec29889330ada05ec69782db05ba05d48ac80110a3e152c44a8559263216ac283809910b60cc22a5c01102f60b6c16e8933059a15b428f83b906a20e6228fcd2f0a2a1edc280915912ca2b3c20f8acc8a032b4c59f8a51162235f44b48b1a891305d42ab42dd85b605ec8ac8145059a004407583a9231e15b416e433195a62b2456a89b9147e566c56c42dd82ea14c41a886011d9a11d216dc53702f5051609b8145020105ee166924b00220b6c0bd9199239e0cc48ac82dd006a147a16ed199239e1374a3e82cd05b90b6e00882db02950b761c587572816243ca6542db82f617142e384dd01d645146908137003223842b8850082f700440bd8251a31e03ac0a5417b82f60cc416d9159059a0044859825105ba3b3c399851e85bb052c0748aad129e31148ac93fd109653548db90e709be3d42128c2db02f60cc48ac8515059a00442a5814b010e03ac8a28d21029e04dc29e940b098e1384128824d05ba2b4c56b8ac9158a2b544dc8ac3078e0a7c39642dd9d3e3e640628d6f15f21f54a8d871b0dda49bc1e383f715c24994586417b86624564166801123fa0b740bd8ecf15a6182456b417b859a0b740bd895f24990b7616d83310b5e4564008814b05ba3b3c56b8ac9158a0a7c7e68f0f1daa3e2c2a2875085bb005c04d807901d6348419882cd002e0b6c8ac8011216614bc356895f0246106c8bb8d3d06a217bc2f182dd07be0e54899845109122b4c4dc8acb078637ba244ce9f018a04246b787d52a361c6c5808939091221ea198c011066224cc45d9199239e052a499c175059a49ac486d18f00ee13ea45dc011059a4564198856d0a96052c399c0e9239e4ff429e8e2d09be18022a5c2db22b200442a591cf0a7a137c270873315ae2b24562829f11011cce4ad8da3214a18f41fd8b2a8c031ab43db89650aab155478c43318662152e008814a8a3f22ec5694331802e0b348a281370ada0cc4297852502ea153c2e385c5098614063658d46866303ac356895f083645dc1a8843c85b700448a3814a859b04d48e042af808e0d6a102c9bd139906861a4804a82f7005ca05856d23fa4912008ce7b22b20abc03190b31e8205cc0c7850712663934080813512ee004c024940b002214dc298817b0e660b340d091d50c4e147c3b38e3104da26342a6803505b60efc102838d1e1214045108a391bf90b36283817321c6180450e899e82f70abc85980631e82141c49980110a6e25dc0248e4d2ace14c4080940b026a063c0b9915902f606848ea862710b6147c198826d077a3c2451082cd14720f942808fe107de3f6228fd1d504da34ca102d1d50a6e063c859820504da0c5c16d8e170a9614065c98b75169e27645c88b69013e165c0564205859a08120bdc2af2166018c7a085071266004429b853112ee502c015817322b2438c0bd8601133e147c70a8f091712) (ReplayFast.packedGroup 6 0x3ecc7fd8edd2006008401893109d1b402c80283f3200537b6ab0900a84bb3eec8098f9b04ba4002412cded0985133626688249cf71f3c1de4e799e364a747f54e7783e6343267fc01d0f9e33fa2f4c50d0bd138c607e8e3098b7316c50a493f87de24fa435c7cf10d60ee2527ca4f14f139a617e82cb148939361c9959683673c847b681b31d65119e233932098b7316c5094e31857a38c2720cd4505b114867888ea50a4237ba191c323120138c615c8af49a8343746ad4ce98d2a1a646a048d791ae007261bc3c7078630da610cc2114f110462088ce89c57066400e4c1996922d042318a54966b306459a846108ca33a246dce6911b52bce3658af29c2f099c3fc4dff948a37826f7cfd11fc20fec71d4d83a79a360a687cd0f06b9368e31c85f89b073c4c7f681c11d4d360679093cd1fe10aa615493ac9afb0aa40ed4d7b87720edc05a95169adf46541f184b512ad357e86e8fe29a973b0c94e8ed89a8f0fac7f44d3d991e289463288fb19753436057824c99bf3c6480381c11d51337605790e699af3c6c86e8fea993f3c6c80a81c11d5932767ae8ea526d63f4264dcebf03663e22646c1c1036a3a7262dc3c1078e282a628d3ad034a142c02083be946b118c22e8cdd18f2327c47d8a34989b0f1462d4c318b2e203a036c4d700d917ee9cb85fa981f01041de44af8d8212ba289c6c10a2526ae1e089aa972b165c2ca8ade96bb26f420c4b1b9d760fb41fd8f8503663d1a580c3e30be12bd673c836295e70f9c21f8d4b112d2b164e68b1f078a2d12502ca0d135a0b845024abd941a28b417789ac898b02142624ab989b24efc0c24ab38c72545254dc5dd233110d633286a280db01b421a4a87878a318244bc6cb23290c8e44b8322950b3cf49e6905494f3360c5934a338d7e28ca2f5cc67154a0bbc66242d7a792540416b82d50bd650b253ac5170b79116655e8459156528ce36386cf0c59195e32b81a48ed338e43b441bb9d263d340dd8f02945f3ce49f58f06943b009c97a410d80320b5c16a810d1935274e44489b1078a2a6a4dec6c70d9e1b4c316495398d6330c66389531929095612a875d219524de49b93b88ed32aa45538a7714d626b43b48a4a91eb32dc47a8cc4932b097c61986c705ad147e28f8566932306f40e18f4892e72a940468a268fab19ac22746d992e61f52054c6d9015125de2328a5092e729d4151829d14f1259e4b3897292d32a1c58f496792ce32141788a8e92cf0bb41758abc9173056445c494398ce305414f8cc2927315142a18fa08dab03ac36a49338cca1a82486ced71fae030c75248d789f6012a468cb25249922ee5228a3d00ae0a8c1508c0e90c32d745ca829f16e9214e03d88d69097150c91a454b873e152c1cc48338da2026a073c3630a72039c2c1801081cf496407344278dca109a402ca6113460f0c52d47d19fc23f7c3408fda8f733d740db8ea48ef733cc76147339fce33cc78c472d9daa3e2c10b8fbc896312c45694581937e268417789ce8a3f440c197450182863602258c3c31595104622e8cde8627008c0148e8c81cf1734a2f80e683473484261846715e9050636583e881cf050420881410a0e34340a282cd2166005c00c8011034613841a880e722c6257c2c084b10e5a0c4c13492670296182428f4313802242cc2588017003216044af8e4d0202053c686814b05ba3c240b283130a020cc49338cc3157633a4626825728f51cb600890b30282141c0d184e1096200642c0872c85bb428c16e8a2f084228da396cd0d0aaf18247de41a38a5e050400882cd0aae519c5d28019034647f22abd387028314dc68682cd2166005c00c80110aae0504270835122c614944c884b112be4934990814b0c123ef428fcfd70a3e1b62304ca3d189e109402b460189f612e2258c0191a0a1dec0fc84c28283006400886010d9e20140a0814b0a5e0d6c8bb83490eaa00741ef846f012e0e7a0a0c6010d9e49340088017003220142cf86c90aae0b342e98d0d2166058c27182690eaa1f2c16c86090db2050411b872d0a0212c421280571fad1cb604b8e5c8c1318247de4601859a174c00c80110c021cb40a585cf0d7e4c0439993208e5b180413491b90aae0b342e98d0d003200444c8872d0db2173c1ad87b90a02107c2128af28f731afc1a68733a2ee0d2400e8141012e08da0a0c14108791cb668690b31f7a173c35e82d90c1337fc51e4601803200440b1814b0b9e1afc990834922f200722abc2cd0032004413a816322f213ec00e804b0692052a296c26504ed148e75381b71ebd104629680190a461becac0895f0b9e438c07688d10ca1039e00c8e73082e16842ab86bf0822039a2abce730aae1d742acc5a11bd1039e0738e4f1ce607d44cf45579c9e3ad22a5c36f08dd147e25885018626549c1988c828963059416e43d394de2eec1708bc686630a8c2108c6686271ee466b416587860594212841f19390b76212841f14650ade1f58cb082cb4d241e184231919042604288410fa1039e26184670d96105202bca8518610046008955100ae0044a2f8e2b0129015e00895510022042402b80d3071e059202bc0e7021246d40e8805715ae00443978ac9137242cc1668161127a2b14acb838f053e33820b3c7792a4104261b180e78022554402b801101ce46d40848e2d02c62b5c270853d26ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x391c89180b90bcd151e22c90048a2707443db8f19200e252475444538c22110c9de8d6d0bbe18ac0d3953f22ee565c0a54411882218144544411888646621f9c3070af208ac2c1806d09ca083c00c83f310ce39ec13691d500324ab422a86571c910fce183822b00da1394107861108864ef46b685df0c56069ca9f93731bc2375c0548afd22ee1b641778b1506471084587430784ea01b2154c7b91f790a66288835884bb1afc289422b84e601b20f4c18f1af64c8c18341cd839a0aa40e78360821b1b7c3444109837e3c42036c58b0b0601b2076ce9b200901b603680ed02120e34acb922d149e07a4115835706a6017c916801904d2007472b8e431382043450f8ebe845704241c1806d072200640f4822b10820e349169597149e03b42c485790aba0b34859826905aa02146a789b3003a286c6b78d0b009611241a880cd1d1107a6084839100da48b4527823104ee07a41ab805f17fa01ec03f81f70bce28246da41e980da48b4084838d149e0e0c07685891e06565c0f487b715fe3f14915841083d3565c653814a821b313c6548a83134e0f1c803410981da01b42c48e3112a2017c084898f26e6083c00c801d00f601fc0fb85e7161237fa084c06d0b1203b44a8805f1c624dcc2bc820f0032007404b8231021209a41c38d4f021a26140f4846900761b0422a825d015228f47de425d8e8209741f3894f138228245238ac484bb24fc12e8fe083d30064237864b246207a40548a3d11aa40ca0f4c741143e28844e085f506aa151a084d373003209a46a7891901520a62076c18700da0afc52780690af200640f081d713f6063c00180ed07220e0c1a8838d04620b34acb83b90e0e4c8c2c940ed857e293c03481e10a56075c1ad80ed2b2e38848ec838727ae0eec02340ed80da01a415f8a4f03ae0d6c024801901da08b40f0870702120e5c0418bfd04ed0426034835b216614ac2bc89fb0b1201240c7800308de37c41ef83e515e6353c72c94a881db0784295857913f6075c118809706b607a472e8e2a80db160c0368d2f149d01b62c5806d00321bfc31a8d770ca634cc2938323045646a41348c3501da267c1f9838306ae0d4416690b302110fce48c8a3d1dae3f447f08fdb1df23eba191c06d2aca34cc00c8573041e09dc1918391123254ec46a83452b522ff2191c27700da5594329852709ba145469980190ae61bfc31a820f0aba08c42a78b8928de1754131832307060d441db8447019a114c1f940ed8c4e337407640cd9442222451c8a351fb501b600c85730af2194c454853b0b12219c9b3838d070e0e4c37f820f120208ac134805b052a34cc4cf845500da0d5470080cc80db01b457f87b91c0328f45418c4f1b03269c1e3874095ff1edc7004901803222a42ea8527041e09dca3786351b0224fc480457d848e02e22b9c57d0ae614dc4338afe9d1f243c1ad4e898c123afa229ca3d1506313c4d3845316d515de2bb89829cf71bf432a499193223af40df8e8e9be30e1c3ea846e955f10942108aae99fb133c67e851c9aef14ec3294c95992a28ac1e28cc68bff1a0c2ff4d758cda0b62229c48308a50b4e03f82d29aab00646f84d0b816a4b82683c6e52b0932e66aa8d748497154c1254bfd82ee00725c4c17514451e2e376878a912303f46bb400585fe001239fc66b19710c6e18d873e879b1b3c1e645038aa6140a404d3b5101117fe26885fe8d271a4c448447785ee11da49dc1531275291e5238fbc956b5474a8d47438536412a2c9c48104ed1166685845308b116462c885930e85286e8ab92dc88234014805863d0821235668388d5143527ee26e889288ab0d1467f441188222aec56084551569275e44482f1132d0d161a28e7a82273f5c76e81132009274e360937c843b2e244eb89df078a2e1a109cbfd153a27ea108c211043a084a262c13b0286131214ccfbd1daa3f240898298935717bc78544af895e5222444c88913a60f1c44489ab13a539e61298a31027a465a46ac3c711a938ee74487b69a9741446798f3a99c739e471d81131a951046208846308ae338a7a3c54d115914061b3900280db3efc76a8f8b1d463f3c0368fc4852b140414a4eb787f63ada45fc4cb07f622fa7a2c54f291e4a3a5b4c9d917022dd45c98b6911f5092e125944e842308441094f41832e4ff2315c4b50c5603b2785c0af143b1e348734877815e21da4dec6bf13790a667e48f8b1daa3f3c7df8a1d05313c1e9eb81de9e0707448db816292a325441b14ecf83e20b5a762c15928b13b0e7e2863d201538ae0f293d6964b29dc554829f1515209e0748b25104d34f60f98e2a9413270402b49b785460a844fe419f8a56067c0ee49a7a9c2269c50482e1136d0fce834906f20c2419c1f984311a790d0e1a185a7076d3afe8348b3520d618e48374c518eba432c6284d7b87764eb46bd4ebb8fce1d5a75ad00b0d0a401274fc5d70bb23ed274dcead01863b82095c12b2029293e5278e3109ce00642bc835108ce0e342c5838307220ae415e826f22ae51f44a79195076e565c07e82671d3a052c74d82dd173218240b287f90bd622144e94a4f9c62139c2c58383057209bc1c682bd01fa0d84acb801905561d748ce814b06820d1c3db8a4f20093a767468e9282573ab478d812b1fe93a6e6fe8fd31eba3f643da8fae9d273aa478c8ff3200a) (ReplayFast.packedGroup 6 0xd5c8da82cb0295297e0088e091612052a0c1c4d9004206f40c14a5d818623aa0e0c4cf038200c45b34a5b81fa499a52cc729222928fe06b80448a3f134c28f44cd8c7e1332483c9072b151c56037871525864aa2063c6bf018d28c6022823a92ff09d411d41e7804a4f045b840d183ce03424a9c02500423a1a05fc129017e046a364c6c50d9a1a8a2b7c1e1002110d637a84df0d2a15bc2e2897f1e090c460839204844b13a400c8a3f14621b04364878d111a181c351838d060e28fc51885a109d2223400c878d0c0e1b2436086a308d60e3422885a9086a1524367931902f20c042ae831104d234342f881e30416092c1f188b321b2053c4a9874111120c6410e8a1f05d61bac18592210449254e46a8ec312a514067f3900b0a023b7251fc4e9003254b443686c90f1a2234131919705722e240fe488d8b425222402c1cb06c51c162f98652814f29740538a6114b629740538a611a6e22342d78a5d014e2984aa888050e0a29940348a3f05463f12446c88d14b9268e143818f2631201652e80a714c21c1473f8a5f08425544532470594ba0ae414d8a63014e298451f803b014e298406b89a30dfa1c145328a590a2e4fe44024a5ba8be298a446c0a714c2554453280d713460f14402ca5b096e108452f40a781ae268c2418805014e0f1c531480581ae268c0ac8483084a107c5328a5f0c4a0ea407583b5066e296c05081a314ce117ca66859514c60af493d41a38c4a1ae2053c0170346029c40244c18a760d820d1c6c10d9e223406b81a31a7a298c2cd859d28be29844028ce314ca49ec2608a5d05360b0c4398d5510c62962671cd3d14c6517c6718a609a7b1b0469e803b14c134f62d78ce31a793556228848d08bd34f65328a631a7a355452e41a38d9e4c040d14d3d9a7a29926aad55101ae268c28a858f0d9e29849fa86b908bd34f636086cf057a19520d1ca5f1a7a068c5304d3d8d8200ea69bd08914b1338e2128a5c814f29846718d37014e298c1e380d7134534e66bb80109a6f0e0c52e80d713460f1c5319461084a2992671ca61076e0d0452f81a3883e2972053ca61002e20142cf80a70a6e299469b83551cae0edc1b88d38814f167c00b888d06c60d64034834119c62994a3081a3014d34e644685370a5e299469b83551246338a69bc35b0682338e2118a5e98b70f3c87b4c4d9d1e0d8a625c68b115930d6699947c94f334a48f98e02916f22dc87640378de623742ba8036846308c453c4c218dea048c3504c0f86ca37325cec16110a12e2602e90b296e300940c04b6780424f7a5b1c38d095d2c6e9eb8c0f03591bde7db8ea103823c3221ac6f708da161421a477b871a139c3bd4b0f8d7e4b5a57fc391071e1a9a57ac3911cd920962fb8c8b05e22a4a172d47516f50b7e41282e514fa0b7c54442e585ca0bac61349718d0a25c480f4ac5a02e1a0c80c4ac196ca2dfa252c4d10992407224ec4a5093a15aa06bc06501ae01945ce4a9d9d1a37d2358c6b10c81293e26a9233019d28d633486f70d41286e1ed8a1b163606f474c4a1b9d6e39aa027c02f009d28267e2900703723d924fdc06f2b3926ce2a29272932336fc5d048559a6e078222fc85508c2117c533444188820e524c5cc6d18360a7c66549779a723d0a482d037204e3de483d819520ed24061c5949b0ead225e024801c90ab2e9c2328a60908326446bc482596e6296c1708b668fb7199ca1a477b80321994711405ba1d6016a027c04f00465052388c4571b1d1bfe7a283d48d134d547e6465789ae1c42325c6c70d7a3912222c081088a2412313ccad19a117de5b182ed05d62b022f0c4d92241177e26585de80b7016c26145df8c7217da2e5c01905b238fc41245938b6250c22c4d2811e3d15e622e8463167108668048fd71f260864461457383f208ca2a3c9031749148642a85ca8a272dc456944f19ab236d2229c197263110461a08e7087e71dec76c431998b64e841e38c4c860f0ae40d1c2bd01fa068a146c6bf0075068e57a82730afe03f4a2f804500320ad41b185250b8e171418380eb051a09bc07d82670632137400c88330346153c87580350c121482183c3630b8a171c15582b528be01141ad875d04de03ec07a8307063339a46da43079066225c16e814b01e224344ae8b1b13150a667288b78851b13740c7828b051a000c0d1428d831e000c2a787db051a267a042d0b3059a021214ad0071e3206fc7e24231984225dc5a1422b8b0638c2022c58b008907a623e81ac819b3f242428fc48173189c14a40458456006418380b9008a01a41e881991a7a007404b823080db2a746254045817206bc18385790456160c03684e5041e0064066806911060f443088443031e177ca338003035a4f5c022804123b21c1c18c94f11a1611bc1c1838b19ae11644428ce2819b08ac9b940b9860e15e4115858300da157400c841101720a641c1838d072208c49b99597019a21c446985e30bbe1c1c8bb81e92a7e052a066d373046207c41dd84b50886473c8bd9435019a044c2a342998172006403685830af2104427283f30c0a234c05782991aa90fce05c801900da160c2bc8411060e08ac272820f0c22110c6b685e110b24dcca33891d2a7e37fa05cc01900da160c2bc8411060e08ac27283f307060e341c8823108a618d443388d31cf613c41a1851300be)) (q (ReplayFast.packedGroup 6 0x28e61f7950c92f310544bc48278032297a219c02307ad0d1621988268623116c1884015802a0d12486c53b1219287606b856c8afb01042be4a05835612d40b984a9143a06924ebc15b01ae3b123c5c1590f15263629b898c912303ec44849ab835e3c0a4b8c2fb1cd10cc6211833082cb02ec0b245c39a36170a0bbc1771355259e00c8f0a92670064720490f8996368a419c13710652436162925691c3006449941fd803207f236ac59f239e329c1a09301069a346c1b886d5137a23842979378920b035c4dc490185ee1b7c30d86ba8413214c10448ff858a194a406c80d0c81230e4af9320912714d444947d1a6ca153c45687d0900b1374a2a47d1a8aa0f523e6c5850cca18b22d6c5490b591ec675780c3200d117e053845f172e118c5c8475f9f7a04247ee46d786a62142342c4e5008a1632313c5b70746443416f882088e3019402243fd80de007c061814727210cf671a919107ad0ce60e1863f23250c3e961910685bf13dc3d888170f9a0ce428c842307910a4e0de8b66845f11c40084189818644820a3c7af0e1600c41d18147067901ce8eb829280b308bc04d807900e609a44c98dcf05aa09bc13a8019026e179c008818900b20e441c78aff0c4e565c6bb82df039617341b082bf27ae4c541878d0885bf08bc13a805915fe09bc04d8073132604dc2f3801103120e3c03c82691b9e0b5416f80111aee565c00c8d6f228e473c4ab83e70c524c841a8860907f90b7e137822f013601cc4c981370bce09d402c838f15fe0e4413482de861f288450f89d704390b7eacb801103be0d4429c8e570c26288454e405984de08bc04d8073132604dc2f38011031201e41348dcf05aa09d4187813302c2057c342875f23720164a05949b0032115462640598022077c28a86d7035e0064690805909f20f34353899d1502114498082df1a5a0f043a08a0480b31b5c00881af003215741c98901006e24645338b69164a016464e475f900a004236bc57f18411a16117809b04de01cc4c981370bce0044402822f01360c3c0af816104de01cc4c981370bce00440d782691b9e0b5413a80e70d0a3f447f083fb19391a164ce89671b02399a1fec997166a2412187c30f045e026c0398993026e179c1ad430f845e026c4c98073127a09bc09b85e7228a00440c481af00f209a46e782d5281609d418783fd27ae039c0ef8515121e56a42c786c12936522401d839508a213e44ce896727ea269a309c7d112e22b12117c187045d18061fb8d4689f33d74752802f0c0113367de8fd91fa23d747ee83ed09f21332300cea51fbe3f44249c4d3063d0ff68fd8069228a475c48781de855346dc6228efe845f09bc13486d7092600641fe84e3045e14f404b82cd0c0108be249822904ea0ff430986d70032475487182cd0d0a006424986d707fa4dcc11482750c26475487184e3045e0ac485982d5186a083caa882a92b521d6e1a2801c85531d6c3a08ce3144228e4154475b91aa230a309c4e3186a33721fec2750ca61b5c00c822921660b549b98275045e27043ad84ef070a2bfc04b83fd00ae00741b080490c251d6e4e090b305aa0b349b9835f1d2e46e41268613188247dc3ad8b15181a548c0e18f688eb71d6c6a482e10db11d6e5df8b070d6a2ffa36bc0970d93006447b4613948e3ebc7de8f5d04f62bea249c22f0b9a496c1378269045208bc30985070ebe47f492280130925184e13780190c260d5c1668685812e0d4446b4613921a039a249c95f0c26267c2d090e287fb32b43094137810e04dc2498d5b07fa0e2468b8cef1b7611cc1c98db51bca36ac6cb8ddf1b8a135c16486830eb5124e0bc82cb026e33cc6dd43fd826e36ec23984930d0a356c6f28dd507fa23fa342cdd5010e04dc67784730d9a1b1413786a31b5e345c00182fd05fe37946d58d971b6a09ec16486851801124e0d78087026e33bc23980030d9a1b1417f86d3059646a4137869f0ca237946d58dd51bbe36bc13d86810c7a3092165c2cb01fa2c220a4c6cd05fa1b1417d8db5148a376c364413781ae04dc69b8473070a379419486cd0dae05243628af5071e50946e587571baa1a0451041378d8a04dc2494d378dae1b142e886d70d8a15a620a85ce88e709d469e8d370ad20a6c239826d15e3000c17e82ff05f636ac6da827b2a4a2bc269ec2731b5d15a606b85690c9205142b486491a6e0d5436b8149161255441de85370f6e372a2b4cd371a7a0d5468d827316121b1409b8569029534f613981449a6f09cc9d14d0387220c1a24dc4a10936070c69f48bf8d0622fa671c01908aa1eda125c3b704960ee265ac1dd0021299e7de80cd150129962a291111a05298e79885b71e55298601281b51149297e4a6918c84c309843154a33a5922162486c0d7008a006407c80f300be007448686c50dae173a486c6d110a608da365c0450561171e37782f3053e186c9c4827e8b8b45ec9568cb4890343fc3a287af0a8601bc1b69235085e50ba20ac5390b8e24b400b804514c20d5c00891b506a2149429b8a5f0b8e171426e801909861b2c24086c3071a0e44ad2857f07064e9474e841505ba0ad4486816512cd1056519841494c3149400b804514be171c2e283070022382447084810d8609da52fc5830a72005c52f8d1b06a20d54183801094bf14dc29c85c7026e15a400b8a5f060e) (q (ReplayFast.packedGroup 6 0x565a02bc1b900ae03f4a9f40578372015c02f8003003203cc07c801d10a6343202bc1b9035e006405291b500ae081c115803b213e23da115c1af014a46d402b84ef03720d4c13780d70032282402f894d25de341426185cb04ba09ac4cd89c1003a395c50f42078496173202bc24b0b9a092c11593f1035e09bc52381b9014a48b48da835301ae28247178057040e235418c88890d960b8450f806d084a281a02bca09035e035caa8936500ae269c5418ca9078a3f2c1519548849706bc54080a4845706bc05291b50413035c02c8236814b09a40d781b904de09d41049373148e0634255952d01ae016407980f90ca62704052919b0436470c6d242179456331c1e38cc28413035c02c820901ae01146a84209837200641348e4311ed081e5418e63134d07561be8eba837346740dc81d5038606dc7b441b9a33a3a5475781b903ab09bca9141b58446436a0c4ca3f19d905269a28895049503960e591b6816f01941a98306814b000c1044039a8be422405280332aa24d9405b8aa9154e2a2c55586df078a055c54b9597007644dc6ce83bb08a21afc35e8aa115460d9430c8039061a0a8c592912b149500e6555865b15160bcc01c879d0f2a1e4c405923b249e16cc0818a7f251a4cb473340b7814a00ccaa8936502a203946368cc919961bbc1e28c972b2e00ec6ce83bb016e16ac22886bf0d7a32fc1b2810710f62e5c0a4879d0f26493c92f8c42829331b4377830d244e0a6c14f8a3d2946306a072c0e5029243b4634414981ca02941e290ed18aa029407290ed007605244538b7508ba041c019936507760d9491e87f70e7a062494c8a3c8313054408c414981ca02940a483c5031236748768c6481cb0294019801901ca05241e28189077616ac1b9875a83134c2c6474149a61632ea072c79710761e743c9873b0f2a554406b8039020e196c22e923b29c6561c1b283bb192a1b7c072896b18d2324c17982ef081e0e94993880b0c2e0c72072c45d078a31541778934814b4d9406b80a480674d9406b8033014b26b451690892b2e283455e845108d243b4512879d0e7624d2019d55126ca00e484495970076114423486dd014a00cc5548aa7151629ac5558aa3078a055c2cb865b152e171c25b8a771542388430c8a4b10160a8c46f4033814a00ec35f86dd2aa200e40a8803318da33245f08ccb197e0f140729227061a28f414f8c331835039664b84b7196e1864083887b0b2e027c0a8879d0f2a1e4c097914d101645cc33087c1080a3952019c151014a00ec35e86bf0dba554401c8033197631945ec8cbd078a43b404f8597191e1e643ca84b70f02453465791730c32078c9c68c3b1866304c14f80e3050a1c3c12b94928067029401d86dd020e00cc63480db85de251a052c2f305f22f0a019c3c50cb6054401d86bf0dba554401c803317be2f3c5e184b705de43b49458bd70f2a16cc05240338cb6041c0a8809f0b2e00cc51e82ef1866315460284b708ee318a019c1070066251c6354033820e05440198737023100ce2cb809f0cb645343f6870f101645cc38b923b0872186430d93eb0066036c3df80e4828b0be4618413783e20b5409e8a3280c73a8c7e28fcd1f5a3d6c7e78fc11f863d840b785d909fa134418d400f89aa133c80d400380c636bc13784731bca356c16581371972003c6ec8d23004a2acc001400f80c636bc007814503aa33d20a2c1371a46018c6d78003005e09cc6f284d90312372a007c00f00c636bc139814880c7018c6ec829b001e0d5c0a240638a2a018c6d5829b0006063c17f82fb026e09a413681d91972193c0b380d581ae28c2031c0630006095c0dc85150536063c13a81d915e1018e00181951bc9003e00781371a45003e06a800f04ea3792007c0d500c636bc0078003032a09a46d540d59b76009c043800f0006018c6d781b91ab632e406a942a80c736ec007826f00c6348c0018d5b036a00a43fd80d58e9a1eacaa24063810e347a007c00f1b76000c17e82ff060237646da8d9727e23714031928f274e081c6ef8d230a7e12ec26982651b56035413d8daf04460bf417d826f0596356c0f38a4f05de2d9206ac22305fa0bfc17d8b5916b60b84171871480c704dc031826f045608ea031cdb5026e36bc06a8063042e09a4a07933315e1085e001818f03ae08ec2c5897081ab36bc6da86cd05fa1b1417f86d305f603540d782cb04ea1abc6f286a10ca222ea06ac20f1b76350413481d315e1003e0f18dbb001e0b2c2788d40801f003c134813700060bf417f8db51a4636ac6ef826f01aa085c1648daf04f601145ac400f83c6157409b821b0a8a09d41348db51bca003c6d54545826e0b2c6dd85451ab524ae02e801c8a8b24ac691451f8a8a147a60fc5071df530362ee86548f6b0fac3da4c018f9e0ee25ffcee5018640225b4c1e3046d2cd620b8dd09613415c1c7907895f756e47144a9f84463eba036cc3700d929f654f82e314f92bd6237940d07352b160a98d4282d71a0c268816a8c4f13243134a9d8bb2195e32b8e60950328fc8da4a6781ae0c1a52fc41512a1207e8c588950ff2307a007c68309a215146a9881f21c203642ec800e86370e8c2a1831a91ff25442718362848b165c12246b18a7609b447f46ab8d561ac225ac4b528ce06aa19fc4f721423574000c81500020cfa1fec03107f9) (ReplayFast.packedGroup 6 0x8be019819f0156035caa88bdb13de2f741e38061041e0d5c117953a848334bc019422f8066067c48182d1175e035c4f780ab17ba14ec570955117b60f1c137922d1f8a0a745e1419f81ae27bc0558bdd006655445ed83c7033e2b840d38057271e0acc8ea865304d60a520d3c361275a015a0cfc03300d20b146bb83611e0e09b48ea406180660a1424886cf0c4a188c0cf8b1b23ae06b40d380610981067e24886cf0d8e035c4f780ab17ba00ccaa88bdb078e067c29d8645045e2b84704897a833f00cc24886c704821bcc142819f121a55ba248c2410d7200ca120c0d713de02ac5ee80332aa22f6c5a78be1235a29aa0cfcae10a36015a055c0330a6e173401986fb0a6e035c1848045050a15c44bc82c515c2336402b409d8a6e09040554033813a2f0ca28803282eb0e34183409d80660274a2f8bda813b035c4f7803317be0c240ba8033013a035c896879d0f921cc45ef86eb13de0c24431845108462f5c36a8bcf01422304968804d010e067c022839f07360cd41b283a7066e4c84a0f836108ce18a41ba83e6833f035c4f7830900662f7c2118bd70daa2f3c37580a1169e2264535409d80662f7c06b89ef06120274a2f8bdb02eb0f0c5e786d508462f5a04ec03328be2f6c019809d28a22f0a04ecbdf0dd200cc06b89ef05462b8492d8b4f14d622640468175013a02845ec91ef179d00ce5ef80d713de2f74373922d178600cc5a7819f05360a8c14f8ae1175e01a471080e917b629ac1e39175235a1e745f088030c9604020cfc033169e035c9168bc317ba27bc0cf8bdb078e2f749168bc301ae00cc5a7819f17b62f7c4f7842317ae09fc3cd882d092212f42de8a75179e145457083410c9f01a41b0449197ba48b45e180d700662d3c0cf8bdb17be27bc2118bd704fe1e7440186e70aba158c5f084910a2e2b849a3864b81ae27bc0988a6b113239d40508bd921262f3a0cfc0d713de055c0b0864f2482565c5f085630c9500ce5ee922d1786035c4f7819f14d601145ef868b15c2145c2488be12b360bbc5ed80331fad124606b89ef17ba48b45e1827f0f3a200c248845122d64d945ed449181ae27bc5ee922d17864fe45e7827f0f3620b43cc884317be1b9c2488bdb078e22c421186b717ae190498085f323651a2e5ee922d033e2f7c37382b91786035c4f7827f0f3a1cec535868b0d1e2f84acd82ef17b6565c2348451126a2f62347c06901ae01143478bdb146a42cc13691968d1f035c4f7827f0f3a1f2440183c722d639d42288bd9216648ac84986928d1701a45e180d713de09fc3ce87c9100629ac5db868f17c21a2c5ed83c722d639d42288bd92166424c9078693981e2f3a345c68b09211a3e06b89ef2b362f6cacb868b88a2024a0cfca6b01ae01149168bc317ba2f7c4f7829b05460a7c5708baf00d2061c710819f17b6566c5f086612a624694211845117ae1f943534661a8ce26543498c3280fb01f400e464f85d629aa326d22f0595192e228846925162f62316c26f04750a6614c89d48c1b4c8407845e789aa36822eec0a702a605444ea45d38a823452001c0030f9903de00180f68b97000c606407d800601f22e4c00310a5171e0018c4a886b000c21a45c5800617122d2c003120d15de0018d268aa3000c42a4545800615da294c0031535140e0018ce889fb000c579414180060502278c0031a251226001848889df000c76644d38006192a23bc0030aa111ce001898c88b3000c281440f80062242202c0030c590e96001864c86fb000c67d434b8006260a021c00300850cae00188868637000c3ba431580061b6a180c0030da10bfe00186c285fb000c34742fb80061a2a16ac00321b10b2600185e6845b000c2ee422980060c520a6c003029905d6083871082d31814173412ba05a3c8c493903480ef01dc0ba8a1d26e613ec095801d02d208b40f880af00be476411483cb129e174c024835b0796178c26f8443071e0e1422382cb0c123f6a114c17500ee13ec50e822901ae00740b4822d03e2017c8ec802b26e6083c0e88a4505aa08c41c790771e7a3ae42678b66845b05a40ba80770256007469a8a1d04524ffc02f826d0ff2007427d8443041e476423782cb045a069c16483350c2235d4098813d0dae012a164c16319ad08b669a94691a9e0f2c27581d119ad05a60ba80770256007469a826d143a0174a5883d1079606649ff90b31ae904ae50e82290256516c00181751d9a1814294412b800609b40ba832b00ee05d400e82fd00ee28741148169045a18d49b9820f02ea0b2452281f90ff2234c17d956504620d2c09542fbaaa211ba164c2fb1f7a0e3c16442fd80be1e3a116c05703a200f40d28bfd23a905a650e8229045a07c438982fd00ae05a40e842fda6e6035c0438a4505f60e241dd95510ed61edc5298b3f22922d1a17dd56504623f6a173c00302ea3b42171c2cb1fb50b561188229045a083c0f88a45150a11bc91785cd0f6e352a165c459212222146cc8cbe811f000c04742c99fba3a940e18de2850b519c16882850592141c48182cb007a03a415980191a6603e41158cdc8597000c00c860d11a63b344b342c9a3aa0acc136865284cb0b9c1324285850a0acc00842858d624752132c0a712fa2b0212ec5a51c1d08be001822e8497181c30784c28457000c429801c840f118c2e440a58702)))) (q (q (ReplayFast.packedGroup 6 0x343c9eb44418c6a477c57c88d9019909c60d782a300ae314418c41e98df20e1c236857f0b0a15d406b809300321a6c34b869d04e2389c0f48a1f035e314402b4271870e11b4235857f0b0a035c00c869b0d2e1a7413887ba83d3389c50f83bb1a1607a4a6f82d99cca2be2138c6cf186a51b450f83bb1a1607a4099d4db04d22c02049c58b01260e4c1c6836300d254b46ee4099911208741758318812715fc34d8697045a02648cc84dd0d3a11442ae809501261b3c2c785490266011435b86f9071a09c42a9844107b651bc16c899d1d95154e6438587084a31a2138c51504e213f42c38b6b0b72154c16e45879906319c7e291bf0aa74c0418c44fd93ae21fc5474271a41a275c0ab887f136104ce138809381ae0c5404a869b0d2e08b404c919900321a7403486f9059a15d41c3838d097e0d6c27e875700060b742f483db1f8a23b404940998d361a5c11684dd00321a7429d8d33013204cc2f6854f0a9a34e48d083551139067e0cf882a8a8b072c374449586ae004222cc30921cd097e1b78ca6815b331c63482a327a62ca40568e21198102b69e98cc718d20a8c594829b1452055c375825f196651043188f4127fa30fc019818f013e2a9c1708105248602b43ca86b30d15097e2118cc6812714e429d8cc70126388487e8cc1084632ca049c5390a76331c60b861b27a631a437580690a5614d406b8a2902ae1454859825f187e2a9c1708093298a11443cc848d1086330432084630be61104664425f8032097c16c866d0ce2224a12fc53918d201a406b853b003214ac29a826d0882341412f870f154e224c9e9855308b239fc66480191982081c22a88d48883331c3758a290032199435188e108a201142358b93154e32ec083887a80b70994085805b10ba253494243e98dd61b9467543e187c2033a110c0ff145d080e110820285b7134c34c82ff065504ce4378587186a15144a74095812a035c2204095a8be4d94157813301ae0114614809509ce20141ac959708d20e1c329806913820f9c55f805714aa2d1459e89cd15ae229c5a44095855e025406b804507aa30a415782db2b2e0e34234835900d20f9c59a42db85b6565c01d86bf055e04cc32980d7008a1cbc4e0870700ae30a4234849507d2133224ac0d7008a0abc1ac95590682011c06b8469008a30a41f384188267139400c82af26ca19d40f7956b2b4a1254380956d125a19542ce838d277a04cc5ae89988ceb4d9406b80451852554433a4707904a3692157c0d72b2e0e34183841526ca0114aa88ced055e01a416642afa6ca137420a8045291216342a687572b2e0e341838ced02c20abc35bc06921650abe0229559029a01a4157455989ba3532222c441008a15ec183818d071a0e4420a85af088a015c77090151e363d9c2678025135d11264c39302888b015c1184441860e0b6e1c69596840b0f8c2228440819b08144db86b68097035c00c835109c20e141c8804b283e0ea499091cf1c9e0f346e7856d1b3e257c13b82b90a79012e1ab801909c20e3cacb8aff070a012c29582b900b242cc13b8957059614ec29c82bf1fb61c1c3048d0504be1c3c22c889280970d5c00c84e1071e565c57f8391070a0d44389809709f60b6c02582ab059a42cc02c801d0972255ca32802b05960334388404b80320b6c27d804b059a42cc02c801d0972255c2ac802b0596438c3888c53019b29146278f010199012e00c82db04de0af402590e318a618243098dfd11e9012e15e826f003213ec4ba804b027a11241658b9902951c4e1c891b50ada004415e94f901e11c4681b8eb920f64dc479e42db856a0b6a224cd6f08911c3e68292a71125156600e84fb059a012a2abc0fd040314e42ab80110e1e1afc6c488e50a0e168443480190a5e08022abc5a11bd214e438786bf0e06155c6c486f50e02397c2d08ab5133e1d744eb81e303e24c8436c80a9084a107c2308c471b6e336a2abc70f0dea1c0c3808e5f0b4215646c582cd24be155a387c41522391bee17789548d6f273450b829d1401174616f87bc852351bc1484569882a1742286c5690ba10806a3380af1b62130c10091fc850f064438b86b7050d0d3e2ec8f708407030c26a8b7122421d340058a58821709940858d050986080c9534073a1fa0d3c2868072885301a429d890d03c10b0e0af82c31b0a10a2374ce0900211b6e02282388daf401c0e18ea88da7006467f46d181f208aa223c375088d1b360b0893c8d8b328c44740c5841e256c2b680c48d870dc473846bba1ba3c7a294c0190ea90c2611e83090f1910d607a80f3002108fe34a8699086a14a20a2c23f02891ac611f89008d5f08fc4064593847e164a350c23f258d1a4e11f90e48d1f08fc9c6468b847e4bfa097c23f025d192e11f87348c9308fc35d4645847e204a311c23f1021183e11f880e8b7b08fc40545778c0e183c3f3451b806a37ba260c0110a7615ba25ec899025221ea248c3ed1fb110e626f82ff09850cae27286990aea0cac26143ab80ca0162120d0df2b661f0a117c49f0bcd067e3e287ed07561acc21c41478d020fe444d40ab80de051a030c27f292e35ca019c0d700c201140558bdd006627bcaa88bdb078e067c293853b0a622b841208bc3045e12447848fc5053a09a48ea8bae89234024019830905361924322886320161144340857717c1) (ReplayFast.packedGroup 6 0x9476e83851ff6150c1c790050062037c8038fd7099e1a1c966856b223214ca067c1130be6402401880df1e32401c267811f200a0e3c13683811dba25947d98ffb019e01bc2a181e7085e0f84527875127260544370900303d60ba471e411fa01200c406f90071e3209cc7e28fd70c7e1a1c966822f27c9044e0478fe71e3200c494080df99be03f414a408f811e1d04018827303c9023e78c8031200e133c0478fc5052a18fc06f9003024a40141fc900b09d64e4c9d9811f07060e447fd8edd12c2044c0f3411f880210bc78c8031200e133c08f8edd12ca033c530833f06ee3d940388ff2823f100478c8031200e133c1c28019068e3fcc53d833e819f3fec8048edd019e01bc08f4125811e3f1406f9003024a402c1c6900907023fec2a18031052a401c31f8f191b920e3c76e89650ea248d467e82410efa16d42d8867909ee13d46b987c90c1d04961c08ffb071a0d149c940df8062401c0478fc50c7e0a5478c83eb07de4014805838d071e09b48048edd12ca3ecc01286c526be229413c8ff31eca4cfc3ae40d384e6402a047c08f01fa3aa2047c031200e3c64139900b0c720fe4802838d201225247eb84a101be1a0c48740319e32023c80180d307da0fac1f78fe7200a402c1c6838f06a20d5c80489651fe63aa426a8031052609cc7e240d3811e400c78c81751f8a034c80585d709b218f40bb85fd1d5220f41ab87ab0449034e78c81751f8a023c801826d1f66034c7f38a791fe623cc1aa8ea881a7034c80281751f8a3c641c6838f06a20d5c80489651fe63aa426a812482eb023c78c8175035e073c9408fe706a2099c6fa41759fae3c64069900504e6402c26c808f2006175c07e8ea901be17f4432900909ba0e3431a8a5e81bf3c6426c8021107a20fc3d5874f24d206147f3838d2599034e06f827301a63f9c04790031e32567c53d8175071625820bac0df09be034c7f3808f20063c647fd83f125023ecc0d7897b0bca141c43b854681bf3c640698fe7011e400c80585d701be369c7e240df81fa3c64805808f2006034c7f38ea924d21ea441485651fad034e228808f20063c64069841501be402c1ab85d71d5200840bb8fc502ea44fc805845106763ad47eb417789b218f49cc818282eb141c0e7805b0ef6455a06fc08f07220d5c1c1835104da3a4a069c08f2006034c805835706a23fcc06f8d2904da3eca06fcf191d5200843ef872304e63c24a0240d39e32402426a808f20061a04069883d1471034e04790031e32402434083571d52245c7e287dd06a23fcc69482671f65023e78c80d3011e402426a80df200a05d41fb8fe706a20d5c7f98ea91e1200849b6940482eb3c640698fc5011e402426a8fd7259a34c47f3835106ae3fcc754812580620a4a069c08f01be3c64139900b024a03f4069412581be023c802827320160fe41a882670096086411d881f0735034e7548021200a40241fc828b1fcd023e06f808f14ce016c157900504e6402c1fc841509ba0d5c1c8858b01a60aac15e82b9095e044c716886d0ed1023e20a8f191f8a04941ab8351147e3aa400884c11fe6075c01893712016178c0478d2a824b105426e80df200a3c647f383f7024a141c94081af1e1226148ab854701e64754148828503ea05da092cf1912f64a0206fc125062a035c0ba900b1e323f1400c838d1fce00a43a084dd250224442aa839312f6175406f850714450c5609283151e323f9c01487412012402c145ce030f5a1d3c1454315a01204948058f19071e3b741c08ffb0a86344491a41259e324e4c1398dad1ff60c541a281251fcd0d168048f19071e11a42408edc862b4e4c21f82730bc6501c20a86470c8613c400c85cb10e104966d68ffb2012150c9c9842f024a366c7c987a30f5e0db40378edd08d601da17fc63b26bd0b8e27984f50d410b6651f91588517446c7eb42259c063f9a0f4c3811ff5079614a873283b71eb43918432839b09a47d940b58c0e395c2c280191be602d44ba414185fe023a05bc05f1299016e06b8045016e016c07e83610572171a05bc05b082a03f41b0405b81ae0c1c04a8351016e011413784e7039a0f54614955900b607948ca8d7d166a46740f4405b81ae011418384e7039a1634aac8c2907aa02540a0838300320d1c1a484c507ce106435f826723ba016c17141cd8ae2035c1838351016e09bc2738383044a076c14591d707760732145c01903b614442618e5d01ea03ec6be85c9015e47f2112c0d7060e01142738019044a14449d680490516223400e80af19ba01fc138c0fb0299089606b844483d30af40a5414181ae340a099c5750b0a04cc1a28019026612fc92685850aea1a5c00c869b0266162c23e84c32a5a531a099c6f9071a0e4c1c3846d08d615fc2c285750b16035c04980190d361a5c34e867702660c5420288dd028214040f483bb06861d5c1db8b1b059a0d5403489c100ae0b620f4c8d50132236a099c38d072611ac34e867702663b748058fe7004e0d9c80195011f6617643a086568267162c37c838d070e11b42bf80d701261a6c34e8133239e22cc6538a1f0b5a0c6404c89c10546378c1ae82248267162c2c786cf0df20e341c3846d08d615fc2c280d70126006434b869d08a215740f482710f7630d40d7813306bb47c46f180990776342ca54427184e2110403494df06ba)) (q (ReplayFast.packedGroup 6 0xb8e1e3800883f32954595846128a22c5424181f8816f02dc85942d98c5e198211cc017139a0f0c8788b1e845f2c7c381822e83f32d043788017139a05642bf82d903f2122c3fe8801229a42f490d8b1f25a2021c52a82eb05c22b5c5838669064a09d4136823910b2078c4748aea83f315fc37a8017139a231c1e18b1f0a42167c8a58d69045a10e452a837105d60b842ad8ad703f22c1a16cc6f51682005c4e69217078608bc58f42af802e27345a083c3163e231c36a814a81b7041c378801701b62732156cb41002e27341568b4905de485c1e18b1f0b3e0dbc1db834102950ab62bf846b0cce1a92152c963163d0a5614a8b4516922c5452a82ef02a61b9406b89cd21da1e7439d9597054a114449a8b3c854b11a46ce8d91163d0a565a28b49162a29545a0959b01ae2732145c7f5139909ee043933284e30ab4158422785d6023411342419af6015a117c59f0ad243c2114c601201a0fb47f5405b871a016a112c61d22d508860f188e684330c2c91283e883d30c2c9128ce483cf14ec1b141e588ca36da0edc33506b1074e2928d18839f03d413841cd803230020e4c6f311ba08a20dcc397073204cc237414d82ae05d2040d375010205320dac75d1bd24eb20cac1b919c600220c2d3fd00e2518a0c0c6eb0dce2dea0bac6e50762246a089c21d1af6015c70340ff8d8252ea06ed3ad0a160ef2047c1352b2901967de863f1fb900c60328031008a023c034952c811f0d5c1a980fd00620e44273838d0706023c04a806500d2017c07f80dd1dad03fe00c941f239e2c8c65040dd81ba1d7c07f808d1386107c4e240ff9496107c52640dd81ba02343af8a5081bb1d7c4e4408f812a0194022808f255a0edc03483a9014e037408980ff0ebe2b4a089cacd1ac6044a07fc41f08c2276c1e1906881bb2e045c3841f1705023e04a8065008a006402f80f10c1a507c8e7862916460f9a018c33500623b5c0c0808f030a037407e835300ca0d5c1c2856d0ed61324a7c893901fe05d42b381bf0c7e252c41040ff89923cdc79d80ff044216dc2e841818062061406e80fd06a60d5c1948f3f2076417c8368ef51612133c0df863f21420e14242881b20ca1f4c1d1876b0791023e0c280dd01fa0d4c1ab820f04760e143b581750c7e042424b8815103a2064385874f1046023c79f905f20ca133c0c0950b21a9023e264910b0a663ce2018c18501ba03f41a98357006206540438f3b20b6023c0898965004a13dc6ae40319e7e40ec82f81bf004a00c20cac18501ba03f41a983571e223f4c3af8d1c830b0d5c7ee40dd81fa0d4c032835700b2061482e8ef304d240a413a899720fe065401e81c902f612d48ca80dd20e5065683e906b20ba3dec3d99063070241ac83b84851ef6417481c827b0f6a41cc13a8195132e194c72793811845065683b907d003209d41f189970ca641fc353837706ea1a0442b8c2481bb0fbc06e418586ae1dac032805901fa06141078d7123da09d41348fe11f5e06547ae418586ae1734032805901fa00640c280df046d061613a89970ca62ea20bbc069236905d6819903b207240bc313903082df01141d2858c824b0f1466a411f8b9208e2089d06b1e7606fc81940d3a55a227a05dc1db24d1023e819863f20d500c631f935e801300c4004900901a63aa4047900b09a202ec7b2811304d209bc7eb8fb31f8a1a0c2ec81b704f617e41528785106d044e047900b006218f41378fc48177034c7548113200e00c41378fc50dae023c805863d0012402426882691fae3ecc34185d9121e20f441b88390e42205c41180550a3a02ec24f8059036a3b72089c08f201600c4089826f1f8a18f4004900909a21514107826900963f5c7d98edd0d0617642fc88391046047c1fc81b5200a150c0f4411f80124024047900b09a23f5c3418fc50c7a00c41348fb30bb217e441c8823107a1fac41a816f0226012c76e85151b920d44215842d1fe612640da849d080e164437685410d25044e0049009011e402c26880d31d5200c47f3874124d21ea4414826f1f8a18f49ca81cc81a700c413a80d3200e402c31c800920121324018817104d23f5c7d986830bb217e441a90e107563b749038f9301bf03e407985c911ed034e018827504de01941ab900b1f8a01641348fe70c7a3b741a78fb2819f06dc31e80ce801300c4047900b001209bc7e2863d05b206bc0e581d31eca3aa41348fb3019f09ec15287830f0e036439090c707ad0026047900b00623f5c274855d200e132c31c826904de3ecc7e285d9032a3d940678edd147e06348f681af1d520d8c00f8339071a0e0c8028eb51ff60fe42ef90d700de0024386883d106e1ebc24f80550fd6205c1b5842d092e121c2df40cfa12e5262047c275006300c4803808f0c7e18e40698fc4811f044c06783910226033c08f8fb304da402c1c690050aba00c406f808f1e32401c2678dc902ea049478c41758e961d1c4148817219e125c28e867f0cf60b8a08fc113019e0e34802803101be023c78c9007099e047c805839107063b747fd806f02ea1d143a387af0fae205c1ee851d2006127c712939282eb3c6408980cf0722049676e80250062037c3fd9006823f133c9ca883f0e9e4f8401283911db9033e0189007019e402c31c900901be023c78c8fd7259a1a0c2fd888e819f40240898f19019e) (q (ReplayFast.packedGroup 6 0x4ec20d86bf0d9e000c9624289813e02840198453192502b618180ac83b7035c8588432832b0abca71843125150496210812481eb02d4183405b8572016a059c34103b5016e04a800901ae299c02284e700b610542e3838d0a0612bc06b805b082a299c1a880450b8e140c18384e705f60e441c6888911aa08741c1826f003211cc8db894f08ce1f6c07d80f5032a103c2e4944f01662ff473c41958422116c84c405b8872035c0228a6709ce09bc00c839107060e3402d8113006a20243b386ff00260a2402b81950f6e1f9c2f284ae80b7299c2bf805a887310e45338e5b00b510e607e80d7008a299c1c183bb245a1edc13780990c6510ceaa888d488570f1489c4419947e24ba1dfc0d7057a182c3658d38834b16cc33c864480f701ec04183be81bb3854020c1a500820372186ca3f012e0e6a14cc7bb255908be55b800883e3035c022852b03e214ec29c8d2a83e300642ba824a8347294c59481a3166607c421080da83e3068c5998b292aa2107c59f41a38346554406d80d7139605440d19089162607c45a38b290bea08bc9858b3a845f0bbc37281ea83e34d940d1c1f1168e2cfc59484250346036a0f8cb3f0dc62ca423080eb01ae272c0a8842501b60ed473e83a9163a1edc19b80a11c3208bc950859915aa2c14574933903e224dc09b422f88c608ba054c15308ae37ea02cc0a900d202a414c93d305363584186886101ae27fc20c80a9061a218414c93d30a722c9402c948d1315016602c947688330234592430d885602a420c830c885701a405444198a7252c2186c29927a50b0e1e386ef02ae02348ba82eb11321e74094873b02290a66146894301ae0b8c4ff428d8072002213ec47100be03e4079801d023f0c0408f424f8c4217c2105c28d264107f6119810e81ff08ec07f8844821f09bc20a8419021e0d740fe827307322254a2f8c21073e002400b846f183a152c9e48d63080a514413241fd882a14dc137841906a2257ca2f860c821f10cc20a85570b4208f429c80090856173c37a810f049e439c4cf813d05863a947ef8f8d185a3b5a087c26f082a1064215895f024609f40fe80090b42173c36e829b002e0a642ee830d0f3a1cec05386f504ce02bc43681cf021e117c081885d04ca0462087c1fd002e15f420a812312be09f42d085cf0dea10cc0e7820b021e2bd20fec415024614e49a29319262a454c02481fc8867005c2d08e1b013510ae20a82808833083c42d94f9002e15b20c4c4150311049606b82dd02ca049464c4407955e2aec20f8ab0880b12447e843f181020e621f4d04b05cb194c06d42c39afe09920eace5d29a900161618bab03aa2e8caa88ba9014e2e4c0028b9b2112565c172846913210b0e0ea9365174507565c98005083e2e6a049c1d51be500165c98005014e2e4c04982c2800b2e8c84480052aa22ea2002cb7b26ca029c5d590ed0f3a1cec1f4800505360a7c1f8400582c22dec0c09365014e2eac876879d0e761e5c41d83e901ae27840a8846505ca17d40ba8ba1021e0b5434686730f32210c07586ab0a2a473c202806915aa015c0028cd2880b385c73f409381261ae4202409388c20b0c318862516c22ea4049929b16f5024e14f809285872eac1618463014d0b0e5c98405090603ac06b82c3076a2dec172821d242d10162128ba887e351045b043e9814e2eac2328b7b02a6006c5b6409381262e6c20f8b928127024c5d484251725024e24183030c4a035c980821d2262024ca4e43e181ae0872049c2e50cd20af423f86f30c16024c35143d783b615340228307115a0d62183c38303b70edc2d1804503b6139c5b141db8b4e011400c83070792130c3dd81da879312b46148133095d0ec664d81ba874b42cc16686cc855f43b49f7923c813b02741578acd15a6361c4dc83c709622b541b793a50682107c56742af813a2b4c228922d1592485c2358448813b241404e8ad305c62b5204ecacd08de2b4c45784510afe0e9456483b1242e109404e82ae87632b2405382e1158e19a423f842501b50e9694d846e86db0064223436991ba46ca1b3d177283e0d449bc435d81ae03ec07a8832869f0aac6d842218b2e1dbc4169173044247fa1a3c35b00960d821a2c0571382036a19fc75d00ad0bf617e8b8903590cee1a88e5680b3005c02c4029804600a474542d985b230ca192c06903cd050634c81408343167c36940ef81de0682185c0d700b1039627180e4855b015c266416d82da2992001c57500050aa655682a8854b0fec48842958b6a164a05fc151017d0a2e1b78d7a847330a4aac8368844b12d430841f994c63cca06dc0db168242240fc829501b64d945a041f981b6517c5a040db83f2089406d422f9172430409487390ffd08960fc8b4914aa08941858b45002e273456b808d266208ba112ca5503f22d242418c19044a2c1c11c8b450516197408282e9243a38cc1e380870aba2da44034239854a29541128b0703f22d243818583047249b2152c1f901b72c5414a848303f230645a480db14a9089624181f918322d2452a8225162a0a5406dc0db055a2cf2112c8c51192120c0fc8c19041e0a9457587f5139a08945a292b50262231c0229445108a34143aa42a583f22d242418c1914aa4a540f88b15052a0bbc00b89cd23f60a9218ac2d9294907e60fc8b450617120c00480d71cc9) (ReplayFast.packedGroup 6 0x9f411580990d5239ba01bc06323aa0b341ab835300d200dc16380d2806f0b3402f8143003200dc180801c806f0d5c32984eb22f6035c00c804500be2a64956806902ee55941cd816f08e200dc2a782cb00120844089406384d209b415e8d770ca6125402580d4808b0af402282b106a20d5c27083812166035c29d84950a4e0ea4aa880190d9611bc33581cf089d0116158835106ae0b341c083b9071e42cc06b85370a761254022955104d209d436591d51a6634bc49980630b4a053c109c009046e078c67188d511120c6451081e505de084c14e8fbc80c70ee4004806319c6222418c8a2105de1ee2158c653056209d4a2d42b18012194c13a826d23aa4ab41c694610702554415880d7059a0d843ab875d1c750ac61c68653070255448bd801900be0d4c1d493b319ce0ac423743698c36183a1a6c5f526990c761378fcc83031bbc0c08b7c85f73b048ca42d588422dda167c03d29910b1e09e80af06f90abe0f080da8513394c3044287a1c639cc3159194849b02bc126845928ce239212cc3191ba61eda0bbc17701bf28fc06f83ab046d037e0b880de84ab23543db8a1f00ae05ec092408f891a023c247424789be0c244cf422188d64b120fec669234624aa0edc0190aee0b6c05a40518de601420eac6530689073e9d983e504ed07261379372832b4ef43ec86108327199c337417d8b461d5a0b9cc11053a317a0b6c02102fa24920acc019012504ee2038912825b006437a88470a19049e0ab815b13bd048606a810e823b12ec1b88410822b016c316810e8223002c04840cb99c211e2063c05b03f902e626e86a7018e520c05c84e3095a12ac11d823322f24ffc123846b019604440e740cb8a5a4cac6d840b989c2138c26e8c53120605cc25584ad11262e92054cd2f18ce000c0548c3d144e2a946f3879d0e7604146fc8157022a2a940548c3d1a5e319c0018a271bce1e543c480cb198a0b3c12b916f03c619743cb883b1bf2055c00c808712e62e4408e837b11f6109c1658c910be60af41b782770172061c60a825518a22c9c35a8032823b25cc5c88087154a02a461e8d2f18ce000c6f387950f12032c66292a522dd032e6978c67000602a461e8a27154a379c3ce873b020a37e437780190c16032c5c8897310f634ec2288c91023a55a42ae81c90ec616ac019411d800619640908d15263e00ca065c60b2aae11448e440a9803202a421982bd11c61152054caa5000634bc63386ef144e00640548033057a02dc056932d1722226425e80cb0142013464883bf0c9902b66a2917a8153319c3778aa5144e027c44c8b9100320af436580b7198a17ac9778d0521da4994454879b010e194c8bd841d044101466998651062e07248d94003954e035c51480031992049c63482ef21da1e74096873b00a2023408e4051827602a465980e3015a331c02881a30542000c6648127154e31a487687990f02035c5148795229a0a1c019936103264c5c3cb883b0f1204b417786df12da2e4c0ac8e1d187e19748b7837b04b2449c0b6415980a2068c09d80ad198e0a840548cb3000633240938aa718d243b43cc878126c2064c3ce879301ae04b41778a2902a225ac65d923d29c6065418e8174824f42240548cb3015a0d3466340a9a45a2a9c0018cc9024e330423180ad198e01440d1813b054231a487688630f3a0abc0548cba824f02b46638051034604ec0018cc90dbe2a9c06b8a2902c24224634812d05de43b43cc87950f0245344a382a1024e040c14382d5015e00ca09dd22d000633245538c6905de01440d180ad198e0a8c60b82ab1f7904b6553845108c6565c6604003815a4a6c6348cc7154e01440d182a3158a1e743e4801900064d9466080a910c632ec21184510cce32cc98981d5051204ec1a4801c815b02b46978c68815b55446608aa7015a33240ed86fa815b182c00c82c706d21ae2028c051057e31a2028c051040e02b2028c30301ae28a40288cb3040e331c30c81590f321e041a682fb013e04b4019434d8846330217dc207198e05643cc87810f3a014465982f301ae28a455381511c42305c0719317025e095c0828107187e1fe465d4207858a10a2028c2fb058a18941a6820700a23302103ccc9154e076c103434d858a14ec6b242fb81ae28a45538151198e1bac0ac879d10061f249a3813102c233040548cbb055e081c2458cc908a2199c22681d5051102a6660880301ae2a9c0548457020e0bec46a4159958a2a9a035c15900d50aee15d853b199d076e66486e301ae28a417781db0f3a490a0edc46301ae28a424188d500320c1c15e8cb311c60d3400a8cbb03b602c400e434d85de1cec05f893a860f03ac1da4003998e035c9b288d5058e33042118003194e32ca163caa7253631a49b28cc101ae11442358cbb020e002446a82c7198e0bec3ce80ad22590bee3c9842319660d04653941f06ca0f3c21b42c781ae4d945538a29253631a466086f108a211ac65d810710f610645c942af81ae097c46a428981ae28a412f8c9301420d941d3833706ee006400e805f06b507568e780eb00320cd43358aa72626007423181d5069233241ba813a815b035c056412d81ae28a409680a10512324c60b80591345000e1b883730032108c65980eb239e1ab41a081d522860d342e183b306b21b1c00184df0d3d04ee23591cf058e))))) (q (q (q (ReplayFast.packedGroup 6 0x35c0a1413181ae04c2089c0d7022512c600c86d0824f035c093444b8032112a08ec0190239096606b82588533006414c427d803209f2054c0d7015102de00c80b6815b006405640b381ae02ca117c0d7045d014600c80508473006411c43d781ae0f5a257c01911ad061600c818483a700640e944a180321b0a24fc0d709f9026606b8098893b035c725407d803201f2062c0d70189042e00c810a8937035c2ee432b80320caa10bc0d7042d125e00c88928923035c671448781ae1a12240c01917390c6606b831888ab006422a447f81ae325223ec0d71c19119e00c846688f300644354475803226f2239c0d71065033606b80cc88e30064468446d80321f5222bc0d70b01114e06b89a6889f035c510444d81ae38e2224c0d71c6d111e06b8888879b00641e6444580321cfa221c0d711a9110600c8b22887f035c3db434b80320d2a21cc0d7132510de00c892288670064471443181ae21fa216c0190f9d10a600c847488470064a6a441d8032214220ac01928c5067600c819c882700643f3441180321f2a207c0d7143d101e00c84fa8137035c04d43e581ae27a21eec0d710f10f2606b8874877f035c4e243bd81ae26ea1dac0d713410ece06b89be8757035c4ec43a781ae27921c8c0d713a90e3606b89e28707035c503437b81ae280a1bcc0d713490d1606b89d08643035c4fc431f81ae27aa186c0d713e50c1606b89ec8603035c50542fb81ae28da178c0d713850b9e06b8a2c85cb035c51542dd81ae289216dc0d714190b1e06b82dc8563035c50a42ad81ae272214bc0d713b90a5606b89f084cb035c4fb425581ae273a125c0d713f9091e06b89a8847f035c4da423581ae26c2116c0d7147508ae06b89f4843b035c507421981ae284a109c0d7142d084606b8a1883fb035c4e341f181ae28420a9c153043107bea1d8d0083bb3efc78981bd1d4d076679081bd1d6506de271853c835706ac3188db082e717bc70f40878202068a03fc3eb07b901963bb85b70e921d1c411881715f5018e7528515099205cc18f800b0e36030c01394fd0f4a205c7de807f00ca126c48f8db9093e13d4031856304ea22f47f040639b6653f43d487e910521eb439580272552441404383fb00c6312414a87fd1145021e13a8fe080ff1574043851502e6078403f897f002105ce75281c31f7904b600c80170a4204b46b441718b6e125c264875282df178c17d4093802e035c049407f932e0b9203ac07500fe08d20afc969029f05cc15082a31805050e4f3829d13d5050600b92588273005c92c82010a8d04c600c940b1531040600b85cc81eb197409c40d3811615848c940b1803207f201fc0190d2a1a640f8822d10e608fa00ec0d7002e024c0044017882a160c00b952d003a01a41b1401780b603d406981ef003a160c2b8857f0af6005c00c805b06c625e4916803f01f203cc4198101130a02c402b93bd08920ab2080c29724ce36c4288826d0b92042c3af851a81eb01a46b040d386b2007602d841519f248b400e806901a5007620a85830afe15ec00c805b01ea110c008803100be042c00e40f580b600444e087070061034e1c685830afe14e42bd8019012a0d8406980f5059e144491682cb003a042c7ed40f58a72016c0ef40d381a614e41b0838d0032016c989889703bd034e29c8412816307641a24093947e034c9b284e700b615d4049849506a214ec07a88d5143e006423381248127034c05880f506a628fc02d801100b6024c06980b1267e03d2058c09301621b0436780d326ca016c08083530caa01a4080805f04a9040602d81e103a21eda049c0b101a615d451f936500b605dc049810100320d84284824b045d04062738a3f0032016c0ed83c90fcd02c606985750706006427381011a160d0c3ab80b1060a130a080c0d326ca28fc02d85750202024c0bb801906c20b6c117410181a628fc9b2801900b6040416d8141016a044c018929b01310406069857507064d9400c84e700b6389c0808353076e08ba089c1dd1c75040600c845501a64d9451f821d0aea016c00c84e71c4e0e4437c81e104b2355a069ca3f09ce52241c1805b01a60edc3ab83530599034e1c68a3f012a2354510821d11120bc4190409382e213a443392d50b19018e1fd842c808f3acc7b681b3036e09bc7e74037806e04d400c804709d61814049827501f20efc13680fb02be0114031800923aa559406b88890632288421987b705de119442092eb0c860b9c1238c1e80c7011429d864f03ba45ec03891d726260f9c73e4047806e03e407d815f026a04c40a780452aca035c00c8d770ca634cc69c84e10a4e0d4451f896f077a0d1c023826923aa24cc1094047806e03ec07c8d39147e0114329835101ae55946bb84e10032149c4b781351a660ef400488890f6e288421984651e023f2201bc2bd003200dc1c280470ca6018c02f807c80c7035c00c914510a20d84041837323ae09d436d8cb4808f00dc031801909c2149c1ab914510a20ddc1bc83e310ce22a44698b0f0ca100de0228019006e14ec1ab8495061a214201bc0370032194c956845504ea182c69780d3008e0b24018827d016e0992023c101008e0d82069c6531a5e1814305827501ae0064956845509d645ec03180452aca12cc8e7816f276650d416580d310a245e42b740d381ae0064079805f0062) (ReplayFast.packedGroup 6 0x20c1ab945f0a6e010c00b8367022b338416341138012020c1ab8ea306a2517c29b81a10086005c1c0808d01ce0d9c163816501863bac77682b71ddd039e1f183e70c524c82046c08307020504100835721660b341a885250a5e112c1bb837528de0a1c2574083a8a2005c021839928be14dc0a085af045208042a380e7249a0d5402f810f26423f3476a8fbf058e04ec013808d0a3e3e2c0418974821f517c29b80090342050455a80cd0786057a07fc043022901ce268807281f706ec64683b0818f143c92440438086017c3c78043002e0c2c07c80f3046611ca021c0430202044c11385250a5e03fc087404382420d6c08981a1002e0d7407d809712ea0d24021820502260404a2f853702821494139812106b60aac133875d04de005c4bb852f025a048c11480c7026a17c48d58289072904860808121022504e678f8f110d063c8209acea504a23c42089c14100220c2c089812d002e08cc03b81350ae626040e98100826b0c2c00b823322f2083ca28812d028216bc106853f026a29147888fdf073a3a9209ac30b03a2058c0258138822708040804073861e2122036c06d00e6044c02680fd00d2002c9168258822709cc003827503c2074421f4073800e0d8c003943f00d2017c136843f06b201cc19f406d806e0c940038359087e09b48ea833e800f09cc22381130886001c09293b30c1634bc227831905de1012003c4df022603ac8e78007064a36141d48e7d085210fc13a813501f20d242f184ef02c6116489e4007a39e03ac221844709be044c207826d032a14f421286f9035e01a435b831906b60d2410a91770c52001c13a806d05c2378a10ad393032625d2089c03f09d6044c1a88037024a2564a0f932104424e4a089c4eb006e049407581950226178c9c9842308d6064c1ba81430d920d82089d1cf04da43f4a0f834906a609d46788112824b049420741c180163efa052c4750829002e75181771d46070400480a5001507e631b81a4814b01a4052838f06fe565c1c2835703f218d40928241115507e61c2835306ae393c99086bf0d8e1b3c23d83b7043d02961bf81f9014a08540758353083618a472790ad06ae108c1b8821f80ae10fa10ac635024a22ac06ec05f06ae0dc41b9833500ae037410a8db083f33c3c7e187e31da90496092844280170704751800b1f86017c03e400b86ae01ac2a1821f03f23cc4264835306ca329479384f705be14643de881506d61c2c005882e843f087c1a983571f96189c7e0421f843e00c215bc403056d07060358fcc810f07840e8808680c310ac9fc81c100c10bb67588f1f124a3daa173c6bf22ed0b7600984808533182c035892882e3150c0b840f585d203d20c0c5af030109c651f827082b7005c0ad428184e63a8a05cc4df017104c625581308473016c2ac4235802e30a2114c01712bd089e00b82808247005c09141db807e005c9b2898e837300fc2a54185a71e4b7a0bec1bf05fd056e3e8803e826718c40c241318976128208ed551007d02d617b8368816710c4059406d80da0e0a059c9d7046a127a04ac6e70b7501ae04a803e80a34404094806a807f002400b80510886024c51f803f07160e4c11489192726134c098403f8012005c028922d088e10c451f809906320f84221805b0aba02cc26e803f0266113c1ea8d070f2e20ec485840f0a7654b401a403f8012024c00b83971232153401f8f468167002400b922d088e10c451f809906320f840498359016608a448c84d30bc60cac11c40b3802e016c2ae84510266113c68387971076242c3488705081d01460048093147e005c02d8051023a02cc05a8919042e270426e815b18520f5c7a39553068233da0adc05b147e014405a80170012024c0598919042e270426e8515245a000c09e847d0aba15d4226843102b60bac1a0847529de163cab940b5802e02d2059c11d00a228fc00b805b02660e1c6148d2b0166465208ec0510012024c51f801700b6047409983871a560f5c0be836300d235ec0ea417d947e005c02d88ad02fa0d54166411d87b201449168009012628fc00b805b0452085c001847d023a270409e844d02b7145400b80030aba10c48ba82eb0f2e53bc3b28597006647ec0f18227058d04f616d83c718cd047600b8a3f016b076c6954051a45a00240498a3f002e157408e813d0452000c054847d078e0b6c0ad80510be6139405a84872ab20b9c1b682ed084e196c16e4051802e016c028413d947e005c02d8133070e30a414c83b7027a10ec329413d870e016c51f8017026630a414c8757027a55641c984e508da06e208ec01700b60474099838718520a642168756823b005c02d811d00a3194c02883d708770d5469c411d802e139426980b5090e178c2a6811d19ed02d63018695065602d200cc5a9003110468bc8bfc879b34149778dc2824309cc02540ff802e09bc119827326ee03fc4228d9f02410c6e01b835e83f70be404f864a810b14bc29c843b002e10441008e73079a0b3407380ef06a20d9c9908467277a1afc36789750636012c1ba81fb01090f3602f83552642119c364807d03f60f32208c539002e00441aa88c286ff0d5c08041a18b3e00540d0412184de166c2d085290822098c09093ff018d097649681d281030e64040837e846b055c11a416f8d763fba00cc01904b9050e00c816e81af)) (q (ReplayFast.packedGroup 6 0x44e00b8a908223005c605410f802e321a080c017190103fe00b8c2e81db005c63d40dd802e2fda064c017045502ae00b8bbc8153005c5f84093802e29c2048c0171765023600b8c72810f005c6444081802e2fe203fc01717d901e66af8f1480e7003c1378f1d00ca3b8c80e800f00b6000487f80730e9620a41c08267202a051c7db407390963ff2037d01d0d063f72032c01700120194007805b071e2bfc3099597089d0196007805b00ca0e3c3094065871e0cd41c2806f0686342c2208009001e09bc02d8001094a07341a9807305963c6c7568c9f00ca4052039c05b0d4d01be24789d30919003e005806f06a60e141c79597002e194c0e6822e80172704329806f00e6005c037806b00160e6c32981af2b2e0374117400b802e01bc1a980091382194c026800b001e0e040e6840f08fe11a403c81bf01ce40741f7900e80f301bc32989c100e701a406d406f801e05e4329805593820092021c5b70001003e0078009012600042db804302ee015400b8eb30ca62704116830b1bd9015600b804302ee00240078093000216dc32989c1045a0c2c670800307f203b41c080550186070c76d81710d063b5a02ac1771d0e05dc04980010b6e09a47508ea50bb21a0c24c877f121d010e00b8009001e024c00085b7010e3c3c790863b0ca60d4c0218f1b07f2000a021c0171e2a00241c08f17039a0e8c655402583a20aba007cf1d02ee407432989c1004a06bc008820f06163b8c00e826900023edc7ee84a50bb21a0c2fc88391046003c2b585431ff900961858017003a000425281771d5e2704329901d1dc6003c7fe806f00121ec411680550e321c7c38e826905ca08fc3d788290e4e3edc1f789fb222a176448a85f8801f0e0400487b1202a1214acb82fa800f0c2c119400180863ac40038fef00020d4c7fb400180863ac40038fef06ae406c000901f00923c7c007838f1dca00940be807e801f005c0218eb1000e3fbc1ab901b066e000480f8639202e0fe40078009042e023c23f400f857a194a000c0071fde010c75883530002003c80b95970119003e0218eb1000e3fbc1ab901b06a63fdc27b80491e3e0e3c772802501fa01cc7e6400180863ac40038fef06ae406c1a98ff709ee012478f800f04e6073c7e68689080218fc850800126bd001e0248f1f00863ac403c901f0102001c1f683f72022405c048868919e502469c993b309be0d5423583a92779001e00b80811f9a01e480f80491e3e010c758809109be02a40d781b106aa3dac48191b7268a0024aa88006815301242c440918102012478f901b0d124aba040c07904e6407a03cc0431d6201e403fc0fd1f9901e603c8f6b07f601244848f1e80f30fec0218eb101fa3f3431e801700923c7c0218eb101fa00f419492811a624c340d78689041e3ee41aa88e5050a2ff407980f926ea395c622847301020b22024c0431d6203f41858fcd1dca05dc7f7802704ea407c03c84d70c7a012203cc0431d6205dc7f783fb0121012673087a9105201e2021c04904ea01fc02480430e860c7203fc049063a0124021901b03860a6c18582751fbe0fa4329818717fe0a6c1c69373047e0bac1094049809a010c03f81e11f9a3c7c007802122fe406c19e863f067215bc7b580db1fee01249d692ad0f4101fe03f885b04e6407c03f8ee51e3e0084021804d22fe406c88b874d0e522ffc08885e080ff010c026917f00fe02a40b7407f80863c7c0078021009a45fc80d838f070a01fc7e681e1067a0ce41f48f6b1fee13ac0a18ec680ff010c004838f202e0e147ff8f1f009a45fc80d80a9222e1d143a587470e161f5c4148817027e3fdc03f901f0c720fe430990ce80ff3ffc80b84eb0286099c808807f1f7102a6185820f014b2874a7c409184ea407a03cd39504d23ee2021c00901223fbc0118043098e12b427185350a62137c1978f1f203e1eb41fd874f03063f3403c80a51dca2ffc1cc8a5d1c3e3dac01c8417058d02960548f1e80f33c7c7f780a9073d010e00480911fde008c0219017073e0e541fb848500f20cb43d68723014902a6ad8835c814b005c1858f1f202e0fdc026959705da026c054820f131226ac94e4043802e0244026835b0a0a3fbc0218bff06163c7c6cd87ad0e460bb405295af12a102961ad80490712079c3ae8da9050a0acc04b81aa8087005c048804d06b614147f7804307320c2c78f84db11d643bc38d8f6b005606bc0de91b72b160acc7e64043802e00247f78389008600e4221834106e20ebc0dc834b058d024627083511fee0024052838f07023b945ff8fff003e0ff4055806f035e1c94048820f031a216a052d0172b2e005c0048351011a0294221800707f2407a052c4e106a207341b78371067602941f1408d801212147fb901107d6100c00b8cb11b7a110a042c01703460efc1e38b308107005c21f812502f6015a039c63f27c5010e1fd83ed203e36b48084017820203fc0a0945104020214087826102260684046940d01060e041ab945f0a6e14bc0048043002e16bc29480c9059618447ca8ee1202e3ab403990188193020c0a080c90929044e041835102821254a288085021e393c07483572166517c292852f0086005c1cd811308de1bd4331825c822711b422284bb05210216041835706a2517c29b8043002e044c1cd812101ce11ac04281148243) (q (ReplayFast.packedGroup 6 0x1346688e7f28421d741f3826f02de03ea033c11300064d9404380ed022a12dc8bb8125079e540405094e319a21fcc3f68111217a1dbc426957d10be03d4096800510b203fa00ac067096e36741469551002a31f42108c6e802b55441468067096e0054546842115250056042865b00ce12dc146955100761b0405180150dc2054408380b518ea0c443fb8793019a02545e540cd87760dcc4ba40b5810a196c370828d0296019c25b95510076028c35f959708a2145c2fa8421016a213407a810d185630cc603800905ee0a8430d85b30d5d02d6453815107421b848a687ed247a0d940f583bb05d255fc5e240a3843a1084109409583f6102c0a2406780ce002404a8c57007255442108c5e812b002403383c500720254aa88212812b108410e406780ce5544109816518bd019e033930b03e2059462c4067810a025454480670146538c1e782e70075028e601861b0c6a052c0a78517010a1b843f888430c8217d462a4067812a0214544845d020e43dc1e791db0fda213418088a716e610bc62a806701ea3b3c61340958b2a021432d842f0296145c03586e102ca0f7412383c902b602542b185610abe0e4406687f10fe61fdc3c987ef0fc21f1c3c880b50496393c87b833702e2185430b84a7218605d40998365281a0eb46fb80a303da45bc16b837a82670e6404b82ab026505d61e7845d06520b6c2fa83fe82e31654311814505ea0c7c767837a819b091c042865b0296145c31a86e129c60f3c87b824b019a0bdc30d86af07de0b6a0adc65b106220b43c986b129c6316c1254085a6ca052c10895970076554454a845108d21afc6458c7f020e056c63b84b722ee4c846308085079e0cdc050819f1b81056e9b28c6d2aa21084645414b8012052c0ad8b11161a068c1d983c5161612dc1914165878a00220adc1a305c60eca0a5c0db057a01b20a4c5ab08a904761b783410262395c69283b707be104c24b8dc72821040e2cb877110621c5c2e0818f0a2a537a077c5410cb6197c88740e3818a3a8a06fd0ed0f3e0bbc37782f308ba4a2c0fc814c800f001c11b40c5809a070419480bf00d603146eb40bf84ea037c1378e091382037c1378e090ca601a406d80df031a12a4704817700ae017c21a80f912ea06a448e82690b92296c3678cdc817700e40b240ad812e0fc2052c01d0086001204cc01d000900b61228717005901ee0028297078a2e12031c00507560f145c0403580f6059200ec063013200fc00e8e4d006900761078a1d00390266031820f014a216a031c30b0039009e31e8ff0803b02b413a820f00c645640e58e0909c609bc0e482cd004e00740008d7104360d442958009029203bc25780bb01324d9408540bb9fc23a940678f5c804f083c0319159039609bc1348e09023a02ec0818027017e3a7c152814a80c709bc0ad8275001e194c4e0937300c605c40358efd07f602fc7734063801e083c00881af074a00fc0008efd01c63b5c0318fdc82e3016424e8ed482b7083c137806909da07548e680e900be01ac258821a823b083c7049159039602ec0d781c911e2040c05f83fb0296016408e82991cce13e20a5c20f1ae2056c39640bf9fc2088c05f41039dfa3f440ed8d6a81773b647738ed51d0e02ec76440ef8aba216c1348a9f1da5038e00082231ace22fc77340bf80d6000205bc04b00c902b6035885a80bb004c02e841c810b021c543821080f705c4232817c80330a6c0428011245a01ec0e8850721c602b400c803703ba267c01481f509123bc40ec85d5054902b614d81d10a0e01640c181cf03ba0fec0ec4085802242cc166816105ba25d4042837c80f70a6c916806d00b2036c2128ab4808f0a6c166922d008e058c03680b7080e25d48ec80ef0295011e0c5829b04ea0b340ea81ab04a60a6c13a81d504d20c2c859922d00f6011c3dc80ad083200dc4998a3d07f6148a056c059019a05bc0db83ef239e465476f8eab0186002203dc18b053609d40ea81ab0a2a01ac10481e3059a48b40d1806d00b21b6406681b702a2141425780ad00f62e5405f81bd156a118492940bf853601b402c80cd15de05440f2936515f902de0359178815b390c1349178810b39dc0f98a0480db0a64aa8823100da2c5c52b80852aa202fc0d1825505862b6446588cf0dda02cc2459217148a1e2c05b80ad265a2bb2042c06d2aa2021405fc299168502160d183c705320952036c1a32aa200240368b11078e0eca036c2f30166068c370815f060e021403682ef244e1e743ca914d03d20ab405f828b245e0dbc1688ae715ee165c04f824301c6187c347812f03c616f458181030cb207ba05fc2ad05de068c913879d0f261cec3cf82f30dc215e459c80bf02ea4a2c19394e3081a06920f4c1a32b36107c178406d834629441e383b4802f005c03641e7802e0c6a0dbc017036d054e00b8152806f005c01b4003802e000a0d1c0170345001600b800483a7005c0f44099802e02620e7c0171dd1039600b80e48387005c47f41bd802e12420ddc017055106ae00b8c348343005c4d54195802e0c620c1c0171c5905f600b844e82f7005c2244171802e111a0b7c017129d059600b844282bf005c21f4143802e0f820a0c017188904fe00b8a828277005ca5a4135802e46da096c0171791049600b8c5c8247005c5e94121802e2f9a08ac0170561) (ReplayFast.packedGroup 6 0xa7c0ce8bb0816b3c8c81d888f09aa1d2441180d10ba615aa054c303011e02ec02880a3061a055c0e987990f0200745a9801b0122021c04a8187057200fc16c80b10ff22ec47528257053e0a0c791815d2075006e04780bb00a2028c5378087012a0ae487682ef0f2e20ec00d8033011a119407a8beb015622845d8829f206d006e00e808f017601440518b53061a29bc876879d0e76055c1778087012a0ae40c38451003602ac3cc87810cee11bc45087f91762095c14f828301c605b4791408f81524d9405d8bfb14e60bbc04740a98066021c04a80a908420ae40b08069228a29b4046930b17c502a69b28161010e025415c8069228a10845f4408fa6ca02ec040808704ca29cc5fd808f17aa367405c8bee811f1bbc921879b105a1e743e4873102ae0f1447d8d3b1ae644e4069808e80a32fcc02880b4812302d45fa4081812202049b280a90167028c0594091810e025406180910cee030405a8e210151030633b9551018202a2061c087012a09e403480c3010e02540348677016a037405482b9006639fc2108120818714ec16281e727ae537a060c0b50177021c1038094816b028c05a40ab94d202ec5e080c1176a02ac5df80a3177602e49858bb8818302ac5df80a31776021c9438094817702ac5df936501462eea055c0bb17760a645e080ab07ca48b45da959b14d102ee9b29089178229a45da86fd287a2ee405cc08d006502d603f8bfa81670a6402840a1802607dc413405181664d9401f8087012a037437683c7014200cc539846104f6014203fc07f0167028c13240a1803a2d52049c01d169501fe03f82e3012501fe05980b5025a1bec03f80a0816b02ccacd80a3179502ce04382bf012902861e380a0810f06bc04340a18786048a043d22d0066028404380030166025405a8095057a012c06281a6816b0a6c14e804b1762194c8ea8deb04d60f4c3af40a181660284001801d012a02d41a280b901ae47546f5827104ae0f9419088b706f102e61bc8e0b083e0f0414a8307060902d617180a08167028401980b3084a0b8c13240b38066000c0508087012a0c345f9851705464fe45e8842117ca02b61a0825f01ce0f62050c0870152028406e80a3884a00ca050c01d000a021c05480c9000600241e18123012601fc20c808080ff00cc046841f00fe097c0904087810e000c004809326ca020401c9597011a11a403f408780124d94001801d010e0d145ab8157078a2d346ce8b512aa22d5406f80a6810f55440048a3f00864d9404a80870142005419a800f00ae0b3c11240a1ab2e11a4004803926ca028c0b7854707960f9c00b81c31435021eacb8009010e03f413780a08147290c02b4087947e0004043838f04de0e047718b5f1e3902861b18a3f0002007404a82730a8e25740d9802922ce0fec3d487a71052208c0b5887c812b29040508003012a422457340a180120254573936515da43b43ce8793077a068c1e28adf096e36745718ae5230e00ca04ac0a1077a068c1e3922d0006025406d80a315da2904056921710c60b8414d829f15ba0c5456d40ad9482118401940a3a45a000c1de81a3078e1bec52040a1803a2b0a04ac29915da0ef40d183c714821bec6978002811f16548624077987229f2025c04b00be01f402580771a660024aa88355003a00541db8017028501de0258355017e007429880150c8e190c77b816908ee09346ca404b8a7600440258275062e1064035820904d20c2c00a80770c42093c9b381b9087901de00a89211de1012e025853b002200742938531002a34bc20c8dd71bc242cc03683cd03ba07641fd8a3c809714ec008806b1dee13bc0034017947e03e402f80f3015a25d200ac03700d6005c00a823b01ca021c1ab83d104ea13840438269037606dc0b780e5010e00541ab82cd239e011c709919500123f1c05d83ef1f9d005e03580150616012c119808700ee0d440258385039a4d9400b8008810f09cc0438015806e00541a884e1003a00240a18e57026210dc0784015a1124d9400e8015074e0e441d580a7011a4c2c14b408da1da1e7439d82ef08ca24d200ac08d0012007400283c506a20054aa8808f1715005600e80a7000a0f149b2808f171a0bbc00a84650bea05349858b84811f023c1c083b911de0eda046c009003a00141e2908900062dcc29d84b716fa0b545ba408784de016c025823a810b4d140a14063a6ca2cb200ac0630011000e00a8003032a0022001c003057a10cc22a4041817204d2001c0090082043c0018015084a0402020c041078e084c21282da808300540ca814b1906010455a9537066231c2033c335085a0562020c015032a010489b8c83237e04f2020c0150432019c06080b3151e320c09d814b0a2e25144a08195007e00745e3800105f2165c042818f00820a2c38b953718f21db43b8876f18e2041c3ac8619025e0714324840909aa13fc0774085802a086403380c3009a052c641801d16f2065402b8141010a3b247ad830b012e09cc0d9813d002a00fc21085f518e232141a093011d0210da042c14b002a2f1c641819503223024a9b91bf18cd019e07180fd002a320c0a585171d5e0a040a080151906019c19a835118ce119c8df4067803a070c8fb8e90802b4d940a58015010e4c2c00181610076554435f86bd021e17d4210808d01d6082c8bb80672a02)))) (q (q (ReplayFast.packedGroup 6 0x1354009800b012e007400b817921ba22047538293003f00ac4ba4013801a001c00b8011002a00dc06d800b012e0d8424080310011002e0068017000e014c0084007803a00340038017003e00140008273004e002c00a80391f623a9c7f88fd10042446c2ec86830e961d2455c8829104618d40a3816b21b605bc7f5893f0a86387c7f2400b84e60074003801702f21bdc46685d90c66004c34180b70016254c28b8ab8804f007400f8005001a0a6c48282ab056a000c24d827f0f3a1cc40308034803f09cc0bc823b003e003400b80b7004e00b401e82a70eba0d1a01ec2bd001a000c003813704e600740bc80270026145414d80411bc2114c09f93f9029201da016c00d002e4eb41a34027803a005c0bc895d215606ca009c01d002e004a00fc179047645e41398975005602dc139817912ee007400b803d16ce47da006c2b902f2005c0f08015001a06bc6798ea6801b01ac0008179035e009c00e800d047a0154004820307e62874022400d80aa009c91682b902f2005c0f08021035e53fc3a68721003a012c002801b0b2e0be40eb818f19e61d1406c84d5000e06047e88881005a3ec400f804d05264f5c3b98645001a09e42ed825a80ab0ae40bc801703ae45e40388027002e0d6a029c179047501362a0867d0bcd01160d78cf3004253fc3a290e109aa0ae40bc88811f1e26cc149402da80a01e2013c2b902f2005c00a81e0801700540378072800f09b400380b704da001c00a82670015007e2cb802c800f001c1338050802705e46c1400784ce004c133826d000e05e400b81d7032e066c029801f007e4d9411a8239009a14b200fc01f02f2001c00b81d70336009c29a804c804f00740bc897702fe1d2c414801f00a6001c00b81d7032e4ee415f80450096016446d80272335014e0bc8007002e075c0cc806b0821007e133826d0ca6007a026c2631b860c240ff8e05254d01160bc852d2772175409583db253a014a003c267000e004e00e8013008a00ca00fc01702f20152009c26d0096194a003c1af003e05e400b81e103ae141c02682fd02c200fc0d68013000d01360bc801703ae06bc1d2804d007e45e400f4027803a43740134007800e14d416983cd1c21014e82088652085014600e8045a79a0112026c28f0339011600b817903b9005e00b8045006e01a4019404581f203cc00b8179008a11cc00f806b0d9208f400085c907e633cc4278f8e808b03e4079817900d6047c364403da50205e40008ff10bfe2e3a01acacb1c2a007a018c15f068222aa00bc031002e00d401e806b007701f41cc403581fa00d401cc01d279900d6018804d02f236340e04031835e0d4c0358017009a05e40188035031e0074004803b0006011411d8039000a126c9b29551014a1bbc0e382a30e0d01160d78003003a063c02680c7030a08ec0528285000a0604053849b05c2071c61982a316dd00ee1a9806b211200e474181848073007411d8084806b005402b4017802e013407180f70d91005e00b81b1037e0a6c0d7801d1ed2017c01c8ccf255a171437e93cd1fda01141a98e85001200d480a4039835e017c00b81bf03623da400e93cd096a3fb4033838f06a60024acb8082802f0a6c00a835500d6012c00e8009002e017c04d843908f24dd40a18161211224f43bc4033807648b406d8003034600cc2418051007200241e280631642108425b8b36807300240ab81a3078a014c06f8a49096e00e42108a4c80a7565c01c846908422c6425b8b2e80a3036c00181a308ae095415683b502a6565c3cb846910760bc41a681fc80774d94019c00902f6057c06d80ad2379007e00e8099003e4d94019890505c62b4a019c01f0576007c9b2801d01e20024017c143023a0f641a080e6803f48b400e80a7005e026400d82b90066007c5bf83a70dde00ec22f8ba7078e45ac40181028077007403481611c4239fc35b8551173e24342108bac803f006c916801d0132029c0178033057201a42cb82f90dc201441c8801f16f205847108e7f0076565c02e8b5b16ee1b0400486d308d2187ca3f807a80a348b400e80a700360264017803308ca0ae424d806921da0bbc3ce87950e764534028803f023204a4122818f03be005427c40518572007424d80a700d2026400d81611c421adc2a8811904d209d40948fbd1d4a3ebc7f080cf048900ce1d58b9716ea566c1468b90805f007456c8acd0006026400e80a7120a566c0468ad326162b4200fc463005e0ba400f402f878e1bb4231801f020a055200fc597013e23644458d9322d6157c00f87fd229a0914121802f23021d84029401b810e025402892870066014400d807f178a1084aa88bca80ff0144043809500d20ae473f405180a2021c04a808100fe0b0404080510036021c04a807f1106024a040c051003648b40598bcc80a3006c9168bc68037023c05d805101460204019801b01220c0c00e8b5301520f4c16c8bb1061a0a7c13f879d0e761e540438095057202c475180a114de055c47c88fd05e625d4015808917d61fe4235826d2aad0226083845b022e022404580bd0e12038445a40a980660c0c00e808f017601440518b5314de021c04a830d02ae00fc0e9879d0e7602a45f5810708b609ec08d40a98176023c02880a3010229bc00e8b53003602440438095030e0ae401f80a9015611ac0c980b5258a) (ReplayFast.packedGroup 4 0xc2c0c3818b01ca05040db84710a0a0124023801501c63efc7b080ca8027006c01480170096005451f91790002002c016804512ea101c166802b0972124c0d78163039e010400c94650025005e00d80290096005451f820f01c600e402a8313002e137c0d09179003e124a00bc04d0072008413b8683001a441402984a30a86195c00b83f502e600f2014c0fd147e006c1378273002a001e13380450046001c018802907f62a72012c0bf04f9006e916801b004a194c13a801b004a09f40e881e100d9009615e801b8036019414d94d30066014402b94d3147e074402f806700c245e41a7401b80ca0a6c51f94d30036014402c863f004a0b2403a86c880cb019405f94b100de0194028c0bf04ea28fc104800f03aa0d7c87a8051036901be1378065804e28fc8bc80d504e60194364836280cf08f40634007800e04e2031c23d0a25018611e938e803702bc00d405da632006a02cc0071e3901560038f2480a7001c79740518492006a026c0071e4501160038f12807b001c7964039800e3cca01bc007038900d60038f1a8063001c786402d800e3a2a013c0071e1d008e0038f208043001c79a4017800e3ca2009c00312622912006c02306661a04251936280173c44003c06b000e005c0bc800b03a20054028400b801a001c00b80110002)) (q (ReplayFast.packedGroup 3 0x16402d80168017002c9b280090006004405f8059004e18fc00780db00520422007c0090022333437e917b08f6015c036400b80120074002803f00160044137801880170074002803f017e0062004c1af0572003c00a800926ca0584034841d0a6a14ac03580330016072c27c4009803a003c15c804b003e00bc004400f857201a40158275001e0d8a009c01300c500be009802e807b004c093403980260272002c013000900ce009810a8063004c8ac402b802615ba014c0130bed009600984728043004c0b340118026004200fc01301e1006e0098b868033016400bc0430011004e91680250052006c0258a3f0026) (q (ReplayFast.packedGroup 2 0x5848ec802500be00ea000c00b002a1454004801d000a000c01f803d0002004414d826f04e653dc022897700461e643ce875910060fec00b802d001a00d401c8037031e0aac027916b27f2004c02e801a802f03f4008c00b001200740188011004e012c01083551c9e007a007c04b00170074002800b04de) (ReplayFast.packedGroup 1 0x48b400580150002016c1378273000e03f4000c00b001200c4000936500160054004801d004e003c010818901d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33708 : (runProg 6 (evenMask 217) (s33708,get4 s33708 0) p33708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h74 h76 h88 h90 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z499 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R (R Z7545 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z1065,Z4836,Z1065,Z1065⟩,⟨Z2189,Z5597,Z2189,Z2189⟩,⟨(R Z2991 u26 26),Z6464,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4028,Z7740,(R u65 Z238 65)⟩,⟨Z1357,(R Z5134 u78 78),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5747,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,Z6702,Z3194,Z3194⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4358,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5253,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z5996,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),Z7186,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z887,Z4692,Z887,Z887⟩,⟨(R u102 Z1955 102),(R Z5390 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2794,Z6248,Z2794,Z2794⟩,⟨Z3575,Z7371,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R Z7578 u94 94),(R u1 Z38 1)⟩,⟨Z1095,Z4882,Z1095,Z1095⟩,⟨(R u44 Z2245 44),Z5641,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3045 127),Z6535,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4170 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,(R (R Z5172 u78 78) u106 106),Z1403,Z1403⟩,⟨(R u49 Z2515 49),Z5830,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3225 u94 94),(R (R Z6793 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4488 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5291,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u36 36),Z6044,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3357,(R (R Z7214 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z960,(R Z4751 u78 78),Z960,Z960⟩,⟨Z1977,Z5409,Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6322 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3620,(R Z7436 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7650,(R u65 Z126 65)⟩,⟨Z1142,(R Z5058 u78 78),Z1142,Z1142⟩,⟨Z2328,(R Z5691 u106 106),Z2328,Z2328⟩,⟨Z3093,Z6572,Z3093,Z3093⟩⟩,⟨⟨Z360,Z4240,Z360,Z360⟩,⟨Z1438,(R Z5192 u78 78),Z1438,Z1438⟩,⟨(R u113 Z2537 113),(R Z5847 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),Z6902,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4537,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1796 100),Z5308,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2705 49),(R Z6076 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3465,Z7251,Z3465,Z3465⟩⟩,⟨⟨Z986,Z4776,Z986,Z986⟩,⟨Z2038,Z5453,Z2038,Z2038⟩,⟨(R Z2884 u24 24),(R (R Z6366 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3668,(R (R Z7503 u24 24) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3884,(R (R Z7705 u94 94) u104 104),(R u100 Z177 100)⟩,⟨(R u90 Z1265 90),(R Z5084 u78 78),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2361,Z5731,Z2361,Z2361⟩,⟨(R u63 Z3140 63),Z6622,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4294,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1503,(R Z5215 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2570 113),Z5865,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3266 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4652 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5349,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2764,Z6186,Z2764,Z2764⟩,⟨Z3524,(R (R Z7311 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R Z1022 u88 88),Z4796,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2130 u106 106),(R Z5493 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3710,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z7 1)⟩,⟨Z1072,Z4848,Z1072,Z1072⟩,⟨(R u44 Z2198 44),Z5604,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3002,Z6482,Z3002,Z3002⟩⟩,⟨⟨Z249,Z4046,Z7768,Z249⟩,⟨Z1369,(R Z5140 u78 78),Z1369,Z1369⟩,⟨(R u44 Z2471 44),Z5751,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3198,Z6748,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),Z4428,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,Z5257,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6002 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3317,(R Z7195 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z905 90),Z4704,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1959 102),Z5394,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2798 102),Z6264,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3589,Z7396,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z7585 u94 94),(R u1 Z45 1)⟩,⟨Z1108,(R Z4886 u106 106),Z1108,Z1108⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z5656 u106 106),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3056 127),(R Z6542 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4182 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1422 90),(R (R Z5176 u78 78) u106 106),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2525 113),Z5834,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3229 u94 94),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4500,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R Z5295 u106 106),Z1712,Z1712⟩,⟨Z2682,Z6052,Z2682,Z2682⟩,⟨Z3378,Z7230,Z3378,Z3378⟩⟩,⟨⟨Z966,(R Z4757 u78 78),Z966,Z966⟩,⟨Z2001,Z5415,Z2001,Z2001⟩,⟨(R u127 Z2850 127),Z6344,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3637,(R Z7470 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,Z7682,(R u65 Z130 65)⟩,⟨Z1168,(R Z5065 u78 78),Z1168,Z1168⟩,⟨Z2343,Z5701,Z2343,Z2343⟩,⟨Z3112,Z6587,Z3112,Z3112⟩⟩,⟨⟨(R Z378 u24 24),Z4247,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1452,Z5197,Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R Z5851 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4542,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1800 100),Z5312,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),Z6087,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3491,Z7287,Z3491,Z3491⟩⟩,⟨⟨Z999,Z4780,Z999,Z999⟩,⟨(R (R Z2051 u36 36) u38 38),Z5461,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2906 u104 104),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3686,(R (R Z7508 u24 24) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3930,(R (R Z7714 u94 94) u104 104),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5090 u78 78),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u102 Z2376 102),(R Z5735 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3154 127),(R Z6632 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4306,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1510,Z5219,Z1510,Z1510⟩,⟨(R u113 Z2574 113),Z5871,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3270 63),(R Z6960 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4660 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5356 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),Z6203,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3536,(R (R Z7317 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1027,Z4801,Z1027,Z1027⟩,⟨(R Z2135 u73 73),Z5498,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2953 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3729,(R (R Z7525 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R (R Z7555 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z1081,Z4854,Z1081,Z1081⟩,⟨Z2229,Z5630,Z2229,Z2229⟩,⟨(R Z3012 u106 106),Z6492,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4138 u78 78),Z7852,(R Z270 u38 38)⟩,⟨Z1388,(R Z5145 u78 78),Z1388,Z1388⟩,⟨(R Z2503 u108 108),(R Z5819 u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3202,Z6761,Z3202,Z3202⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4454,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R Z1655 u94 94),Z5264,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2636 113),Z6015,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z922,Z4714,Z922,Z922⟩,⟨(R u102 Z1969 102),(R Z5399 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2808 63),Z6283,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3596,(R (R Z7402 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R Z7635 u94 94),(R u1 Z92 1)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4891,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2300,Z5661,Z2300,Z2300⟩,⟨(R u127 Z3063 127),Z6555,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4202,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1428 76),(R Z5181 u78 78),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2529 113),(R Z5839 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4510,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),Z5299,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2687 100),Z6062,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3397,Z7235,Z3397,Z3397⟩⟩,⟨⟨Z972,(R Z4764 u78 78),Z972,Z972⟩,⟨Z2016,Z5439,Z2016,Z2016⟩,⟨Z2860,(R (R Z6356 u24 24) u88 88),Z2860,Z2860⟩,⟨Z3644,(R (R Z7491 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R (R Z7690 u94 94) u104 104),(R Z164 u36 36)⟩,⟨(R Z1179 u88 88),(R Z5069 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,Z5706,Z2348,Z2348⟩,⟨(R Z3120 u108 108),Z6596,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z401 u104 104),Z4254,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1471,Z5203,Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z5855,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3258 127),Z6942,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4550,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1847 100),Z5322,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2738 113),Z6096,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,(R (R Z7293 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1006,Z4784,Z1006,Z1006⟩,⟨Z2084,Z5484,Z2084,Z2084⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6378 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3692,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3998,(R Z7719 u94 94),(R u1 Z213 1)⟩,⟨(R u90 Z1329 90),(R Z5099 u78 78),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2401,Z5739,Z2401,Z2401⟩,⟨(R u127 Z3165 127),(R Z6652 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4326,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,Z5236,Z1520,Z1520⟩,⟨Z2594,Z5968,Z2594,Z2594⟩,⟨(R u63 Z3274 63),(R Z6988 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1900 102),Z5362,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2782 102),Z6219,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3542,Z7340,Z3542,Z3542⟩⟩,⟨⟨Z1051,Z4807,Z1051,Z1051⟩,⟨Z2141,Z5503,Z2141,Z2141⟩,⟨Z2961,Z6420,Z2961,Z2961⟩,⟨Z3737,(R (R Z7530 u24 24) u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,(R (R Z7563 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z1085,Z4858,Z1085,Z1085⟩,⟨(R Z2238 u108 108),(R Z5636 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3024 63),(R Z6520 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4158 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1393,(R Z5167 u78 78),Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z5824,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,Z6769,Z3214,Z3214⟩⟩,⟨⟨(R Z694 u10 10),Z4470,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5287,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z6024,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3351,(R (R (R Z7208 u24 24) u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z949,Z4721,Z949,Z949⟩,⟨(R (R u102 Z1973 102) u104 104),Z5404,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6296 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,(R (R Z7409 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3845,(R Z7640 u94 94),(R u65 Z115 65)⟩,⟨(R Z1127 u94 94),Z4900,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2318,Z5686,Z2318,Z2318⟩,⟨(R u44 Z3085 44),Z6566,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z349,Z4222,Z349,Z349⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5187 u78 78),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u113 Z2533 113),(R Z5843 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3242 63),(R Z6835 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4528 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),Z5303,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2692 100),Z6070,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3452,(R Z7240 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z979,Z4768,Z979,Z979⟩,⟨(R Z2025 u104 104),Z5449,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2880,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2880,Z2880⟩,⟨Z3651,(R (R Z7499 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3880,(R Z7696 u94 94),(R u76 Z172 76)⟩,⟨Z1248,(R Z5077 u78 78),Z1248,Z1248⟩,⟨Z2354,Z5727,Z2354,Z2354⟩,⟨Z3124,Z6608,Z3124,Z3124⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4272,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1496 u94 94),Z5207,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2550 49),Z5859,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3262 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4634,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5340,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),Z6176,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3510,(R (R Z7307 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R Z1018 u88 88),(R Z4792 u106 106),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2104,(R Z5489 u106 106),Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3699,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4007,(R Z7728 u94 94),(R u65 Z227 65)⟩,⟨Z1341,(R Z5125 u78 78),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5743,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,Z6672,Z3182,Z3182⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4353,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5244,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z5978,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3294 127),Z7176,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z864,Z4680,Z864,Z864⟩,⟨(R u102 Z1907 102),Z5369,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2789 102),Z6232,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3557,(R Z7349 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z1058,Z4812,Z1058,Z1058⟩,⟨(R u44 Z2148 44),Z5507,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2987 u26 26),Z6444,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3746,(R (R Z7538 u24 24) u88 88),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z1069,Z4838,Z1069,Z1069⟩,⟨(R u44 Z2191 44),Z5600,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2992,Z6470,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),Z4034,Z7755,(R u65 Z239 65)⟩,⟨Z1363,(R Z5135 u78 78),Z1363,Z1363⟩,⟨Z2454,Z5748,Z2454,Z2454⟩,⟨Z3195,Z6703,Z3195,Z3195⟩⟩,⟨⟨Z618,Z4366,Z618,Z618⟩,⟨Z1606,Z5254,Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z5998,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3299 127),Z7187,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4694,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1956 102),Z5391,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2795 102),(R Z6251 u94 94),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3581,Z7375,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R (R Z7581 u94 94) u104 104),(R u1 Z39 1)⟩,⟨Z1096,(R Z4883 u106 106),Z1096,Z1096⟩,⟨(R u44 Z2248 44),Z5648,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3049 127),Z6536,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4174 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1412,(R (R Z5173 u78 78) u106 106),Z1412,Z1412⟩,⟨(R u49 Z2518 49),Z5831,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3226 u94 94),(R (R Z6794 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5292 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R (R Z6046 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3359,(R Z7227 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z961,(R Z4752 u78 78),Z961,Z961⟩,⟨Z1978,Z5412,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6328,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3632,(R (R Z7437 u94 94) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7651,(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z5060 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2330,(R Z5692 u106 106),Z2330,Z2330⟩,⟨Z3099,(R Z6574 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z366,Z4242,Z366,Z366⟩,⟨(R u76 Z1439 76),Z5193,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2538 113),(R Z5848 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4538,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),Z5309,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2706 49),Z6078,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,Z7255,Z3467,Z3467⟩⟩,⟨⟨Z990,(R Z4777 u106 106),Z990,Z990⟩,⟨Z2039,(R Z5457 u106 106),Z2039,Z2039⟩,⟨(R Z2885 u24 24),(R (R Z6368 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3670,(R (R Z7504 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3885,(R Z7709 u94 94),(R u76 Z184 76)⟩,⟨(R u90 Z1268 90),(R Z5085 u78 78),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2364,(R Z5732 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3151 127),Z6624,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4298,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z5216,Z1504,Z1504⟩,⟨(R u113 Z2571 113),Z5868,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3267 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4654 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5350,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2768,Z6188,Z2768,Z2768⟩,⟨Z3527,(R (R Z7312 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z1023,Z4797,Z1023,Z1023⟩,⟨(R (R Z2131 u73 73) u106 106),Z5494,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3725,(R (R Z7522 u24 24) u88 88),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z8 1)⟩,⟨Z1074,Z4851,Z1074,Z1074⟩,⟨(R u44 Z2199 44),Z5605,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u90 Z3004 90),Z6483,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z258,(R Z4122 u78 78),(R Z7799 u104 104),Z258⟩,⟨Z1375,(R (R Z5141 u78 78) u106 106),Z1375,Z1375⟩,⟨Z2478,Z5752,Z2478,Z2478⟩,⟨Z3199,(R (R Z6750 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),Z4438,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),Z5260,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6004 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3318,Z7198,Z3318,Z3318⟩⟩,⟨⟨(R u90 Z908 90),Z4706,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1960 102),Z5395,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2799 102),(R Z6268 u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3591,(R (R Z7399 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7614 u104 104),Z88⟩,⟨Z1109,(R Z4887 u106 106),Z1109,Z1109⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z5657,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u127 Z3057 127),(R Z6544 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4184 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5177 u78 78) u106 106),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u113 Z2526 113),Z5835,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4502,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5296 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2683 100),Z6054,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3380,(R Z7231 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z967,(R Z4760 u78 78),Z967,Z967⟩,⟨Z2002,Z5416,Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3639,Z7484,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z3868,Z7685,Z139⟩,⟨Z1171,(R (R Z5066 u78 78) u106 106),Z1171,Z1171⟩,⟨Z2344,Z5702,Z2344,Z2344⟩,⟨Z3115,Z6588,Z3115,Z3115⟩⟩,⟨⟨(R Z379 u24 24),Z4249,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1464,Z5200,Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R Z5852 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R Z6921 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4544,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1801 100),Z5316,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2731 113),Z6088,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3493,Z7288,Z3493,Z3493⟩⟩,⟨⟨Z1000,Z4781,Z1000,Z1000⟩,⟨(R (R Z2052 u36 36) u38 38),Z5462,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3688,(R (R Z7509 u24 24) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z194,(R Z3978 u78 78),(R (R Z7715 u94 94) u104 104),Z194⟩,⟨(R u90 Z1323 90),(R (R Z5095 u78 78) u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u102 Z2382 102),(R Z5736 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3162 127),(R Z6640 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4308,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1514,Z5220,Z1514,Z1514⟩,⟨(R u113 Z2575 113),Z5872,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3271 63),Z6973,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4661 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5359,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),Z6204,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3538,(R (R Z7318 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z1038,Z4802,Z1038,Z1038⟩,⟨(R u44 Z2137 44),Z5499,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2955 113),Z6402,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3730,(R (R Z7527 u24 24) u88 88),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3787,(R (R Z7556 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1082,Z4855,Z1082,Z1082⟩,⟨Z2230,(R Z5633 u106 106),Z2230,Z2230⟩,⟨Z3018,(R Z6495 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R Z272 u38 38),(R Z4142 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1389,(R Z5146 u78 78),Z1389,Z1389⟩,⟨(R Z2504 u104 104),(R Z5820 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3203,Z6763,Z3203,Z3203⟩⟩,⟨⟨Z691,Z4456,Z691,Z691⟩,⟨(R (R Z1656 u88 88) u94 94),Z5265,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2645,Z6016,Z2645,Z2645⟩,⟨Z3325,(R (R Z7205 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z926,Z4716,Z926,Z926⟩,⟨(R u102 Z1970 102),(R Z5400 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2811 63),Z6288,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3613,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R (R Z7636 u94 94) u104 104),(R u1 Z102 1)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4892,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2303,Z5662,Z2303,Z2303⟩,⟨Z3068,Z6556,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),Z4206,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1430 76),(R Z5183 u78 78),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2530 113),(R Z5840 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4522,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),Z5300,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2688,Z6064,Z2688,Z2688⟩,⟨Z3399,Z7236,Z3399,Z3399⟩⟩,⟨⟨Z973,(R Z4765 u78 78),Z973,Z973⟩,⟨Z2019,Z5440,Z2019,Z2019⟩,⟨Z2862,(R (R (R Z6357 u24 24) u88 88) u94 94),Z2862,Z2862⟩,⟨Z3645,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3876,(R Z7691 u94 94),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1180 u88 88),(R Z5070 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2349,Z5707,Z2349,Z2349⟩,⟨(R Z3121 u108 108),Z6600,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4262,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1490,Z5204,Z1490,Z1490⟩,⟨(R u49 Z2547 49),Z5856,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3259 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4552,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1848 100),Z5323,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2739 113),Z6098,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3500,(R Z7296 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1012,Z4786,Z1012,Z1012⟩,⟨Z2095,Z5485,Z2095,Z2095⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6380 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3694,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4002,(R Z7720 u94 94),(R u65 Z221 65)⟩,⟨(R u90 (R u74 Z1330 74) 90),(R Z5100 u78 78),(R u90 (R u74 Z1330 74) 90),(R u90 (R u74 Z1330 74) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5740,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),Z6660,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4328,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5239,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z5970,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3291 127),(R Z6989 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4672 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1901 102),Z5365,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2783,Z6220,Z2783,Z2783⟩,⟨Z3543,(R Z7343 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z1052,Z4809,Z1052,Z1052⟩,⟨Z2142,Z5504,Z2142,Z2142⟩,⟨Z2965,(R Z6424 u104 104),Z2965,Z2965⟩,⟨Z3738,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R (R Z7564 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z1086,(R Z4876 u106 106),Z1086,Z1086⟩,⟨(R Z2240 u108 108),(R Z5637 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6528 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R (R Z4162 u78 78) u106 106),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1394,(R Z5168 u78 78),Z1394,Z1394⟩,⟨(R u49 Z2511 49),Z5825,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3217,Z6776,Z3217,Z3217⟩⟩,⟨⟨Z695,Z4472,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5288,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),Z6036,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3352,(R (R Z7211 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z950,Z4724,Z950,Z950⟩,⟨(R (R u102 Z1974 102) u104 104),Z5405,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6302,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3617,(R (R Z7410 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R Z7641 u94 94),(R u65 Z116 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4901,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2319,(R Z5688 u106 106),Z2319,Z2319⟩,⟨Z3086,Z6568,Z3086,Z3086⟩⟩,⟨⟨Z353,Z4232,Z353,Z353⟩,⟨(R u90 Z1435 90),(R Z5188 u78 78),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2534 113),(R Z5844 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),Z6873,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4532,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),Z5304,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2693 100),Z6071,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3456,(R (R Z7241 u94 94) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z980,Z4769,Z980,Z980⟩,⟨(R Z2027 u104 104),Z5450,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),(R (R Z6362 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3661,(R (R Z7500 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3881,(R (R Z7698 u94 94) u104 104),(R u100 Z174 100)⟩,⟨(R Z1259 u26 26),(R Z5080 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2355,Z5728,Z2355,Z2355⟩,⟨(R u63 Z3127 63),Z6615,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4288 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1497 u94 94),Z5209,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2551 49),Z5862,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3263 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4636,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5341,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2750,(R (R Z6178 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3517,(R (R Z7308 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R Z1019 u88 88),Z4793,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2107,(R Z5490 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2927 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3703,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4008,(R Z7729 u94 94),(R u65 Z232 65)⟩,⟨Z1343,(R Z5127 u78 78),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5744,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3183,Z6691,Z3183,Z3183⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4354,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5245,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),(R Z5986 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3295 127),(R Z7177 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z876,Z4682,Z876,Z876⟩,⟨Z1911,Z5370,Z1911,Z1911⟩,⟨(R u102 Z2791 102),(R (R Z6238 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3559,(R Z7350 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z1059,Z4826,Z1059,Z1059⟩,⟨(R u44 Z2150 44),Z5508,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2988 u26 26),(R Z6450 u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3756,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u1 Z5 1)⟩,⟨Z1070,(R Z4842 u106 106),Z1070,Z1070⟩,⟨(R u44 Z2193 44),(R Z5601 u106 106),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u90 Z2995 90),Z6472,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z244,Z4036,Z7758,Z244⟩,⟨Z1364,(R Z5136 u78 78),Z1364,Z1364⟩,⟨(R u44 Z2465 44),Z5749,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3196,Z6712,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),Z4422,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),Z5255,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),Z5999,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3300 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z889 u26 26),Z4696,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1957 102),Z5392,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2796 102),Z6256,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3582,Z7387,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R Z7582 u94 94),(R u1 Z41 1)⟩,⟨(R Z1098 u24 24),(R Z4884 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u44 Z2254 44),Z5652,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3050 127),Z6538,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4176 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5174 u78 78) u106 106),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2519 49),Z5832,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R Z3227 u94 94),(R (R (R Z6795 u24 24) u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),Z4494,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5293 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2679 100),(R (R Z6047 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3372,Z7228,Z3372,Z3372⟩⟩,⟨⟨Z964,(R Z4753 u78 78),Z964,Z964⟩,⟨Z1980,Z5413,Z1980,Z1980⟩,⟨(R u127 Z2847 127),Z6336,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3633,(R Z7440 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7674,(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5061 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2339,Z5694,Z2339,Z2339⟩,⟨Z3106,(R Z6576 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R Z374 u24 24),Z4245,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u76 Z1440 76),Z5195,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2540 113),(R Z5849 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),(R Z6906 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4539,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1798 100),Z5310,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2707 49),Z6079,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,Z7256,Z3488,Z3488⟩⟩,⟨⟨(R Z992 u24 24),Z4778,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2040,Z5458,Z2040,Z2040⟩,⟨Z2886,(R (R Z6370 u24 24) u88 88),Z2886,Z2886⟩,⟨Z3680,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3886,(R Z7710 u94 94),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1287 u73 73),(R Z5086 u78 78),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨Z2367,(R Z5733 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3152 127),Z6628,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4300,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1508,Z5217,Z1508,Z1508⟩,⟨(R u113 Z2572 113),Z5869,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4656 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z5352,Z1871,Z1871⟩,⟨(R Z2774 u38 38),Z6196,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3528,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z1025,Z4798,Z1025,Z1025⟩,⟨(R (R Z2133 u73 73) u106 106),Z5495,(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3726,(R (R Z7523 u24 24) u88 88),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R (R Z7553 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z1075,(R Z4852 u106 106),Z1075,Z1075⟩,⟨Z2205,Z5606,Z2205,Z2205⟩,⟨(R u90 Z3006 90),Z6488,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z261,(R Z4126 u78 78),(R Z7819 u104 104),Z261⟩,⟨Z1376,(R Z5142 u78 78),Z1376,Z1376⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5817 u106 106),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3200,Z6752,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4448,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z5261 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6007,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R (R Z7202 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z913 u66 66),Z4710,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u102 Z1967 102),Z5396,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2801,Z6272,Z2801,Z2801⟩,⟨Z3594,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R Z7633 u94 94),(R u1 Z89 1)⟩,⟨Z1112,(R Z4888 u106 106),Z1112,Z1112⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z5659,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u127 Z3061 127),Z6547,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4186 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1424 90),(R Z5178 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2527 113),Z5836,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4506,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5297 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2684,Z6056,Z2684,Z2684⟩,⟨Z3392,Z7232,Z3392,Z3392⟩⟩,⟨⟨Z969,(R (R Z4761 u78 78) u106 106),Z969,Z969⟩,⟨Z2003,Z5417,Z2003,Z2003⟩,⟨Z2855,(R (R Z6352 u24 24) u88 88),Z2855,Z2855⟩,⟨Z3641,(R (R Z7489 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z7687,Z141⟩,⟨(R Z1176 u88 88),(R Z5067 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2345,Z5703,Z2345,Z2345⟩,⟨(R Z3118 u108 108),Z6591,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z390,Z4250,Z390,Z390⟩,⟨Z1465,(R Z5201 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2544 49),Z5853,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3256 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4546,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z5319,Z1808,Z1808⟩,⟨(R u113 Z2732 113),Z6091,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3495,Z7291,Z3495,Z3495⟩⟩,⟨⟨Z1004,Z4782,Z1004,Z1004⟩,⟨(R (R Z2053 u36 36) u38 38),Z5463,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3690,(R (R Z7510 u24 24) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3982,(R (R Z7716 u94 94) u104 104),(R u1 Z200 1)⟩,⟨(R u90 (R u74 Z1324 74) 90),(R Z5096 u78 78),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨(R u102 Z2388 102),(R Z5737 u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3163 127),(R Z6646 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4310,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1515,Z5221,Z1515,Z1515⟩,⟨(R u113 Z2576 113),Z5939,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3272 63),Z6976,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4663 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z5360,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6208 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3539,(R (R Z7319 u24 24) u88 88),Z3539,Z3539⟩⟩,⟨⟨Z1046,Z4805,Z1046,Z1046⟩,⟨(R u44 Z2138 44),Z5500,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2956 113),Z6412,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3733,(R (R Z7528 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R (R Z7561 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z1083,Z4856,Z1083,Z1083⟩,⟨(R Z2236 u108 108),(R Z5634 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3019 63),(R Z6496 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4146 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1390,(R Z5147 u78 78),Z1390,Z1390⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5821 u106 106),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3208,(R (R Z6765 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z692 u10 10),Z4458,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1657 u88 88),Z5266,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2647,Z6019,Z2647,Z2647⟩,⟨Z3326,(R (R Z7206 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z941,Z4718,Z941,Z941⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5401 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2814 63),Z6292,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3614,(R (R Z7407 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,(R Z7637 u94 94),(R u1 Z103 1)⟩,⟨(R Z1125 u88 88),Z4894,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2304,Z5683,Z2304,Z2304⟩,⟨Z3071,Z6559,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),Z4210,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5185 u78 78),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u113 Z2531 113),(R Z5841 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3239 63),Z6825,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4524,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5301,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2689 100),Z6066,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3425,Z7237,Z3425,Z3425⟩⟩,⟨⟨Z974,(R Z4766 u78 78),Z974,Z974⟩,⟨Z2022,Z5443,Z2022,Z2022⟩,⟨Z2870,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2870,Z2870⟩,⟨Z3647,(R (R Z7495 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3878,(R Z7693 u94 94),(R (R Z166 u12 12) u36 36)⟩,⟨Z1181,(R Z5071 u78 78),Z1181,Z1181⟩,⟨Z2351,(R Z5725 u106 106),Z2351,Z2351⟩,⟨(R Z3122 u108 108),(R Z6602 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4266,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1494 u94 94),Z5205,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2548 49),Z5857,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3260 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4628,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1854 100),Z5325,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2743 113),Z6100,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3501,Z7299,Z3501,Z3501⟩⟩,⟨⟨Z1016,Z4788,Z1016,Z1016⟩,⟨Z2096,Z5486,Z2096,Z2096⟩,⟨Z2912,(R (R Z6386 u24 24) u88 88),Z2912,Z2912⟩,⟨Z3696,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4005,(R Z7722 u94 94),(R u65 Z225 65)⟩,⟨(R u90 (R u74 Z1334 74) 90),(R Z5116 u78 78),(R u90 (R u74 Z1334 74) 90),(R u90 (R u74 Z1334 74) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5741,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,Z6663,Z3175,Z3175⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4342 u106 106),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5240 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3292 127),(R Z6990 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4676,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5366 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),Z6222,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3553,(R Z7345 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z1053,Z4810,Z1053,Z1053⟩,⟨Z2144,Z5505,Z2144,Z2144⟩,⟨Z2977,Z6428,Z2977,Z2977⟩,⟨Z3739,(R (R Z7535 u24 24) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3800,(R (R Z7565 u24 24) u88 88),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1093,Z4877,Z1093,Z1093⟩,⟨Z2241,Z5638,Z2241,Z2241⟩,⟨(R u63 Z3031 63),(R Z6532 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,(R (R Z4164 u78 78) u106 106),Z300,Z300⟩,⟨Z1399,(R Z5169 u78 78),Z1399,Z1399⟩,⟨(R u49 Z2512 49),Z5826,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3220,Z6778,Z3220,Z3220⟩⟩,⟨⟨(R Z696 u10 10),Z4482,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5289,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),Z6040,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3353,(R (R Z7212 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z951,Z4726,Z951,Z951⟩,⟨(R u102 Z1975 102),Z5406,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2837 127),Z6312,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3618,(R Z7412 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R Z7642 u94 94),(R u65 Z117 65)⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨Z2326,(R Z5689 u106 106),Z2326,Z2326⟩,⟨(R u44 Z3087 44),Z6570,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z354,Z4234,Z354,Z354⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5189 u78 78),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u113 Z2535 113),(R Z5845 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),Z6878,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4534,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z5305,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2695,Z6072,Z2695,Z2695⟩,⟨Z3458,(R Z7244 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z984,Z4771,Z984,Z984⟩,⟨(R Z2028 u104 104),Z5451,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2882 u24 24),(R (R Z6363 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3663,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3882,(R Z7702 u94 94),(R u76 Z175 76)⟩,⟨(R Z1260 u26 26),(R (R Z5081 u78 78) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2358,Z5729,Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z6616,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4290,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1499,Z5210,Z1499,Z1499⟩,⟨(R u113 Z2568 113),Z5863,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3264,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4638,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5345 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2753,(R (R Z6180 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3521,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1020,Z4794,Z1020,Z1020⟩,⟨Z2108,(R Z5491 u106 106),Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3704,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4018,(R Z7730 u94 94),(R u65 Z233 65)⟩,⟨Z1355,(R Z5130 u78 78),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5745,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3186,Z6696,Z3186,Z3186⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4355,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5246,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z5990,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3296 127),Z7180,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4684,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1917,Z5371,Z1917,Z1917⟩,⟨Z2792,(R (R Z6240 u24 24) u88 88),Z2792,Z2792⟩,⟨Z3560,(R Z7351 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z1063,Z4827,Z1063,Z1063⟩,⟨Z2153,Z5595,Z2153,Z2153⟩,⟨(R Z2989 u26 26),Z6456,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3758,(R (R Z7543 u24 24) u88 88),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u1 Z6 1)⟩,⟨Z1071,Z4845,Z1071,Z1071⟩,⟨(R u44 Z2197 44),Z5602,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z2998 90),Z6480,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z247,Z4038,Z7765,Z247⟩,⟨Z1366,(R Z5137 u78 78),Z1366,Z1366⟩,⟨(R u44 Z2466 44),Z5750,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3197,(R (R Z6717 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),Z4426,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),Z5256,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),Z6000,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3316,(R Z7191 u94 94),Z3316,Z3316⟩⟩,⟨⟨(R u90 Z901 90),Z4698,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1958 102),Z5393,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2797,Z6260,Z2797,Z2797⟩,⟨Z3586,Z7393,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R Z7584 u94 94),(R u1 Z42 1)⟩,⟨(R Z1100 u24 24),(R Z4885 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5655,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3051 127),Z6540,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4178 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1421 90),(R (R Z5175 u78 78) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2524 49),Z5833,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3228 u94 94),(R (R Z6796 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4498,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5294 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2681 100),(R (R Z6048 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3375,Z7229,Z3375,Z3375⟩⟩,⟨⟨Z965,(R Z4756 u78 78),Z965,Z965⟩,⟨Z1999,Z5414,Z1999,Z1999⟩,⟨(R u127 Z2849 127),Z6342,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3635,(R Z7442 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,Z7677,(R u65 Z129 65)⟩,⟨Z1167,(R Z5062 u78 78),Z1167,Z1167⟩,⟨Z2342,Z5696,Z2342,Z2342⟩,⟨Z3108,Z6580,Z3108,Z3108⟩⟩,⟨⟨(R Z377 u24 24),Z4246,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1447,Z5196,Z1447,Z1447⟩,⟨Z2541,(R Z5850 u106 106),Z2541,Z2541⟩,⟨(R u127 Z3253 127),Z6913,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4540,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1799 100),Z5311,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),Z6080,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,Z7282,Z3489,Z3489⟩⟩,⟨⟨(R Z995 u24 24),Z4779,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2050,Z5460,Z2050,Z2050⟩,⟨Z2896,(R (R Z6372 u24 24) u88 88),Z2896,Z2896⟩,⟨Z3684,(R (R Z7506 u24 24) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3907,(R (R Z7712 u94 94) u104 104),(R u100 Z186 100)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5087 u78 78),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R Z2369 u38 38),(R Z5734 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3153 127),(R Z6630 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4302,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1509,Z5218,Z1509,Z1509⟩,⟨(R u113 Z2573 113),Z5870,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4658 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),Z5355,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),Z6200,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3531,(R (R Z7316 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z1026,Z4800,Z1026,Z1026⟩,⟨(R (R Z2134 u73 73) u106 106),Z5496,(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3727,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R (R Z7554 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z1076,Z4853,Z1076,Z1076⟩,⟨Z2209,Z5607,Z2209,Z2209⟩,⟨(R u90 Z3009 90),Z6490,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4130 u78 78),Z7839,(R Z269 u38 38)⟩,⟨Z1382,(R Z5144 u78 78),Z1382,Z1382⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5818 u106 106),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3201,Z6760,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4450,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5262,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2635 113),Z6008,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3323,(R (R Z7203 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z917,Z4712,Z917,Z917⟩,⟨(R u102 Z1968 102),(R Z5397 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2806,Z6280,Z2806,Z2806⟩,⟨Z3595,(R (R Z7401 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7634 u94 94),(R u1 Z91 1)⟩,⟨Z1121,Z4890,Z1121,Z1121⟩,⟨Z2295,Z5660,Z2295,Z2295⟩,⟨(R u127 Z3062 127),Z6548,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4190,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1426 76),(R Z5179 u78 78),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2528 113),(R Z5838 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3235 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4508,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5298,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2685 100),(R Z6060 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3395,Z7234,Z3395,Z3395⟩⟩,⟨⟨Z970,(R Z4763 u78 78),Z970,Z970⟩,⟨Z2015,(R Z5436 u106 106),Z2015,Z2015⟩,⟨Z2859,(R (R Z6354 u24 24) u88 88),Z2859,Z2859⟩,⟨Z3642,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3874,(R Z7688 u94 94),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1177 u88 88),(R Z5068 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2347,Z5704,Z2347,Z2347⟩,⟨Z3119,Z6594,Z3119,Z3119⟩⟩,⟨⟨(R Z400 u88 88),Z4251,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1470,Z5202,Z1470,Z1470⟩,⟨(R u49 Z2545 49),Z5854,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3257 127),(R Z6935 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4548,Z758,Z758⟩,⟨Z1817,(R Z5320 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6094,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3496,Z7292,Z3496,Z3496⟩⟩,⟨⟨Z1005,Z4783,Z1005,Z1005⟩,⟨Z2083,(R Z5481 u106 106),Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z6376 u24 24) u88 88) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3691,(R (R Z7511 u24 24) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3986,(R (R Z7717 u94 94) u104 104),(R u1 Z201 1)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5098 u78 78),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5738,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3164 127),(R Z6648 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4322,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z5235,Z1516,Z1516⟩,⟨(R u113 Z2577 113),Z5954,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3273 63),Z6978,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4664 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),Z5361,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2781,Z6212,Z2781,Z2781⟩,⟨Z3540,Z7324,Z3540,Z3540⟩⟩,⟨⟨Z1048,(R Z4806 u106 106),Z1048,Z1048⟩,⟨(R u44 Z2139 44),Z5501,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2958 113),Z6416,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3735,(R (R Z7529 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R (R Z7562 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1084,Z4857,Z1084,Z1084⟩,⟨(R Z2237 u108 108),(R Z5635 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3023 63),(R Z6512 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4148 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1392,(R (R Z5165 u78 78) u106 106),Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R Z5822 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3211,Z6767,Z3211,Z3211⟩⟩,⟨⟨(R Z693 u10 10),Z4466,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1659,Z5267,Z1659,Z1659⟩,⟨Z2665,Z6022,Z2665,Z2665⟩,⟨Z3328,(R (R Z7207 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z948,Z4720,Z948,Z948⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5402 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6294 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3615,(R (R Z7408 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3843,(R Z7639 u94 94),(R u1 Z104 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4899,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2317,Z5684,Z2317,Z2317⟩,⟨(R u44 Z3074 44),Z6564,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4212,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1433 90),(R Z5186 u78 78),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2532 113),(R Z5842 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),Z6826,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4526 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z5302,Z1765,Z1765⟩,⟨(R u100 Z2690 100),Z6068,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3451,(R Z7239 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z978,(R Z4767 u78 78),Z978,Z978⟩,⟨(R Z2024 u104 104),(R Z5447 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2871,Z2871⟩,⟨Z3649,(R (R Z7498 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3879,(R Z7695 u94 94),(R (R Z167 u12 12) u36 36)⟩,⟨Z1235,(R Z5072 u78 78),Z1235,Z1235⟩,⟨Z2352,Z5726,Z2352,Z2352⟩,⟨(R Z3123 u108 108),(R Z6604 u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4270,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1495 u94 94),Z5206,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),Z5858,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4630,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1860 100),Z5326,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2744 113),Z6172,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3506,Z7305,Z3506,Z3506⟩⟩,⟨⟨(R Z1017 u88 88),Z4791,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2099,(R Z5488 u106 106),Z2099,Z2099⟩,⟨(R u49 Z2920 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3697,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4006,(R Z7727 u94 94),(R u65 Z226 65)⟩,⟨(R (R u90 Z1336 90) u94 94),(R (R Z5120 u78 78) u106 106),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5742,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,Z6668,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z599 76),Z4350,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5243,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3293 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4678,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1906 102),Z5367,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2788,Z6228,Z2788,Z2788⟩,⟨Z3555,(R (R Z7346 u94 94) u104 104),Z3555,Z3555⟩⟩,⟨⟨Z1057,Z4811,Z1057,Z1057⟩,⟨(R u44 Z2147 44),Z5506,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2986,Z6436,Z2986,Z2986⟩,⟨Z3741,(R (R Z7537 u24 24) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3810,(R (R Z7566 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1094,Z4881,Z1094,Z1094⟩,⟨(R u44 Z2243 44),Z5639,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3037 63),Z6534,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4168 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,(R Z5171 u78 78),Z1401,Z1401⟩,⟨(R u49 Z2514 49),Z5828,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,(R (R Z6779 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R Z697 u10 10),(R Z4486 u106 106),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5290,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u36 36),Z6042,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3355,(R (R Z7213 u24 24) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z952,Z4732,Z952,Z952⟩,⟨(R (R u102 Z1976 102) u104 104),Z5407,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6314,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3619,(R Z7423 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,Z7646,(R u65 Z118 65)⟩,⟨Z1141,(R Z5057 u78 78),Z1141,Z1141⟩,⟨Z2327,(R Z5690 u106 106),Z2327,Z2327⟩,⟨(R u44 Z3091 44),Z6571,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z357,Z4238,Z357,Z357⟩,⟨(R u76 Z1437 76),(R Z5191 u78 78),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2536 113),(R Z5846 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),Z6882,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4536,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z5307,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,(R Z6074 u104 104),Z2700,Z2700⟩,⟨Z3460,(R Z7246 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z985,Z4773,Z985,Z985⟩,⟨Z2029,Z5452,Z2029,Z2029⟩,⟨(R Z2883 u24 24),(R (R Z6364 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3665,(R (R Z7502 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3883,(R Z7703 u94 94),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u90 Z1262 90),(R Z5082 u78 78),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2360,Z5730,Z2360,Z2360⟩,⟨(R u63 Z3136 63),Z6619,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,Z4292,Z512,Z512⟩,⟨Z1502,Z5214,Z1502,Z1502⟩,⟨(R u113 Z2569 113),Z5864,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4646,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5348,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2755,Z6184,Z2755,Z2755⟩,⟨Z3522,(R (R Z7310 u24 24) u88 88),Z3522,Z3522⟩⟩,⟨⟨(R Z1021 u88 88),Z4795,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2121,(R Z5492 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3706,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4024 u106 106),(R Z7731 u94 94),(R u65 Z237 65)⟩,⟨Z1356,(R (R Z5131 u78 78) u106 106),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5746,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3189,Z6700,Z3189,Z3189⟩⟩,⟨⟨(R u76 Z608 76),Z4356,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5247,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2619,Z5994,Z2619,Z2619⟩,⟨(R u127 Z3297 127),Z7185,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z886 u26 26),Z4688,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1923,Z5372,Z1923,Z1923⟩,⟨(R u102 Z2793 102),Z6244,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3561,Z7360,Z3561,Z3561⟩⟩,⟨⟨Z1064,(R Z4831 u106 106),Z1064,Z1064⟩,⟨(R Z2161 u10 10),Z5596,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z2990 u26 26),Z6460,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3759,(R (R Z7544 u24 24) u88 88),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33708 ok33708)
